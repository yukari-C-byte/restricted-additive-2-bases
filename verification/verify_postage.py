"""Compile the independent postage extension against receipt-checked core objects."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

import verify_core as core

HERE = core.HERE
PROJECT = HERE / "PiEight"


def extension_graph():
    for path, digest in core.read_json(HERE / "postage-source-hashes.json").items():
        core.check(core.sha(HERE / path) == digest, f"Postage source or configuration changed: {path}")
    modules = {p.stem: p for p in PROJECT.glob("*.lean")}
    ordered = {}
    external = set()
    frozen_core, _ = core.source_graph()

    def visit(name, active):
        if name in ordered:
            return
        core.check(name not in active, f"Import cycle at {name}")
        source = modules[name].read_text(encoding="utf-8-sig")
        core.check(not re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|opaque|implemented_by)\b", source),
                   f"Inspect forbidden source token in {name}")
        for dep in re.findall(r"^import\s+(\S+)", source, re.M):
            if dep in modules:
                visit(dep, active | {name})
            elif dep.startswith("Mathlib."):
                external.add(dep)
            else:
                core.check(dep in frozen_core or dep.startswith(("Lean.", "Std.")), f"Unknown import {dep}")
        ordered[name] = modules[name]

    visit("PiEight", set())
    core.check(set(ordered) == set(modules), "The terminal root does not cover the extension sources")
    return ordered, sorted(external)


def check_core_objects(objects, receipt):
    if receipt.suffix == ".jsonl":
        rows = list(map(json.loads, receipt.read_bytes().splitlines()))
    else:
        saved = core.read_json(receipt)
        if saved.get("mode") == "full":
            rows = saved["records"]
        else:
            core.check(saved.get("project_modules_rebuilt") == 106 and saved.get("project_modules_reused") == 0
                       and saved.get("printed_declarations") == 325 and saved.get("graph_sha256") == core.GRAPH,
                       "Provide the summary or module receipt of a full core rebuild")
            rows = list(map(json.loads, receipt.with_name("modules.jsonl").read_bytes().splitlines()))
    modules, _ = core.source_graph()
    core.check({r["module"] for r in rows} == set(modules) and len(rows) == len(modules),
               "Incomplete core object receipt")
    for r in rows:
        n = r["module"]
        path = objects.joinpath(*n.split(".")).with_suffix(".olean")
        core.check(r.get("exit", 0) == 0 and "reused_from" not in r and
                   core.sha(path) == r["olean_sha256"] and core.sha(modules[n]) == r["source_sha256"],
                   f"Core object/source/receipt mismatch at {n}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choices = parser.add_subparsers(dest="action", required=True)
    choices.add_parser("prepare", help="restore the extension's Mathlib imports in the locked core workspace")
    b = choices.add_parser("rebuild", help="compile the extension into a new directory")
    b.add_argument("output", type=Path)
    b.add_argument("--core-objects", type=Path, required=True)
    b.add_argument("--core-receipt", type=Path, required=True)
    b.add_argument("--lean", default=shutil.which("lean"))
    b.add_argument("--external-mathlib", type=Path)
    b.add_argument("--additional-mathlib-objects", type=Path, help="combined Mathlib-only root including all baseline objects")
    args = parser.parse_args()
    modules, imports = extension_graph()
    if args.action == "prepare":
        core.check(core.output(["lake", "env", "lean", "--githash"], core.CORE) == core.REV, "Wrong Lean revision")
        core.dependency_paths(None)
        subprocess.run(["lake", "exe", "cache", "get", *imports], cwd=core.CORE, check=True)
        core.dependency_paths(None)
        return

    dest = args.output.resolve()
    old = args.core_objects.resolve()
    check_core_objects(old, args.core_receipt)
    core.check(args.lean and core.output([args.lean, "--githash"], core.CORE) == core.REV, "Wrong Lean revision")
    trees, heads = core.dependency_paths(args.external_mathlib.resolve() if args.external_mathlib else None)
    ext = [t / ".lake/build/lib/lean" for t in trees.values()]
    overlay_check = None
    if args.additional_mathlib_objects:
        extra = args.additional_mathlib_objects.resolve()
        core.check(extra.is_dir() and all(p.relative_to(extra).parts[0] == "Mathlib" for p in extra.rglob("*.olean")),
                   "A supplemental directory may only contain Mathlib object modules")
        base = trees["mathlib"] / ".lake/build/lib/lean"
        baseline_objects = list((base / "Mathlib").rglob("*.olean"))
        core.check(baseline_objects, "The baseline Mathlib object directory is empty")
        for old_module in baseline_objects:
            copied = extra / old_module.relative_to(base)
            core.check(copied.is_file() and core.sha(copied) == core.sha(old_module),
                       f"Missing or changed baseline Mathlib object: {old_module.relative_to(base)}")
        ext.insert(0, extra)
        overlay_check = dict(baseline_objects_matched=len(baseline_objects),
                             total_mathlib_objects=sum(1 for _ in extra.rglob("*.olean")))
    core.check(all(dest != t.resolve() and t.resolve() not in dest.parents for t in [PROJECT, core.CORE, old, *ext]),
               "Choose an output directory outside the sources and input objects")
    dest.mkdir(parents=True, exist_ok=False)
    objects = dest / "objects"
    objects.mkdir()
    env = os.environ.copy()
    for key in ("LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR"):
        env.pop(key, None)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [objects, old, *ext]))
    rows = []
    for name, src in [*modules.items(), ("PostalStatement", HERE / "PostalStatement.lean")]:
        flags = []
        if name in modules:
            obj = objects / (name + ".olean")
            flags = ["-o", str(obj)]
        source_digest = core.sha(src)
        result = core.guarded([args.lean, "-j1", "-s", "65536", f"--root={src.parent}", *flags, str(src)], objects, env)
        log = dest / (name + ".log")
        log.write_bytes(result.stdout)
        text = result.stdout.decode("utf-8")
        core.check(result.returncode == 0 and "declaration uses 'sorry'" not in text and core.sha(src) == source_digest,
                   f"Failed or changed input: {log}")
        ax = core.printed(text)
        core.check(len(ax) == len(re.findall(r"^#print axioms ", src.read_text(encoding="utf-8-sig"), re.M)) and
                   all(a <= core.ALLOWED for a in ax.values()), f"Incomplete or unexpected axiom check: {log}")
        if name == "PostalStatement":
            core.check(ax == {"Postage.pi_eight": core.ALLOWED}, "Unexpected terminal axiom report")
        row = dict(module=name, source_sha256=source_digest, log_sha256=core.sha(log), axioms={k: sorted(a) for k, a in ax.items()},
                   cpu_seconds=getattr(result, "cpu_seconds", None), peak_working_set_bytes=getattr(result, "peak_working_set_bytes", None))
        if name in modules:
            row["olean_sha256"] = core.sha(obj)
        rows.append(row)
        with (dest / "modules.jsonl").open("a", encoding="utf-8") as receipt:
            print(json.dumps(row), file=receipt)
        print(name, flush=True)
    data = dict(terminal="Postage.pi_eight", lean_commit=core.REV, dependency_heads=heads, core_object_count=106,
                core_receipt_sha256=core.sha(args.core_receipt), extension_modules_rebuilt=len(modules),
                extension_modules_reused=0, printed_extension_declarations=sum(len(r["axioms"]) for r in rows[:-1]),
                terminal_axioms=sorted(core.ALLOWED), overlay_check=overlay_check,
                sources={r["module"]: r["source_sha256"] for r in rows})
    (dest / "summary.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
