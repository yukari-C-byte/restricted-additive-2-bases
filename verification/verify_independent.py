"""Rebuild the independent specifications and their bridges to the pinned core."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

from verify_core import (ALLOWED, CORE, HERE, REPORT, REV, check, output,
                         read_json, sha, source_graph)

ROOT = HERE / "Independent"
AUDITS = {"Audit": 30, "Bridge.Audit": 15}


def sources():
    core, _ = source_graph()
    modules = dict(core)
    for stage, count in [(1, 8), (2, 12)]:
        entries = (ROOT / f"phase{stage}.sha256").read_text(encoding="utf8").splitlines()
        check(len(entries) == count, f"Stage {stage} inventory")
        for row in entries:
            digest, name = row.split("  ", 1)
            path = ROOT / name
            check(sha(path) == digest, f"Changed source: {name}")
            module = name[:-5].replace("/", ".")
            check(module not in modules, f"Module collision: {module}")
            modules[module] = path
            check(not re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|opaque|implemented_by)\b",
                                path.read_text(encoding="utf8")), f"Review source token in {name}")
    graph, imports = {}, set()

    def visit(name):
        if name in graph:
            return
        path = modules[name]
        graph[name] = set()
        for dep in re.findall(r"^import\s+(\S+)", path.read_text(encoding="utf8"), re.M):
            if dep.startswith("Mathlib."):
                imports.add(dep)
            else:
                graph[name].add(dep)
                visit(dep)

    for name in AUDITS:
        visit(name)
    check(len(graph) == 49 and len(set(core) & graph.keys()) == 29, "Unexpected project closure")
    check(sorted(imports) == (ROOT / "mathlib-imports.txt").read_text().splitlines()
          and len(imports) == 47, "Unexpected external imports")
    print("Sources verified. 29 core modules, 8 specification and audit modules, 12 bridge modules.")
    return {name: modules[name] for name in graph}, graph, sorted(imports)


def dependencies(base):
    revisions = {}
    for package in read_json(CORE / "lake-manifest.json")["packages"]:
        name = package["name"]
        folder = base / name
        check((folder / ".git").exists(), f"Missing checkout: {name}")
        rev = output(["git", "--no-optional-locks", "rev-parse", "HEAD"], folder)
        check(rev == package["rev"], f"Unexpected revision: {name}")
        check(not output(["git", "--no-optional-locks", "status", "--porcelain",
                          "--untracked-files=no"], folder), f"Modified tracked files: {name}")
        revisions[name] = rev
    check(len(revisions) == 9, "Unexpected package count")
    return revisions


def inspect_audit(name, path, body):
    expected = re.findall(r"^#print axioms (\S+)", path.read_text(encoding="utf8"), re.M)
    reports = REPORT.findall(body)
    check(len(reports) == len(expected) == AUDITS[name], f"Missing axiom reports: {name}")
    axioms = {}
    for short, (full, printed) in zip(expected, reports):
        check(full in (short, "RO0001." + short), f"Unexpected declaration: {full}")
        values = [v.strip() for v in printed.split(",") if v.strip()]
        check(set(values) <= ALLOWED and full not in axioms, f"Unexpected axiom report: {full}")
        axioms[full] = values
    if name == "Bridge.Audit":
        check("Comparison.allFive : RO0001.PhaseOne" in body and
              "Comparison.extraTargets :" in body, "Missing joint targets")
        for kind, n in [("reach", 25), ("exclude", 8)]:
            checks = re.findall("^" + kind + r" .* PASS$", body, re.M)
            check(len(set(checks)) == n == len(checks), f"Incomplete {kind} audit")
    return axioms


def rebuild(args, modules, graph):
    packages = args.packages.resolve()
    revisions = dependencies(packages)
    lean = shutil.which(args.lean)
    check(lean, "Lean executable unavailable")
    env = dict(os.environ)
    for key in ["LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR", "LEAN_PATH"]:
        env.pop(key, None)
    commit = subprocess.check_output([lean, "--githash"], cwd=CORE, env=env).decode().strip()
    check(commit == REV, "Wrong compiler commit")
    version = subprocess.check_output([lean, "--version"], cwd=CORE, env=env).decode().strip()
    print(version, flush=True)
    dest = args.output.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    obj = dest / "objects"
    obj.mkdir()
    logs = dest / "logs"
    logs.mkdir()
    paths = [obj] + [packages / n / ".lake/build/lib/lean" for n in revisions]
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))

    def compile_one(name):
        path = modules[name]
        local = ROOT in path.parents
        cwd = ROOT if local else CORE
        rel = path.relative_to(cwd)
        out = (obj / rel).with_suffix(".olean")
        out.parent.mkdir(exist_ok=True, parents=True)
        cmd = [lean, "-j2"] + (["-DwarningAsError=true"] if local else [])
        start = time.monotonic()
        result = subprocess.run(cmd + ["-o", str(out), str(rel)], env=env, cwd=cwd,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1200)
        body = result.stdout.decode("utf8", errors="replace").replace("\r\n", "\n")
        (logs / (name + ".log")).write_bytes(body.encode())
        print(f"{name} exit={result.returncode} seconds={time.monotonic()-start:.1f}", flush=True)
        check(result.returncode == 0 and out.is_file(), f"See {name}.log")
        entry = {"source": sha(path), "exit": result.returncode, "warnings": body.count("warning:")}
        if name in AUDITS:
            entry["axioms"] = inspect_audit(name, path, body)
        return entry

    done, running = {}, {}
    remaining = set(modules)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while remaining or running:
            for name in sorted(remaining):
                if len(running) >= args.jobs:
                    break
                if graph[name] <= done.keys():
                    running[pool.submit(compile_one, name)] = name
                    remaining.remove(name)
            check(running, "Cyclic module dependencies")
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                done[running.pop(future)] = future.result()
    check(dependencies(packages) == revisions, "Dependency revisions changed")
    sources()
    receipt = {"compiler": version, "commit": commit, "packages": revisions,
               "tracked_package_changes": False, "inherited_project_objects": 0,
               "jobs": args.jobs, "threads_per_process": 2, "modules": done,
               "required": 25, "excluded": 8, "verifier": sha(Path(__file__))}
    (dest / "receipt.json").write_bytes((json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode())
    print("PASS: 49 modules, 30 specification and 15 bridge axiom reports, 25 required and 8 excluded references.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    actions.add_parser("sources")
    actions.add_parser("prepare")
    build = actions.add_parser("rebuild")
    build.add_argument("output", type=Path)
    build.add_argument("--packages", type=Path, default=CORE / ".lake/packages")
    build.add_argument("--lean", default="lean")
    build.add_argument("--jobs", type=int, choices=[1, 2, 3], default=1)
    args = parser.parse_args()
    modules, graph, imports = sources()
    if args.action == "prepare":
        check(output(["lake", "env", "lean", "--githash"], CORE) == REV, "Wrong compiler")
        dependencies(CORE / ".lake/packages")
        subprocess.run(["lake", "exe", "cache", "get", *imports], cwd=CORE, check=True)
        dependencies(CORE / ".lake/packages")
        sources()
    elif args.action == "rebuild":
        rebuild(args, modules, graph)


if __name__ == "__main__":
    main()
