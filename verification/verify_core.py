"""Prepare the locked dependencies or reproduce the two frozen endpoints."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


HERE = Path(__file__).resolve().parent
CORE = HERE.parent / "lean"
REV = "6caaee842e9495688c1567e78c0e68dbb96942aa"
GRAPH = "48cceb13db9b5f4b031b44fb6f28c9e4c748b33cfa71473a767cabdde3ce054e"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ENDPOINTS = {"ROCore.m16_08", "ROCore.m16_09", "RO0001.Matching.mc16_5",
             "ROCore.PhaseTable.universal_phase", "ROCore.PhaseTable.universal_oriented_phase"}
REPORT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_bytes())


def output(argv, cwd):
    return subprocess.check_output(argv, cwd=cwd).decode("utf-8").strip()


def source_graph():
    files = read_json(HERE / "core-source-hashes.json")
    for name, digest in files.items():
        check(sha(CORE / name) == digest, f"Source or lock mismatch: {name}")
    modules = {name[:-5].replace("/", "."): CORE / name for name in files if name.endswith(".lean")}
    check(len(modules) == 106, "Unexpected core inventory")
    ordered = {}
    external = set()

    def visit(name, ancestors):
        if name in ordered:
            return
        check(name not in ancestors, f"Local import cycle at {name}")
        source = modules[name].read_text(encoding="utf-8-sig")
        check(not re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|opaque|implemented_by)\b", source),
              f"Review forbidden core source token in {name}")
        for dep in re.findall(r"^import\s+(\S+)", source, re.M):
            if dep in modules:
                visit(dep, ancestors | {name})
            else:
                check(dep.startswith(("Mathlib.", "Lean.", "Std.")), f"Unknown import: {dep}")
                external.add(dep)
        ordered[name] = modules[name]

    visit("ROCore", set())
    check(set(ordered) == set(modules), "Core entry does not reach all sources")
    return ordered, sorted(n for n in external if n.startswith("Mathlib."))


def dependency_paths(external_mathlib):
    packages = read_json(CORE / "lake-manifest.json")["packages"]
    trees = {}
    for p in packages:
        name = p["name"]
        if external_mathlib:
            tree = external_mathlib if name == "mathlib" else external_mathlib / ".lake/packages" / name
        else:
            tree = CORE / ".lake/packages" / name
        check((tree / ".git").exists(), f"Missing Git checkout: {tree}")
        head = output(["git", "rev-parse", "HEAD"], tree)
        check(head == p["rev"] and not output(["git", "status", "--porcelain"], tree),
              f"Dirty or unexpected Git checkout: {name} at {head}")
        trees[name] = tree
    return trees, {p["name"]: p["rev"] for p in packages}


def guarded(argv, cwd, env):
    if os.name != "nt":
        return subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=1200, check=False)
    import win32event
    import win32job
    import win32process
    mutex = win32event.CreateMutex(None, False, "Local\\ROCoreLeanReplay419")
    check(win32event.WaitForSingleObject(mutex, win32event.INFINITE) in (0, 128), "Mutex failed")
    try:
        job = win32job.CreateJobObject(None, "ROPublicationVerify-" + str(os.getpid()))
        info = win32job.QueryInformationJobObject(job, win32job.JobObjectExtendedLimitInformation)
        info["BasicLimitInformation"]["LimitFlags"] |= (win32job.JOB_OBJECT_LIMIT_PROCESS_MEMORY |
                                                       win32job.JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE)
        info["ProcessMemoryLimit"] = 3 * 1024 ** 3
        win32job.SetInformationJobObject(job, win32job.JobObjectExtendedLimitInformation, info)
        with subprocess.Popen(argv, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
            try:
                win32job.AssignProcessToJobObject(job, int(proc._handle))
                data = proc.communicate(timeout=1200)[0]
            except BaseException:
                proc.kill()
                proc.communicate()
                raise
            result = subprocess.CompletedProcess(argv, proc.returncode, stdout=data)
            accounting = win32job.QueryInformationJobObject(job, win32job.JobObjectBasicAccountingInformation)
            result.cpu_seconds = (accounting["TotalUserTime"] + accounting["TotalKernelTime"]) / 10**7
            result.peak_working_set_bytes = win32process.GetProcessMemoryInfo(int(proc._handle))["PeakWorkingSetSize"]
            return result
    finally:
        win32event.ReleaseMutex(mutex)


def printed(log):
    return {name: {a.strip() for a in axioms.split(",") if a.strip()}
            for name, axioms in REPORT.findall(log)}


def reproduce(dest, lean, external_mathlib, objects=None):
    modules, _ = source_graph()
    check(lean and output([lean, "--githash"], CORE) == REV, "Wrong Lean revision")
    trees, commits = dependency_paths(external_mathlib)
    check(all(dest != t.resolve() and t.resolve() not in dest.parents for t in [CORE, *trees.values()]),
          "Choose an output directory outside the source and dependency trees")
    dest.mkdir(parents=True, exist_ok=False)
    obj = objects or dest / "objects"
    if objects is None:
        obj.mkdir()
    else:
        check((obj / "ROCore/FinalTheorems.olean").is_file(), "Missing terminal module in object directory")
    paths = [obj, *(t / ".lake/build/lib/lean" for t in trees.values())]
    env = os.environ.copy()
    for name in ("LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR"):
        env.pop(name, None)
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))

    def invoke(name, file, flags):
        start = time.monotonic()
        result = guarded([lean, "-j1", "-s", "65536", *flags, str(file)], obj, env)
        log = dest / (name + ".log")
        log.write_bytes(result.stdout)
        text = result.stdout.decode("utf-8")
        check(result.returncode == 0 and "declaration uses 'sorry'" not in text, f"Failed: {log}")
        return text, dict(wall_seconds=round(time.monotonic() - start, 2),
                          cpu_seconds=getattr(result, "cpu_seconds", None),
                          peak_working_set_bytes=getattr(result, "peak_working_set_bytes", None))

    summary = dict(lean_commit=REV, git_heads=commits)
    if objects is None:
        counts = 0
        with (dest / "modules.jsonl").open("x", encoding="utf-8") as receipt:
            for name, src in modules.items():
                olean = obj.joinpath(*name.split(".")).with_suffix(".olean")
                olean.parent.mkdir(parents=True, exist_ok=True)
                log, metrics = invoke(name, src, [f"--root={CORE}", "-o", str(olean)])
                ax = printed(log)
                check(len(ax) == len(re.findall(r"^#print axioms ", src.read_text(encoding="utf-8-sig"), re.M))
                      and all(a <= ALLOWED for a in ax.values()), f"Incomplete or unexpected axiom check: {name}")
                counts += len(ax)
                print(json.dumps(dict(module=name, **metrics, source_sha256=sha(src),
                                      olean_sha256=sha(olean), axioms={n: sorted(a) for n, a in ax.items()})),
                      file=receipt, flush=True)
        check(counts == 325, f"Audited {counts} declarations")
        summary.update(project_modules_rebuilt=len(modules), project_modules_reused=0, printed_declarations=counts)
    else:
        summary["mode"] = "inspect existing objects"
    endpoint_log, type_metrics = invoke("endpoints", HERE / "CoreStatements.lean", [f"--root={HERE}"])
    ax = printed(endpoint_log)
    check(set(ax) == ENDPOINTS and all(a == ALLOWED for a in ax.values()), "Unexpected endpoint axiom report")
    graph_log, graph_metrics = invoke("dependencies", HERE / "TraceDependencies.lean", [f"--root={HERE}"])
    edges = graph_log.splitlines()
    check(len(edges) == len(set(edges)) == 88981, "Invalid dependency edge count")
    graph = dest / "core-dependencies.tsv"
    graph.write_bytes(("source_module\tsource\ttarget_scope\ttarget_module\ttarget\n"
                       + "\n".join(sorted(edges)) + "\n").encode("utf-8"))
    check(sha(graph) == GRAPH, "Core declaration graph differs from receipt-409")
    summary.update(graph_sha256=GRAPH, queries={"types_and_axioms": type_metrics, "graph": graph_metrics},
                   queried_axioms={k: sorted(a) for k, a in ax.items()})
    (dest / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="action", required=True)
    sub.add_parser("sources")
    sub.add_parser("prepare")
    for action in ("rebuild", "query"):
        build = sub.add_parser(action)
        build.add_argument("output", type=Path, help="new directory outside the release source and dependency trees")
        build.add_argument("--lean", default=shutil.which("lean"), help="pinned lean executable")
        build.add_argument("--external-mathlib", type=Path, help="verified standalone checkout with nested dependencies")
        if action == "query":
            build.add_argument("--objects", type=Path, default=CORE / ".lake/build/lib/lean")
    a = p.parse_args()
    if a.action in ("rebuild", "query"):
        reproduce(a.output.resolve(), a.lean, a.external_mathlib.resolve() if a.external_mathlib else None,
                  a.objects.resolve() if a.action == "query" else None)
        return
    modules, imports = source_graph()
    if a.action == "prepare":
        check(output(["lake", "env", "lean", "--githash"], CORE) == REV, "Wrong Lean revision")
        dependency_paths(None)
        subprocess.run(["lake", "exe", "cache", "get", *imports], cwd=CORE, check=True)
        dependency_paths(None)
        source_graph()
    print(f"{len(modules)} source modules, {len(imports)} direct Mathlib imports")


if __name__ == "__main__":
    main()
