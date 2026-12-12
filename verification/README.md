# Reproduce the core proof

For the five new specifications and their proofs, use the [separate comparison guide](Independent/README.md). It rebuilds the necessary subset of the core and checks the two joint results. The procedure below reproduces the original core build.

Run the commands from the repository root in a disposable checkout with Git, Python 3.9 or newer, and the full Lean toolchain `leanprover/lean4:v4.19.0` on the executable search path. The exact compiler commit is `6caaee842e9495688c1567e78c0e68dbb96942aa`. Lake reports `5.0.0-6caaee8`. On Windows, install `pywin32` in the Python environment used for the serial rebuild. Linux and macOS use the Python standard library. Independent reproduction requires local space for the toolchain, Git checkouts, Mathlib's compilation cache, and the fresh project objects.

1. Verify the 106 project module sources, the package and the lock offline.

   ```text
   python -B verification/verify_core.py sources
   ```

2. Resolve the pinned Lake workspace, verify the nine Git HEADs and clean checkouts, and obtain the cache closure of the 65 direct Mathlib imports. This step requires network access. It uses the official Mathlib cache as a trusted external input. A normal Lake build can subsequently be run with `lake build ROCore` from the `lean` directory.

   ```text
   python -B verification/verify_core.py prepare
   ```

3. Compile all project modules into a new, empty object directory and query the result. Choose an output directory that does not exist. It will contain the module logs, independent receipts and the extracted graph. Reruns should choose a new directory name.

   ```text
   python -B verification/verify_core.py rebuild ../ro-core-reproduction
   ```

   The verifier disables inherited project search paths and invokes the compiler sequentially with `-j1`. Windows jobs enforce a 3 GiB per-process commit limit and a shared Lean mutex. Each compilation has a 1,200-second timeout. The optional `--lean` selects a particular executable. The optional `--external-mathlib` selects a prepared Git checkout with Mathlib's dependencies under its own `.lake/packages`. Every external Git checkout must match the project lock.

After a normal Lake build, the lightweight command `python -B verification/verify_core.py query ../ro-core-query` reads those existing project objects, checks the five declarations and re-extracts the dependency graph. It accepts `--objects` for a nondefault object directory and records its mode in the summary.

Verify the output against this table.

| Item | Expected |
|---|---|
| Source and environment | 106 pinned module source hashes plus the three configuration files in [core-source-hashes.json](core-source-hashes.json). Mathlib HEAD `c44e0c8ee63ca166450922a373c7409c5d26b00b` and the eight other HEADs in [the lock](../lean/lake-manifest.json). |
| New project builds | 106 modules rebuilt from source, zero project objects inherited, 325 source-level axiom reports checked against the allowed set. |
| Endpoints and secondary theorems | [CoreStatements.lean](CoreStatements.lean) checks the two core types, the independent matched-family theorem, and the two phase-law forms. Each prints exactly `propext`, `Classical.choice`, `Quot.sound`. |
| Direct references | [TraceDependencies.lean](TraceDependencies.lean) extracts 88,981 unique rows. The canonical TSV has SHA-256 `48cceb13db9b5f4b031b44fb6f28c9e4c748b33cfa71473a767cabdde3ce054e`. |

The graph starts from the **two core endpoints**. It follows references in types, values, proofs and recursor rules within project modules and records immediate boundary references into libraries. Its 5,419 project-to-project edges and 83,562 library edges reach 1,458 distinct project constants across 101 modules. The terminal module imports 104 project modules transitively, including itself. These counts answer different questions. The named theorem `RO0001.Matching.mc16_5` has its own check here. The two endpoints use the underlying private-slot construction.

The original core build compiled 35 modules and reused 71 project objects after checking their hashes. The later publication build compiled all 106 from source. The identifier `receipt-409 / replay-04` names the original build in the core record's `baseline` field and the [extension record](postage-verification.json)'s `core_validation_baseline` field. The verifier also uses the short form `receipt-409` in its graph comparison. The label `MC16.5` in the core record's `scope` refers to Theorem 4.1.

A new run records its own objects, compiler and package commits, types, transitive axiom queries and dependency graph. Object bytes can be affected by the build environment. The canonical source and declaration-graph identities, theorem types, and axiom sets provide the portable comparison. External compiler and cached Mathlib binaries are trusted; bootstrapping Lean or rebuilding the whole of Mathlib from source would be a stronger verification procedure.

The [publication rebuild receipt](core-verification.json) records the clean project recompilation, the measured Git revisions, and the cache provenance checks. Its module CPU time sums the 106 project compilation processes. Dependency preparation, graph extraction, and the postage extension are accounted for separately.
