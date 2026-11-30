# Reproduce the postage-stamp corollary

The extension's root is [PiEight.lean](PiEight/PiEight.lean). It imports the core result and develops its own measure profile, convolution estimates, and conversion to fixed cardinality. The [terminal query](PostalStatement.lean) checks the form

$$
\frac{\pi}{8}\le \liminf_{k\to\infty}\frac{\operatorname{range}(k)}{k^2}.
$$

For positive $k$, the range is the largest inclusive endpoint attainable by a set of exactly $k$ nonnegative integers using its two-fold sumset. Covering zero forces zero to belong to the set, and it counts toward $k$. A summand can be used twice. At $k=0$ the natural-number supremum defaults to zero. The definition and its universal bound on ordinary witnesses are in [FixedCardinality.lean](PiEight/FixedCardinality.lean) and [RangeMeaning.lean](PiEight/RangeMeaning.lean).

From the repository root, follow the [core guide](README.md) through the full rebuild. Restore the additional locked Mathlib imports and compile every extension module into a separate, empty directory.

```text
python -B verification/verify_postage.py prepare
python -B verification/verify_postage.py rebuild ../ro-postage-reproduction --core-objects ../ro-core-reproduction/objects --core-receipt ../ro-core-reproduction/modules.jsonl
```

The verifier matches the 106 core object hashes and source hashes to the core rebuild receipt. You may supply the core rebuild's `summary.json` instead of its `modules.jsonl`, in the same directory as that module ledger. The verifier checks the [pinned extension inputs](postage-source-hashes.json), traces the complete import closure of the `PiEight` root, and records every newly compiled extension module. It verifies the terminal type against the expanded normalized range in [PostalStatement.lean](PostalStatement.lean). Each source-level axiom query must report only the allowed axioms. The final `Postage.pi_eight` must report exactly `propext`, `Classical.choice` and `Quot.sound`. Read the resulting `summary.json`, `modules.jsonl`, and module logs for the actual status of a run. The extension's source and receipts have their own identities.

The [publication verification receipt](postage-verification.json) records the source identities, terminal audit and supplemental Mathlib cache checks from the independent extension replay.

## Using Lake directly

For ordinary Lean development, use a full Lean 4.19.0 installation, including Lake. Keep the repository layout so the relative path `../../lean` resolves from the extension directory. The extension manifest pins the same nine external Git revisions as the core manifest. From the repository root, run

```text
cd verification/PiEight
lake query PiEight:modules
lake build PiEight
lake env lean ../PostalStatement.lean
```

The first command lists the library's nine source modules. The second builds their imports and the library. The last elaborates the terminal statement and prints its axiom dependencies. A first build needs the pinned dependency sources and may take time to build Mathlib. Use the Python workflow above for an empty-output replay with per-module hashes and machine-readable receipts.
