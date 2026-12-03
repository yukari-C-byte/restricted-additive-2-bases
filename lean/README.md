# Core Lean development

This directory contains the four roots `Model`, `Layers`, `Heights`, and `ROCore` and the 102 submodules of the frozen development. The Lake package name is `ro_core`. Install the Lean 4.19.0 toolchain specified by `lean-toolchain` and run `lake build ROCore` here to build the library through Lake. The Git lock pins Mathlib and eight further dependencies. Git attributes preserve the original bytes of the certified files, including their line endings.

The main entry point [FinalTheorems.lean](ROCore/FinalTheorems.lean) proves `ROCore.m16_08` (simultaneous recovery at every sufficiently large integer half-width, the positive-weight limit and attainment) and `ROCore.m16_09` (the height-four and height-six asymptotics). Independent readers can expand `FullWidthRowRecovery` in [StrongRecovery.lean](ROCore/StrongRecovery.lean), the finite optimization in [Discrete.lean](ROCore/Discrete.lean), and the measure constraints in [Continuous.lean](ROCore/Continuous.lean).

The finite-field matching theorem `RO0001.Matching.mc16_5` is in [MatchingFamily.lean](ROCore/MatchingFamily.lean). The endpoints reach the private-slot interface in [Matching.lean](ROCore/Matching.lean). The ordered and oriented forms of the universal phase law (Theorem 3.1) are in [UniversalLaw.lean](ROCore/UniversalLaw.lean).

For the paper numbers corresponding to older labels in source comments, see the [declaration guide](../docs/theorem-map.md#labels-in-the-lean-sources). The source hashes, portable build procedure, semantic checks, and declaration-graph test are documented in the [verification guide](../verification/README.md).
