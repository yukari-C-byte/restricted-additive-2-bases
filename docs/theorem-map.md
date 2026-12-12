# Manuscript statements and Lean declarations

Use the first column to find a result in the [paper](../paper/paper.pdf) and the second to locate it in the LaTeX source. The links in the last column open the corresponding Lean modules. For the exact scope of each check, including partial results, see the [verification status](../verification/theorem-status.md). The [proof comparison](proof-routes.md) explains differences between arguments. The [source hashes](../verification/core-source-hashes.json) identify the checked core files.

| Paper reference | LaTeX label and step | Lean declaration or proof status |
|---|---|---|
| Equation (1.1) | `eq:constraints` | [`ROCore.Feasible`](../lean/ROCore/Continuous.lean) defines both supports and both inequalities on Borel sets |
| Theorem 1.1 | `thm:main` | [`ROCore.m16_08`](../lean/ROCore/FinalTheorems.lean) combines the same-witness recovery, positive-real-weight limit and attainment |
| Proposition 1.2 | `prop:heights` | [`ROCore.height4_eq_F`, `ROCore.height6_eq_F`](../lean/ROCore/Discrete.lean) are exact equalities for every natural half-width |
| Corollary 1.3 | `cor:heights` | [`ROCore.m16_09`](../lean/ROCore/FinalTheorems.lean) gives both little-o statements |
| Lemma 2.1 | `lem:attain` | [`ROCore.minimumAttained`](../lean/ROCore/Attainment.lean); the auxiliary price bound follows from the explicit pair in `feasible_nonempty` |
| Lemma 2.2 and Corollary 2.3 | `lem:finite-lower`, `cor:lower` | [`ROCore.finite_lower`, `ROCore.eventually_lower`](../lean/ROCore/Lower.lean) give the finite repair inequality and eventual lower bound |
| Theorem 3.1 | `thm:phase-law` | [`ROCore.PhaseTable.universal_phase`, `ROCore.PhaseTable.universal_oriented_phase`](../lean/ROCore/UniversalLaw.lean); actual use through [`phase_measure_split`](../lean/ROCore/PhaseMeasures.lean). [`Comparison.phase31`](../verification/Independent/Bridge/Phase.lean) proves the [frozen statement](../verification/Independent/RO0001/Phase.lean). [`iff31`](../verification/Independent/Bridge/PhaseConverse.lean) compares the two existence statements. |
| Theorem 4.1 | `thm:discount` | [`RO0001.Matching.mc16_5`](../lean/ROCore/MatchingFamily.lean) encodes prime-power order, edge uniqueness, the exact square-cardinality identity and coverage. [`Comparison.matching41`](../verification/Independent/Bridge/Registration.lean) proves the [frozen statement](../verification/Independent/RO0001/Matching.lean). [`matching_equiv`](../verification/Independent/Bridge/Results.lean) compares the two existence statements. |
| Lemma 4.2 | `lem:private-slots` | [`RO0001.Matching.private_slots`](../lean/ROCore/Matching.lean), [`ROCore.PrivateCoordinates.coordinate_slots`](../lean/ROCore/PrivateCoordinates.lean) give the representation used under the registration hypotheses. [`Comparison.planes42`](../verification/Independent/Bridge/Planes.lean) proves the [frozen statement](../verification/Independent/RO0001/Planes.lean). `filled42` gives an occupied choice under full occupancy and [`exact42`](../verification/Independent/Bridge/Exact.lean) recovers the exact hyperplane. |
| Lemma 5.2 | `lem:digit-fibres` | [`ROCore.Cyclic.factorial_pair`, `ROCore.Cyclic.factorial_short`](../lean/ROCore/Cyclic.lean), the long/long modular and long/short integer statements. [`Comparison.digits52`](../verification/Independent/Bridge/Digits.lean) proves the [frozen statement](../verification/Independent/RO0001/Digits.lean). `long_exact` proves the exact size $p+D$ and `digits52Construction` uses the prescribed short interval. |
| Lemma 5.3 | `lem:buffers` | [`ROCore.Deployment.economical_buffers`](../lean/ROCore/EconomicalBuffers.lean) supplies size and error control for a finite deployment. [`Comparison.carry53`](../verification/Independent/Bridge/Carry.lean) proves the [frozen statement](../verification/Independent/RO0001/Digits.lean). [`carryShape53`](../verification/Independent/Bridge/CarryShape.lean) retains the period and mixed coverage properties. |
| Lemma 5.4 | `lem:second-lift` | [`ROCore.Transfer.normalized_seed`](../lean/ROCore/BalancedTransfer.lean) gives both row bounds from the same seed |
| Equation (5.1) | `eq:sampled-rows` | [`ROCore.Sampled.planned_draw`](../lean/ROCore/PlannedDraw.lean) supplies joint costs and a registration; paper uses its own slack convention |
| Equation (5.2) | `eq:fiber-budget` | [`ROCore.Deployment.economical_buffers`](../lean/ROCore/EconomicalBuffers.lean), [`ROCore.Deployment.realize_block`](../lean/ROCore/Deployment.lean) and [`ROCore.Sampled.Layout.priced_bands`](../lean/ROCore/BandSeed.lean) give the underlying witness, price and loss controls |
| Theorem 5.1 | `thm:row-recovery` | [`ROCore.finite_row_seed`](../lean/ROCore/TerminalSeed.lean) and [`ROCore.fullWidthRowRecovery`](../lean/ROCore/FinalTheorems.lean). The projections are taken after one seed has been chosen |
| Theorem 7.1 and equations (7.1)–(7.2) | `thm:grid`, `eq:grid-bound`, `eq:rounded` | Independent AI review of the paper proof. No full Lean counterpart. The finite grid here has free masses and two transport problems |
| Corollary 8.1 | `cor:postage`, explicit profile | [`Postage.profile_mass`](../verification/PiEight/EndpointProfile.lean), [`Postage.endpoint_feasible` and `Postage.endpoint_middle_mass`](../verification/PiEight/PiEight.lean) supply the two finite measures, both measure inequalities and the masses |
| Corollary 8.1 | `cor:postage`, fixed-cardinality step | [`Postage.fixed_cardinality`](../verification/PiEight/FixedCardinality.lean) uses `ROCore.fullWidthRowRecovery` and gives a restricted witness of exactly the prescribed size for all sufficiently large cardinalities |
| Corollary 8.1 | `cor:postage`, final assertion | [`Postage.pi_eight`](../verification/PiEight/PiEight.lean) proves the unconditional lower bound for the lower limit of the ordinary maximal inclusive range divided by the square of the cardinality |

The [joint proofs](../verification/Independent/Bridge/Results.lean) have targets `RO0001.PhaseOne` and the conjunction of `Lemma42Exact`, `Lemma42Filled`, `Lemma52Construction` and `Lemma53Construction`. The [comparison guide](../verification/Independent/README.md) explains independence, the two equivalences to historical statements and the forward results for the three lemmas.

The one-dimensional corollary has its own [paper section](../paper/sections/postage.tex), [source hashes](../verification/postage-source-hashes.json), [independent endpoint query](../verification/PostalStatement.lean) and [replay record](../verification/postage-verification.json). The endpoint counts zero. The convention counting only positive denominations follows by adjoining zero and shifting the size by one, as explained in the [reading guide to Corollary 8.1](pi-eight-review.md).

In the machine-readable project dependency list, each row is an actual reference from a core project constant to another core project constant. To include references to library declarations, regenerate the full trace from compiled modules using the [verification guide](../verification/README.md). The references include types, values and recursor data, so a path need not be a mathematical lemma invocation. See [the graph description](formal-graph.md).

## Labels in the Lean sources

Some comments in the checked sources use earlier names for results or individual proof steps. The following correspondences help when reading those comments. Use the paper references above for citations and the exact declaration names for Lean queries.

| Source comment | Corresponding argument in the paper |
|---|---|
| `M16-08`, `M16-09` | Theorem 1.1 (including the recovery assertion of Theorem 5.1) and Corollary 1.3, respectively |
| `Theorem U` | Universal phase law, Theorem 3.1 |
| `MC16.5` | Two-sided matching discount, Theorem 4.1. Lemma 4.2 uses the associated private planes |
| `MC16.1` | Carry synchronization in Lemma 5.3, including the [synchronizing digit argument](../lean/ROCore/Recovery.lean) |
| `MC16.15` | Integer recovery in Section 5. The estimates around (5.2) use the sufficient special case with one independent set per target residue and no exceptional residue classes. The correspondence does not assert verification of a more general transfer statement |
| `N01`, `N02` | The two height reductions in Proposition 1.2 |
| `N08` | [Integer carry for a common label pair](../lean/ROCore/Transfer.lean) in the extension to all widths (Lemma 5.4) |
| `N12` | Matching labels and registration for Theorem 4.1 and Lemma 4.2 |
