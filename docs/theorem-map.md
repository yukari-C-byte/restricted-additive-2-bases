# Manuscript statements and Lean declarations

The [statement-by-statement verification guide](../verification/theorem-status.md) uses the published theorem numbers. The table below identifies statements by LaTeX label so that pagination and section renumbering do not break citations. The path after each label opens its principal Lean source. The checked sources of the core have the identities in [the hash list](../verification/core-source-hashes.json). The basal evidence is receipt 409, replay 04. See [proof routes](proof-routes.md) for assumptions and alternate arguments.

| Paper label | Research locator | Formal name and relationship |
|---|---|---|
| `eq:constraints` | M16-08, domain | [`ROCore.Feasible`](../lean/ROCore/Continuous.lean) defines both supports and both inequalities on Borel sets |
| `thm:main` | M16-08 | [`ROCore.m16_08`](../lean/ROCore/FinalTheorems.lean) combines the same-witness recovery, positive-real-weight limit and attainment |
| `prop:heights` | N01/N02 | [`ROCore.height4_eq_F`, `ROCore.height6_eq_F`](../lean/ROCore/Discrete.lean) are exact equalities for every natural half-width |
| `cor:heights` | M16-09 | [`ROCore.m16_09`](../lean/ROCore/FinalTheorems.lean) gives both little-o statements |
| `lem:attain` | M16-08 attainment | [`ROCore.minimumAttained`](../lean/ROCore/Attainment.lean); the auxiliary price bound follows from the explicit pair in `feasible_nonempty` |
| `lem:finite-lower`, `cor:lower` | N05 | [`ROCore.finite_lower`, `ROCore.eventually_lower`](../lean/ROCore/Lower.lean) give the finite repair inequality and eventual lower bound |
| `thm:phase-law` | M16-07, U, N16–17 | [`ROCore.PhaseTable.universal_phase`, `ROCore.PhaseTable.universal_oriented_phase`](../lean/ROCore/UniversalLaw.lean); actual use through [`phase_measure_split`](../lean/ROCore/PhaseMeasures.lean) |
| `thm:discount` | MC16.5, N12 | [`RO0001.Matching.mc16_5`](../lean/ROCore/MatchingFamily.lean) encodes prime-power order, edge uniqueness, the exact square-cardinality identity and coverage |
| `lem:private-slots` | N12–13, alternatives within a slot | [`RO0001.Matching.private_slots`](../lean/ROCore/Matching.lean), [`ROCore.PrivateCoordinates.coordinate_slots`](../lean/ROCore/PrivateCoordinates.lean) give the representation used under the registration hypotheses |
| `lem:digit-fibres` | N07–09 | [`ROCore.Cyclic.factorial_pair`, `ROCore.Cyclic.factorial_short`](../lean/ROCore/Cyclic.lean), the long/long modular and long/short integer statements |
| `lem:buffers` | N11, MC16.1 | [`ROCore.Deployment.economical_buffers`](../lean/ROCore/EconomicalBuffers.lean) supplies size and error control for a finite deployment |
| `lem:second-lift` | N03–04, N06–10 | [`ROCore.Transfer.normalized_seed`](../lean/ROCore/BalancedTransfer.lean) gives both row bounds from the same seed |
| `eq:sampled-rows` | N13 | [`ROCore.Sampled.planned_draw`](../lean/ROCore/PlannedDraw.lean) supplies joint costs and a registration; paper uses its own slack convention |
| `eq:fiber-budget` | N11–15, sufficient special case of MC16.15 | [`ROCore.Deployment.economical_buffers`](../lean/ROCore/EconomicalBuffers.lean), [`ROCore.Deployment.realize_block`](../lean/ROCore/Deployment.lean) and [`ROCore.Sampled.Layout.priced_bands`](../lean/ROCore/BandSeed.lean) give the underlying witness, price and loss controls |
| `thm:row-recovery` | M16-08 recovery | [`ROCore.finite_row_seed`](../lean/ROCore/TerminalSeed.lean) and [`ROCore.fullWidthRowRecovery`](../lean/ROCore/FinalTheorems.lean). The projections are taken after one seed has been chosen |
| `thm:grid`, `eq:grid-bound`, `eq:rounded` | M16-10 | Independent paper review; no full Lean counterpart. The finite grid here has free masses and two transport problems |
| `cor:postage`, explicit profile | M16-11 witness | [`Postage.profile_mass`](../verification/PiEight/EndpointProfile.lean), [`Postage.endpoint_feasible` and `Postage.endpoint_middle_mass`](../verification/PiEight/PiEight.lean) supply the two finite measures, both measure inequalities and the masses |
| `cor:postage`, fixed-cardinality step | M16-11 cardinality conversion using M16-08 | [`Postage.fixed_cardinality`](../verification/PiEight/FixedCardinality.lean) uses `ROCore.fullWidthRowRecovery` and gives a restricted witness of exactly the prescribed size for all sufficiently large cardinalities |
| `cor:postage`, final assertion | M16-11, publication extension | [`Postage.pi_eight`](../verification/PiEight/PiEight.lean) proves the unconditional lower bound for the lower limit of the ordinary maximal inclusive range divided by the square of the cardinality |

The one-dimensional corollary has its own [paper section](../paper/sections/postage.tex), [source hashes](../verification/postage-source-hashes.json), [independent endpoint query](../verification/PostalStatement.lean) and [replay record](../verification/postage-verification.json). The endpoint counts zero. The convention counting only positive denominations follows by adjoining zero and shifting the size by one, as explained in the [reading guide to Corollary 8.1](pi-eight-review.md).

In the machine-readable project dependency list, each row is an actual reference from a core project constant to another core project constant. Library boundary edges are available in the internal source archive and the trace can be regenerated from compiled modules. The references include types, values and recursor data, so a path need not be a mathematical lemma invocation. See [the graph description](formal-graph.md).
