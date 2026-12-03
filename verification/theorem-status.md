# Which results does Lean verify?

The table follows the numbering in the [revised manuscript](../paper/paper.pdf). The 15 numbered statements retain their original numbering and coverage. The unnumbered restricted single-row limit in Section 6 is a paper deduction without a separate terminal check. The receipts below are historical. A **direct** correspondence means that a checked declaration expresses the mathematical assertion, allowing for the definitions and conventions stated here. **Derived** means that the assertion follows by combining or specializing the cited results. **Partial** identifies the part that the cited declarations check and the part supplied in the manuscript. **Paper only** identifies a result supported by a written proof and its mathematical review.

The paper reviews described here were conducted by separate AI reviewers within Discovery Lab. The manuscript has yet to undergo formal peer review by human mathematicians. The [project's research status and disclaimer](../README.md#research-status-and-disclaimer) explains the remaining limitations.

## Statement-by-statement correspondence

| Manuscript statement and research source | Status | What the declarations establish |
| --- | --- | --- |
| Theorem 1.1 · Variational principle · M16-08 · `thm:main` | Direct | [`ROCore.m16_08`][final] conjoins recovery of both rows by one witness at every sufficiently large width, the limit for all positive real weights, and attainment of the continuous minimum. Compare [feasibility][continuous], the [rowwise quantifiers][strong] and the [definitions of the limit and minimum][targets]. |
| Proposition 1.2 · Exact height reductions · M16-09, N01–02 · `prop:heights` | Direct | [`ROCore.height4_eq_F` and `ROCore.height6_eq_F`][discrete] identify the two minima at each natural half-width, including zero. The respective weight pairs are $(2,1)$ and $(2,2)$. |
| Corollary 1.3 · Height-four and height-six asymptotics · M16-09 · `cor:heights` | Direct | [`ROCore.m16_09`][final] gives both remainders in little $o$ notation along the natural numbers. Its proof uses `ROCore.heightLimits`, obtained from the variational limit. |
| Lemma 2.1 · Attainment and a cost bound · M16-08 · `lem:attain` | Partial | [`ROCore.minimumAttained`][attain] proves attainment. [`ROCore.T_nonneg`, `ROCore.T_le_cost` and `ROCore.feasible_nonempty`][continuous] give nonnegativity, comparison with a feasible cost, and the explicit feasible witness. The paper evaluates that witness at masses $3$ and $1$ to give $T(w,v)\le 3w+v$. The numerical upper bound is not an assertion of `minimumAttained`. |
| Lemma 2.2 · Finite-width lower estimate · M16-08, N05 · `lem:finite-lower` | Direct | [`ROCore.finite_lower`][lower] gives the displayed repair cost with coefficient $4$ and normalization $\sqrt{n+1}$. Its hypotheses allow nonnegative weights. The paper uses a disjoint split at the folding point to bound an intermediate cost more tightly. |
| Corollary 2.3 · Lower limit of the discrete optima · M16-08, N05 · `cor:lower` | Derived | [`ROCore.eventually_lower`][lower] gives $F_{w,v}(n)/\sqrt n\ge T(w,v)-\varepsilon$ eventually for every positive $\varepsilon$. This yields the displayed lower-limit inequality. |
| Theorem 3.1 · Universal phase law · Theorem U, M16-07 · `thm:phase-law` | Direct | [`ROCore.PhaseTable.universal_phase`, `CyclicLaw.ordered_eq_twice` and `universal_oriented_phase`][universal] give the all-target bound and the exact factor of two for the same law. The rational probability weights in the construction also define real probabilities. Recovery uses the law through [`ROCore.PhaseTable.phase_measure_split`][phasemeasures]. |
| Theorem 4.1 · Two-sided matching discount · MC16.5 · `thm:discount` | Direct | [`RO0001.Matching.mc16_5`][family] takes a prime $p$ and an exponent $k>0$, hence any prime power $q=p^k$. The encoded matchings have disjoint endpoints within each matching and unique edges across matchings. The theorem gives the subgroup size by an exact square identity and represents every group element on an edge of each matching. |
| Lemma 4.2 · Private planes and alternative edges · MC16.5, N12–13 · `lem:private-slots` | Derived | [`RO0001.Matching.private_slots`][slots] gives a representation for every eligible pair when the functional vanishes on the private line. [`ROCore.PrivateCoordinates.coordinate_slots`][coordinates] chooses a slot using two specified coordinate blocks and allows all other coordinates to vary. Both declarations retain the same subgroup-price identity. |
| Theorem 5.1 · Full-width row recovery · M16-08 · `thm:row-recovery` | Direct | [`ROCore.fullWidthRowRecovery`][final] takes both bounds on the same integer row pair. The [row predicate][model] requires equality with the whole integer interval for both sumsets. Division by $\sqrt n$ in the formal type agrees with the manuscript formula at all sufficiently large widths. The finite seed comes from [`ROCore.finite_row_seed`][seed]. |
| Lemma 5.2 · Long and short digit sets · M16-08, N07–09 · `lem:digit-fibres` | Partial | [`ROCore.Cyclic.factorial_pair`, `factorial_short`, `long_in_aperture` and `long_card_le`][cyclic] give modular long–long coverage, integer long–short coverage, the aperture and a cardinality upper bound. The manuscript gives the exact size $p+D$ for its chosen sets. The cited cardinality declaration states an inequality. |
| Lemma 5.3 · Carry synchronization · MC16.1, N11 · `lem:buffers` | Derived | [`ROCore.Buffers.exists_buffers`][buffers] gives arbitrarily large coprime periods, the row prices and an exception bound per long pair. [`ROCore.BufferResponse.bad_size` and `response`][response] collect the exceptions and prescribe one output for both incoming carries, with zero output for a mixed pair. Taking the per-pair error small and the period large gives the paper's single tolerance. [`ROCore.Deployment.economical_buffers`][economical] applies these estimates to the full digit system. |
| Lemma 5.4 · Extending a seed to all widths · M16-08, N03–04 and N06–10 · `lem:second-lift` | Direct | [`ROCore.Transfer.normalized_seed`][transfer] gives both eventual row bounds on one layout from a finite seed. It uses $G=\max(g_1,g_2)+3\ell$ and $R=\lfloor\sqrt G\rfloor+1$ with the separate additions $3R$ and $R$ in the two numerators. |
| Theorem 7.1 · Effective bounds on the variational constants · M16-10 · `thm:grid` | **Paper only** | The [paper proof][evaluation] proves a two-sided enclosure from the finite transport problem, with explicit hypotheses and error term. The rational rounding and finite evaluation in the same section also have paper proofs. Both the enclosure and the algorithm underwent an independent AI review on paper. There is no full Lean verification of these results. |
| Corollary 8.1 · Ordinary postage-stamp range · M16-11 · `cor:postage` | Direct, separate extension | [`Postage.pi_eight`][postend] proves $\liminf_{k\to\infty}R(k)/k^2\ge\pi/8$ without a profile hypothesis. [`Postage.profile_mass`][profile] computes $4/\sqrt\pi$ for the outer measure. [`Postage.endpoint_feasible` and `endpoint_middle_mass`][postend] give the two convolution inequalities and middle mass $2/\sqrt\pi$. [`Postage.fixed_cardinality`][fixed] obtains a restricted witness with exactly $k$ elements from Theorem 5.1. The [definition of `Postage.range`][fixed], the [bound for ordinary witnesses][meaning] and the [terminal type query][postquery] identify the normalized ordinary inclusive range. For $k>0$ the finite supremum is a maximum since zero is attainable. Summands may repeat and zero counts in $k$. |

## Evidence and independent reproduction

The [core receipt][corereceipt] identifies the historical baseline as receipt 409 / replay 04. A subsequent clean build compiled all 106 project modules from source, reused zero project objects and audited 325 declarations. The [core query][corequery] checks the two main endpoints, MC16.5 and both phase-law forms. The [postage receipt][postreceipt] separately records the nine freshly compiled extension modules, 16 axiom reports and the unconditional terminal query. Each of the five queried core declarations and the postage endpoint reports precisely `propext`, `Classical.choice`, and `Quot.sound`. These are results of the recorded builds. They depend on the pinned Lean 4.19.0 compiler and the external library binaries identified in the receipts.

To repeat the checks, start with the [core build instructions][corebuild] and then follow the [postage extension instructions][postbuild]. To inspect a specific dependency, use the [description and data for the declaration graph][graph]. For example, both core endpoints reach the private-slot construction, while the general matching theorem has a separate check. The [proof-route comparison][routes] explains choices in the written and formal proofs. The [intellectual provenance record][sources] documents ideas taken from earlier work.

Run the commands in the two build guides from the repository root unless a guide specifies a different directory.

[model]: ../lean/Model.lean
[continuous]: ../lean/ROCore/Continuous.lean
[strong]: ../lean/ROCore/StrongRecovery.lean
[targets]: ../lean/ROCore/Targets.lean
[final]: ../lean/ROCore/FinalTheorems.lean
[discrete]: ../lean/ROCore/Discrete.lean
[attain]: ../lean/ROCore/Attainment.lean
[lower]: ../lean/ROCore/Lower.lean
[universal]: ../lean/ROCore/UniversalLaw.lean
[phasemeasures]: ../lean/ROCore/PhaseMeasures.lean
[family]: ../lean/ROCore/MatchingFamily.lean
[slots]: ../lean/ROCore/Matching.lean
[coordinates]: ../lean/ROCore/PrivateCoordinates.lean
[seed]: ../lean/ROCore/TerminalSeed.lean
[cyclic]: ../lean/ROCore/Cyclic.lean
[buffers]: ../lean/ROCore/Buffers.lean
[response]: ../lean/ROCore/BufferResponse.lean
[economical]: ../lean/ROCore/EconomicalBuffers.lean
[transfer]: ../lean/ROCore/BalancedTransfer.lean
[evaluation]: ../paper/sections/evaluation.tex
[profile]: ../verification/PiEight/EndpointProfile.lean
[postend]: ../verification/PiEight/PiEight.lean
[fixed]: ../verification/PiEight/FixedCardinality.lean
[meaning]: ../verification/PiEight/RangeMeaning.lean
[postquery]: ../verification/PostalStatement.lean
[corequery]: ../verification/CoreStatements.lean
[corereceipt]: ../verification/core-verification.json
[postreceipt]: ../verification/postage-verification.json
[corebuild]: ../verification/README.md
[postbuild]: ../verification/POSTAGE.md
[graph]: ../docs/formal-graph.md
[routes]: ../docs/proof-routes.md
[sources]: ../docs/sources.md
