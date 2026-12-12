# A Continuous Variational Principle for Restricted Additive 2-Bases

**Discovery Lab** · Research manuscript [v1.2.0](https://github.com/yukari-C-byte/restricted-additive-2-bases/releases/tag/v1.2.0) · 12 December 2026

[Paper (PDF)](paper/paper.pdf) · [LaTeX](paper/main.tex) · [中文导读](docs/research-zh.md) · [Lean verification](#lean-verification) · [Citation](CITATION.md) · [Research status](#research-status-and-disclaimer)

How small can a set of lattice points be if its pairwise sums must fill a rectangle exactly? At heights four and six, this reduces to a weighted problem on two rows of integers.

Write $I_n=\lbrace 0,\ldots,n\rbrace$. Two rows $B,C\subseteq I_n$ are *complete* if $B+B=B+C=I_{2n}$. Summands may repeat, the rows may overlap, and there is no condition on $C+C$. Let $F_{w,v}(n)$ be the minimum of $w|B|+v|C|$ over complete pairs.

## Continuous variational principle

Let $\Lambda$ be Lebesgue measure on $[0,2]$. A pair $(\mu,\nu)$ of finite nonnegative Borel measures supported on $[0,1]$ is *feasible* if

$$
\mu\ast\mu\ge 2\Lambda,\qquad \mu\ast\nu\ge\Lambda.
$$

Here $\ast$ denotes convolution and the inequalities hold on every Borel set. Write $\mathcal F$ for the set of feasible pairs and $|\mu|$ for total mass.

**Theorem 1.1.** For all $w,v>0$, the continuous minimum $T(w,v)$ is attained and

$$
\lim_{n\to\infty}\frac{F_{w,v}(n)}{\sqrt n}
= \min_{(\mu,\nu)\in\mathcal F}\bigl(w|\mu|+v|\nu|\bigr).
$$

## Full-width integer recovery

**Theorem 5.1.** Fix a feasible pair $(\mu,\nu)$ and any $\varepsilon>0$. For **every sufficiently large integer** $n$, a **single complete pair** $B,C\subseteq I_n$ satisfies both bounds

$$
\frac{|B|}{\sqrt n}\le |\mu|+\varepsilon,\qquad
\frac{|C|}{\sqrt n}\le |\nu|+\varepsilon.
$$

The measures may have atoms. Recovery controls the row sizes without prescribing a limiting distribution or an effective width threshold.

Applying recovery to a minimizing pair gives the upper bound in Theorem 1.1. Section 2 proves the lower bound by smoothing the row measures and repairing the diagonal and endpoint deficits.

### How the construction works

- A **common phase law** built from Singer difference sets assigns compatible roles to the two summands for every target (Theorem 3.1).
- The **two-sided matching discount** adapts the [anonymous restricted sparse ruler construction](docs/sources.md) so that both ends of an edge have the same cost (Theorem 4.1).
- Two coordinates on a **private plane** select a line (Lemma 4.2). Section 5 ensures that every slot in a retained block is occupied. **Synchronized carries** then allow a choice of summands with the required integer sum.

## Applications

### Restricted planar bases of heights four and six

Let $K_{2h}(n)$ be the least size of $A\subseteq I_n\times I_h$ with $A+A=I_{2n}\times I_{2h}$. The two outermost sum layers at each end force a complete pair. Proposition 1.2 gives the optimal row patterns and exact minima. Corollary 1.3 gives the leading terms as $n\to\infty$.

| Optimal rows | Minimum size |
| --- | --- |
| $(B,C,B)$ | $K_4(n)=F_{2,1}(n)$ $= T(2,1)\sqrt n+o(\sqrt n)$ |
| $(B,C,C,B)$ | $K_6(n)=F_{2,2}(n)$ $= T(2,2)\sqrt n+o(\sqrt n)$ |

Section 7 gives error bounds for approximating the variational constants. The paper leaves their closed forms undetermined.

### Ordinary postage-stamp range

Let $R(k)$ be the largest $r$ such that $I_r\subseteq A+A$ for some set $A$ of exactly $k$ nonnegative integers, counting zero. **Corollary 8.1** applies recovery to [Kwaśnicki’s 2019 profile](https://mathoverflow.net/questions/342763/minimization-problem-for-convolution#comment-856824) to obtain $\liminf_{k\to\infty} R(k)/k^2\ge\pi/8$.

Alzahrani (2016) reports Ford’s conjecture that the **upper limit** equals $\pi/8$. Corollary 8.1 leaves both the matching upper bound and the existence of a limit unresolved. See the [historical and mathematical comparison](docs/pi-eight-review.md).

## Lean verification

The [theorem table](verification/theorem-status.md) maps all 15 numbered results to their verification status. The [build guide](BUILD.md) specifies the toolchain and dependencies. The records below describe the original checks.

| Results | Lean proofs and verification records |
| --- | --- |
| Theorems 1.1 and 5.1, Corollary 1.3 | [Core theorems](lean/ROCore/FinalTheorems.lean) · [Reproduce](verification/README.md) · [Build record](verification/core-verification.json) |
| Five independently specified statements | [Comparison proofs](verification/Independent/Bridge/Results.lean) · [Reproduce](verification/Independent/README.md) · [Build record](verification/Independent/receipt.json) |
| Corollary 8.1 | [Range bound](verification/PiEight/PiEight.lean) · [Reproduce](verification/POSTAGE.md) · [Build record](verification/postage-verification.json) |

The restricted single-row limit in Section 6 is a paper deduction without a separate Lean check. Theorem 7.1 and the algorithm in Section 7 have paper proofs only. The [proof comparison](docs/proof-routes.md) explains where the manuscript and Lean arguments differ.

## What changed in version 1.2.0

In the released manuscript, Lemma 4.2 separates line selection from the availability of an edge. The proof of Lemma 5.2 counts both parts of each long set explicitly.

Five [Lean specifications](verification/Independent/README.md) were frozen from the v1.1.0 paper before the original Lean sources were consulted. The proofs reuse those sources to establish all five statements and four additional construction properties. The comparisons with the original existence statements are bidirectional for Theorems 3.1 and 4.1. For Lemmas 4.2, 5.2 and 5.3 the proofs go in the forward direction only.

## Citation and reuse

Cite **Discovery Lab**, version 1.2.0, and the result number. For a formal check, include the Lean declaration and toolchain. The [license terms](LICENSE.md) cover project-owned text (CC BY 4.0) and code (Apache-2.0).

This documentation update on `main` leaves the released manuscript unchanged. The [file checksums](SHA256SUMS) cover the current checkout.

[Citation and BibTeX](CITATION.md) · [Bibliography](paper/references.bib) · [Version record](VERSION.json) · [Changelog](CHANGELOG.md)

## Research Status and Disclaimer

Discovery Lab is an independent experimental research project exploring AI-driven scientific discovery under human supervision. This work is not an official OpenAI publication, and Discovery Lab is not affiliated with OpenAI.

AI systems made the mathematical discoveries reported here, developed the proofs, wrote the Lean formalization and prepared the manuscript. Separate AI reviewers examined the mathematics, the interpretation of the formal statements and the verification records. ChatGPT reviewed the editorial revision and the independent verification materials. Codex integrated the proofs and repeated the comparison checks for this edition. The human project lead set the goals and scope, supervised the research, coordinated verification and made decisions on attribution, licensing and publication. The work has yet to undergo formal peer review by human mathematicians.

Lean checks the variational principle, the height-four and height-six asymptotics, and the one-dimensional range bound. Formal verification covers only part of the mathematics and its proofs. In particular, the effective approximation and error bounds in Theorem 7.1 have an independently reviewed paper proof only. Even a theorem accepted by Lean may formalize a different statement from the one intended. Errors may also remain in the mathematical exposition, in the identification of proof dependencies, or in the verification tools.

The project maintainers have limited expertise in the mathematical fields concerned and cannot independently guarantee the correctness or originality of every result. We strongly recommend independent verification before citing, extending, applying, or otherwise relying on these conclusions. We welcome mathematical objections, counterexamples, independent verifications, and corrections.

### Research attribution

Earlier versions of this manuscript used GPT Astra as an AI research attribution. To avoid potential concerns regarding OpenAI's brand usage guidelines and any unintended impression of institutional affiliation or endorsement, the research attribution has been changed to Discovery Lab.

This change is solely a precaution concerning naming and attribution. It does not diminish, alter, or transfer the intellectual contributions made by the AI systems involved. The mathematical discoveries, proofs, and formalization remain explicitly credited to the AI systems that produced them.

## Feedback

Open an issue in this repository to submit a mathematical objection, counterexample, reproduction result or correction. Please identify the manuscript version and result number, and include the mathematical argument, earlier reference, or reproduction steps.

*We hope that this work will be useful to anyone interested in mathematics.*
