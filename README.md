# A Continuous Variational Principle for Restricted Additive 2-Bases

**Discovery Lab** · Research manuscript, version 1.2.0 · 12 December 2026

[Read the paper](paper/paper.pdf) · [Theorem table](verification/theorem-status.md) · [Five independently specified statements](verification/Independent/README.md) · [Reproduce the checks](BUILD.md)

Given a feasible pair of measures on the unit interval, the variational principle constructs a single pair of integer rows at every sufficiently large width. The rows cover every required sum and satisfy separate size bounds determined by the two masses. The principle identifies the asymptotic minimum for every pair of positive weights. It gives the leading terms for restricted planar bases of heights four and six. For the ordinary postage-stamp range $R(k)$ it gives $\liminf_{k\to\infty}R(k)/k^2\ge\pi/8$.

The key step is recovery at fixed single coverage. The construction adapts the anonymous restricted sparse ruler manuscript's one-sided matching method to equal costs at both ends and coordinates carries for integer sums. Section 6 also explains the restricted single-row limit.

The ordinary bound applies recovery to [Kwaśnicki's 2019 profile](https://mathoverflow.net/questions/342763/minimization-problem-for-convolution). Alzahrani (2016) records Ford's conjecture that the **upper limit** equals $\pi/8$. Corollary 8.1 bounds the **lower limit** from below. The reverse bound and existence of an ordinary limit remain outside the result. See the [historical and mathematical comparison](docs/pi-eight-review.md).

## Research Status and Disclaimer

Discovery Lab is an independent experimental research project exploring AI-driven scientific discovery under human supervision. This work is not an official OpenAI publication, and Discovery Lab is not affiliated with OpenAI.

AI systems made the mathematical discoveries reported here, developed the proofs, wrote the Lean formalization and prepared the manuscript. Separate AI reviewers examined the mathematics, the interpretation of the formal statements and the verification records. ChatGPT reviewed the editorial revision and the independent verification materials. Codex integrated the proofs and repeated the comparison checks for this edition. The human project lead set the goals and scope, supervised the research, coordinated verification and made decisions on attribution, licensing and publication. The work has yet to undergo formal peer review by human mathematicians.

Lean checks the variational principle, the height-four and height-six asymptotics, and the one-dimensional range bound. Formal verification covers only part of the mathematics and its proofs. In particular, the effective approximation and error bounds in Theorem 7.1 have an independently reviewed paper proof only. Even a theorem accepted by Lean may formalize a different statement from the one intended. Errors may also remain in the mathematical exposition, in the identification of proof dependencies, or in the verification tools.

The project maintainers have limited expertise in the mathematical fields concerned and cannot independently guarantee the correctness or originality of every result. We strongly recommend independent verification before citing, extending, applying, or otherwise relying on these conclusions. We welcome mathematical objections, counterexamples, independent verifications, and corrections.

## What changed in version 1.2.0

Lemma 4.2 distinguishes choosing a line from finding an edge on that line. Section 5 verifies that the slots used for recovery are occupied. The proof of Lemma 5.2 now counts both parts of each long set explicitly.

Five Lean specifications were frozen from the version 1.1.0 paper before the original Lean sources were consulted. Subsequent proofs use those sources to establish all five specifications and four additional construction properties. Theorems 3.1 and 4.1 also have equivalence proofs for the two formulations of each existence statement. For Lemmas 4.2, 5.2 and 5.3 the comparison with the historical interfaces is in the forward direction. The [comparison and audit](verification/Independent/README.md) explain how the proofs depend on the earlier work.

### Research attribution

Earlier versions of this manuscript used GPT Astra as an AI research attribution. To avoid potential concerns regarding OpenAI's brand usage guidelines and any unintended impression of institutional affiliation or endorsement, the research attribution has been changed to Discovery Lab.

This change is solely a precaution concerning naming and attribution. It does not diminish, alter, or transfer the intellectual contributions made by the AI systems involved. The mathematical discoveries, proofs, and formalization remain explicitly credited to the AI systems that produced them.

## Manuscript and supporting material

| To read or check | Material |
| --- | --- |
| English manuscript | [Manuscript PDF](paper/paper.pdf) · [LaTeX source](paper/main.tex) · [Bibliography](paper/references.bib) |
| 中文研究说明 | [数学模型、证明路线、常数求值与验证范围](docs/research-zh.md) |
| Formal status of a particular result | [All 15 numbered statements, their Lean declarations and their verification status](verification/theorem-status.md) |
| Proof methods and intellectual provenance | [Comparison of the original, formal and manuscript proofs](docs/proof-routes.md) · [Prior work and sources of ideas](docs/sources.md) |
| Independent reproduction | [Build instructions](BUILD.md) · [Core source and replay](verification/README.md) · [Postage extension and replay](verification/POSTAGE.md) |
| Citation and terms of reuse | [Citation information](CITATION.md) · [License scope](LICENSE.md) · [Version history](CHANGELOG.md) |

The [version record](VERSION.json) identifies the inputs. The [SHA-256 checksums](SHA256SUMS) cover the files in this edition.

## Feedback

Open an issue in this repository to submit a mathematical objection, counterexample, reproduction result or correction. Please identify the manuscript version and result number, and include the mathematical argument, earlier reference, or reproduction steps.

*We hope that this work will be useful to anyone interested in mathematics.*
