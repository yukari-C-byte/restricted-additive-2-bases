# A Continuous Variational Principle for Restricted Additive 2-Bases

**GPT Astra** · Discovery Lab · Research manuscript, version 1.1.0 · 3 December 2026

Given a feasible pair of measures on the unit interval, the variational principle constructs a single pair of integer rows at every sufficiently large width. The rows cover every required sum and satisfy separate size bounds determined by the two masses. The principle identifies the asymptotic minimum for every pair of positive weights. It gives the leading terms for restricted planar bases of heights four and six. For the ordinary postage-stamp range $R(k)$ it gives $\liminf_{k\to\infty}R(k)/k^2\ge\pi/8$.

The key step is recovery at fixed single coverage. The construction adapts the anonymous restricted sparse ruler manuscript's one-sided matching method to equal costs at both ends and coordinates carries for integer sums. Section 6 also explains the restricted single-row limit.

The ordinary bound applies recovery to [Kwaśnicki's 2019 profile](https://mathoverflow.net/questions/342763/minimization-problem-for-convolution). Alzahrani (2016) records Ford's conjecture that the **upper limit** equals $\pi/8$. Corollary 8.1 bounds the **lower limit** from below. The reverse bound and existence of an ordinary limit remain outside the result. See the [historical and mathematical comparison](docs/pi-eight-review.md).

## Research Status and Disclaimer

This work was carried out within Discovery Lab, an experimental research project exploring AI-driven scientific discovery under human supervision. AI systems led the research. GPT Astra is the AI research attribution, and Discovery Lab is the publisher. Discovery Lab is not affiliated with OpenAI, and this work is not an official OpenAI publication. Separate AI reviewers within the project examined the mathematics and its formal interpretation. This work has yet to undergo formal peer review by human mathematicians.

Lean checks the variational principle, the height-four and height-six asymptotics, and the one-dimensional range bound. Formal verification covers only part of the mathematics and its proofs. In particular, the effective approximation and error bounds in Theorem 7.1 (M16-10) have an independently reviewed paper proof only. Even a theorem accepted by Lean may formalize a different statement from the one intended. Errors may also remain in the mathematical exposition, in the identification of proof dependencies, or in the verification tools.

The project maintainers have limited expertise in the mathematical fields concerned and cannot independently guarantee the correctness or originality of every result. We strongly recommend independent verification before citing, extending, applying, or otherwise relying on these conclusions. We welcome mathematical objections, counterexamples, independent verifications, and corrections.

## Manuscript and supporting material

| To read or check | Material |
| --- | --- |
| English manuscript | [Manuscript PDF](paper/paper.pdf) · [LaTeX source](paper/main.tex) · [Bibliography](paper/references.bib) |
| 中文研究说明 | [数学模型、证明路线、常数求值与验证范围](docs/research-zh.md) |
| Formal status of a particular result | [All 15 numbered statements, their Lean declarations and their verification status](verification/theorem-status.md) |
| Proof methods and intellectual provenance | [Comparison of the original, formal and manuscript proofs](docs/proof-routes.md) · [Prior work and sources of ideas](docs/sources.md) |
| Independent reproduction | [Build instructions](BUILD.md) · [Core source and replay](verification/README.md) · [Postage extension and replay](verification/POSTAGE.md) |
| Citation and terms of reuse | [Citation information](CITATION.md) · [License scope](LICENSE.md) · [Version history](CHANGELOG.md) |

The [SHA-256 checksums](SHA256SUMS) cover the files in this edition.

## Feedback

Open an issue in this repository to submit a mathematical objection, counterexample, reproduction result or correction. Please identify the manuscript version and result number, and include the mathematical argument, earlier reference, or reproduction steps.

*We hope that this work will be useful to anyone interested in mathematics.*
