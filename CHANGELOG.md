# Version history

## 1.2.0 · 12 December 2026

- Preserves the [4 December documentation revision](https://github.com/yukari-C-byte/restricted-additive-2-bases/commit/7e6d7095bf8c2e5163e844cbd27347dd651d3528) following v1.1.0, including the explanation of historical labels and proof dependencies.
- Clarifies which slots can supply edges in Lemma 4.2 and checks occupancy in Section 5. The proof of Lemma 5.2 spells out the exact count $p+D$. All 15 results keep their numbers and the main conclusions are unchanged.
- Adds [five independently specified statements](verification/Independent/README.md), proofs using the original formalization, four additional construction properties and a reproducible audit. Only Theorems 3.1 and 4.1 have equivalences with their historical existence statements. The new count for the original long sets closes the gap in the [verification table](verification/theorem-status.md) for Lemma 5.2.
- Keeps the 106 core modules, the nine postage modules and the dependency pins unchanged. The new [build record](verification/Independent/receipt.json) covers the comparison and its dependencies. The earlier full builds retain their original dates and scope.

### Research attribution

Earlier versions of this manuscript used GPT Astra as an AI research attribution. To avoid potential concerns regarding OpenAI's brand usage guidelines and any unintended impression of institutional affiliation or endorsement, the research attribution has been changed to Discovery Lab.

This change is solely a precaution concerning naming and attribution. It does not diminish, alter, or transfer the intellectual contributions made by the AI systems involved. The mathematical discoveries, proofs, and formalization remain explicitly credited to the AI systems that produced them.

## 1.1.0 · 3 December 2026

This revision credits Ford's conjecture through Alzahrani and Kwaśnicki's continuous profile at the point of use. It distinguishes earlier convolution comparisons and one-sided matching methods from simultaneous integer recovery. Section 6 spells out the restricted single-row consequence on paper. The 15 numbered claims, Lean sources and recorded verification scope are unchanged. No new kernel replay is claimed.

## 1.0.0 · 30 November 2026

This edition contains the 17-page research manuscript, the Chinese exposition and the formalization. The manuscript incorporates the editorial revision reviewed independently by ChatGPT. Its publication label identifies this version. That editorial review was conducted by AI. The manuscript has yet to undergo formal peer review by human mathematicians.

The [theorem status table](verification/theorem-status.md) covers all 15 numbered results. The two main Lean endpoints and the separate one-dimensional range bound have recorded kernel checks. The effective approximation in Theorem 7.1 and its algorithm have a reviewed paper proof and no full Lean formalization. The edition preserves the checked sources of the 106 core modules and the nine modules of the postage extension. [Core evidence](verification/core-verification.json) · [Postage evidence](verification/postage-verification.json)

On 1 December 2026, the project description was revised in the manuscript and companion documents. The Chinese guide now cites results by their manuscript numbers, and the companion Markdown displays the corrected formula markup. The checksum list in that historical tree identifies its files. The SHA-256 of the English manuscript PDF is `b22d21faf8dd1285c8183e8d93f812f16cdd0c393409e15fad891a063f41ece2`.
