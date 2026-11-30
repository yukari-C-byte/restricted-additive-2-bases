# Reading Corollary 8.1

Section 8 of the manuscript defines the ordinary postage range, counts zero among the elements of a basis, and proves the lower bound on the lower limit. The final paragraph of the proof gives the equivalent counting convention for positive denominations. [Manuscript PDF](../paper/paper.pdf) · [Section 8 source](../paper/sections/postage.tex)

| To check | Public material |
| --- | --- |
| Feasibility of the continuous profile and its mass | [Profile calculation](../verification/PiEight/EndpointProfile.lean) · [Feasibility and terminal theorem](../verification/PiEight/PiEight.lean) |
| Recovery and padding to exactly the prescribed cardinality | [Full-width recovery](../lean/ROCore/FinalTheorems.lean) · [Cardinality conversion](../verification/PiEight/FixedCardinality.lean) |
| Ordinary range and the final quantified assertion | [Range conventions](../verification/PiEight/RangeMeaning.lean) · [Independent type query](../verification/PostalStatement.lean) |
| Scope and reproduction of the check | [Verification by theorem number](../verification/theorem-status.md) · [Reproduction instructions](../verification/POSTAGE.md) · [Recorded check](../verification/postage-verification.json) |

The comparison with Kohonen concerns the construction identified in the paper. Its source and the relationship between the written integral calculation and the Lean proof are documented separately. [Intellectual provenance](sources.md) · [Proof routes](proof-routes.md)
