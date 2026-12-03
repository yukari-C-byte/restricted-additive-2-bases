# Reading Corollary 8.1

Section 8 of the manuscript defines the ordinary postage range, counts zero among the elements of a basis, and proves the lower bound on the lower limit. The final paragraph of the proof gives the equivalent counting convention for positive denominations. [Manuscript PDF](../paper/paper.pdf) · [Section 8 source](../paper/sections/postage.tex)

| To check | Public material |
| --- | --- |
| Feasibility of the continuous profile and its mass | [Profile calculation](../verification/PiEight/EndpointProfile.lean) · [Feasibility and terminal theorem](../verification/PiEight/PiEight.lean) |
| Recovery and padding to exactly the prescribed cardinality | [Full-width recovery](../lean/ROCore/FinalTheorems.lean) · [Cardinality conversion](../verification/PiEight/FixedCardinality.lean) |
| Ordinary range and the final quantified assertion | [Range conventions](../verification/PiEight/RangeMeaning.lean) · [Independent type query](../verification/PostalStatement.lean) |
| Scope and reproduction of the check | [Verification by theorem number](../verification/theorem-status.md) · [Reproduction instructions](../verification/POSTAGE.md) · [Recorded check](../verification/postage-verification.json) |

The comparison with Kohonen concerns the construction identified in the paper. Its source and the relationship between the written integral calculation and the Lean proof are documented separately. [Intellectual provenance](sources.md) · [Proof routes](proof-routes.md)

## Historical scope

[Alzahrani's 2016 thesis](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=kent1479595346428957&disposition=inline#page=6), pp. 1–3, attributes the conjectured ordinary **upper limit** π/8 to an unpublished note by Kevin Ford based on a continuous analogue. The project had recorded this attribution during the research. We have not obtained the note. Its precise model, trial functions and possible integer arguments remain unknown to us. With zero counted, the minimum size for range N is at most k exactly when R(k) is at least N. This gives the same upper limit in the two conventions.

In [Kurisuto Asutora's MathOverflow discussion](https://mathoverflow.net/questions/342763/minimization-problem-for-convolution), the question gives a one-ended inverse square root. [Mateusz Kwaśnicki's comment of 30 September 2019](https://mathoverflow.net/questions/342763/minimization-problem-for-convolution#comment856824_342763) gives exactly the two-ended trial after dilation. Setting f(x) = g(x/2) doubles its integral from 2/√π to 4/√π and doubles the convolution at the corresponding argument almost everywhere. Section 8 uses measure domination, which ignores isolated endpoint values. In the same discussion David E. Speyer (comment 857353) gives real coefficients with unit convolution coefficients. These weights alone give no set of distinct integer denominations of the requisite size. The profile citation records a mathematical precedent identified in review.

Recovery at **every sufficiently large width** allows a choice of width for each large k, followed by padding. Thus the ordinary **lower limit** is at least π/8. This improves the specific 85/294 bound in [Kohonen, eq. (1)](https://arxiv.org/pdf/1606.04770v2). It gives no matching ordinary upper bound, proof of convergence, or optimality of the trial. [Yu's restricted upper bound](https://doi.org/10.1090/S0002-9939-08-09430-6) concerns bases confined to the half range. For the ordinary upper bound see [Yu (2015)](https://doi.org/10.1016/j.jnt.2015.04.007).
