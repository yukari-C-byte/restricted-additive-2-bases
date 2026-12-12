import RO0001

/-! RO-0001, phase 1. These five propositions are open specifications.
See RO0001.Links for proved implications, and Audit.lean for the check transcript. -/
set_option autoImplicit false
namespace RO0001

def PhaseOne : Prop := Theorem31 ∧ Theorem41 ∧ Lemma42 ∧ Lemma52 ∧ Lemma53

end RO0001
