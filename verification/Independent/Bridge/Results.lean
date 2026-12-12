import Bridge.Phase
import Bridge.MatchingConverse
import Bridge.Exact
import Bridge.Digits
import Bridge.CarryShape

/-! Independent transports, with the unchanged frozen Prop as the joint target. -/
set_option autoImplicit false
namespace Comparison
open RO0001

/-- Parametric forward conversion. Unlike a constant implication this consumes
the supplied historical witness at the given prime power and matching family. -/
theorem forward41 (orig : Historical41) : Theorem41 := by
  intro q hq
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hq
  letI : Fact p.Prime := ⟨hp⟩
  intro X B _ _ G E he
  obtain ⟨V,g,f,P,pr,hc⟩ :=
    orig p k hk.ne' (matchingEmbedding he) (matching_unique he)
  refine ⟨V,g,f,P,fun v => (price_iff_square _ _ _).mpr (pr v),?_⟩
  intro d z
  obtain ⟨i,a,ha,b,hb,e⟩ := hc d z
  exact ⟨i,a,ha,b,hb,e⟩

theorem matching_equiv : Historical41 ↔ Theorem41 := ⟨forward41, reverse41⟩

/-- Five historical proof routes, without introducing additional hypotheses. -/
theorem allFive : RO0001.PhaseOne :=
  ⟨phase31, matching41, planes42, digits52, carry53⟩

/-- Proof-level targets recorded separately at the time of the blind freeze. -/
theorem extraTargets :
    Lemma42Exact ∧ Lemma42Filled ∧ Lemma52Construction ∧ Lemma53Construction :=
  ⟨exact42, filled42, digits52Construction, carryShape53⟩

end Comparison
