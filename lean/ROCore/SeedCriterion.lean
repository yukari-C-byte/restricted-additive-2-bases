import ROCore.BalancedTransfer
import ROCore.Lower

noncomputable section
namespace ROCore
open Filter Transfer

/-- A finite, one-scale input for each tolerance. The bad lists count physical
addresses. Their square-root contribution includes the two boundary strips. -/
def SeedApproximation : Prop := ∀ w v : ℝ, 0 < w → 0 < v →
  ∀ μ ν, Feasible μ ν → ∀ δ : ℝ, 0 < δ →
    ∃ m l K : ℕ, 0 < l ∧ ∃ s : CoarseSeed m l K,
      let G := max s.selfBad.length s.mixedBad.length + 3*l
      let r := G.sqrt+1
      w*((s.outerRow.card+3*r : ℕ)/Real.sqrt (m+l : ℕ)) +
        v*((s.middleRow.card+r : ℕ)/Real.sqrt (m+l : ℕ)) ≤ cost w v μ ν + δ

theorem fullWidthRecovery_of_seedApproximation (h : SeedApproximation) : FullWidthRecovery := by
  intro w v hw hv μ ν hf ε he
  obtain ⟨m,l,K,hl,s,price⟩ := h w v hw hv μ ν hf (ε/2) (by positivity)
  let G := max s.selfBad.length s.mixedBad.length + 3*l
  let r := G.sqrt+1
  let a := (s.outerRow.card+3*r : ℕ)/Real.sqrt (m+l : ℕ)
  let b := (s.middleRow.card+r : ℕ)/Real.sqrt (m+l : ℕ)
  change w*a+v*b ≤ cost w v μ ν+ε/2 at price
  let e := ε/(2*(w+v))
  have ep : 0<e := div_pos he (by positivity)
  have iden : (w+v)*e = ε/2 := by dsimp [e]; field_simp; ring
  obtain ⟨N,hN⟩ := eventually_atTop.mp (normalized_seed hl s ep)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨B,C,hbc,x,y⟩ := hN n hn
  change (B.card:ℝ)/Real.sqrt n ≤ a+e at x
  change (C.card:ℝ)/Real.sqrt n ≤ b+e at y
  refine ⟨B,C,hbc,?_⟩
  rw [add_div,mul_div_assoc,mul_div_assoc]
  nlinarith only [mul_le_mul_of_nonneg_left x hw.le,mul_le_mul_of_nonneg_left y hv.le,iden,price]

theorem limits_of_seedApproximation (h : SeedApproximation) : VariationalLimit ∧ HeightLimits := by
  have hv := variationalLimit_of_fullWidthRecovery (fullWidthRecovery_of_seedApproximation h)
  exact ⟨hv,heightLimits_of_variationalLimit hv⟩

#print axioms fullWidthRecovery_of_seedApproximation
#print axioms limits_of_seedApproximation
end ROCore
