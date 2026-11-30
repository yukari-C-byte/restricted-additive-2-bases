import ROCore.AmplifiedSeed
import ROCore.SeedCriterion

noncomputable section
namespace ROCore.Amplified
open Finset Transfer RO

def losses (m T M : ℕ) (C : Finset ℤ) (D : ℤ → Finset ℤ) :=
  (C.card+3*M)*T + ∑ s ∈ J (2*m), (D s).card

/-- U and V may be taken to be the sums of the integer fiber cardinalities in
`make_seed`. The additional 3M here belongs to the second amplification. -/
def priced (w v target : ℝ) : Prop :=
  ∃ m T M K U V : ℕ, ∃ C E : Finset ℤ, ∃ D F : ℤ → Finset ℤ, 0 < T ∧ 0 < M ∧
    (∃ W : CoarseSeed (width m T M) M K,
      W.outerRow.card ≤ U ∧ W.middleRow.card ≤ V ∧
      W.selfBad.length ≤ losses m T M C D ∧ W.mixedBad.length ≤ losses m T M E F) ∧
    (w*U + v*V + (3*w+v)*(Real.sqrt (max (losses m T M C D) (losses m T M E F) + 3*M : ℕ)+1)) /
      (Real.sqrt T * Real.sqrt (m+M:ℕ)) ≤ target

theorem seedApproximation_of_priced
    (build : ∀ w v : ℝ, 0 < w → 0 < v → ∀ μ ν, Feasible μ ν → ∀ δ : ℝ, 0 < δ →
      priced w v (cost w v μ ν + δ)) : SeedApproximation := by
  intro w v hw hv μ ν hf δ hδ
  obtain ⟨m,T,M,K,U,V,C,E,D,F,hT,hM,⟨W,hu,hv',h₁,h₂⟩,price⟩ := build w v hw hv μ ν hf δ hδ
  refine ⟨width m T M,M,K,hM,W,?_⟩
  let g := max W.selfBad.length W.mixedBad.length + 3*M
  let G := max (losses m T M C D) (losses m T M E F) + 3*M
  have gg : g ≤ G := Nat.add_le_add_right (max_le_max h₁ h₂) _
  have hs : (g.sqrt:ℝ) ≤ Real.sqrt G := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show g.sqrt^2 ≤ G by simpa [pow_two] using (Nat.sqrt_le g).trans gg)
  have wh : width m T M + M = T*(m+M) := by
    dsimp [width]
    calc
      _ = T*m+M*((T-1)+1) := by ring
      _ = _ := by rw [show T-1+1=T by omega]; ring
  have denom : Real.sqrt (width m T M + M : ℕ) = Real.sqrt T * Real.sqrt (m+M:ℕ) := by
    rw [wh,Nat.cast_mul,Real.sqrt_mul (by positivity)]
  change w*((W.outerRow.card+3*(g.sqrt+1):ℕ)/Real.sqrt (width m T M + M : ℕ)) +
    v*((W.middleRow.card+(g.sqrt+1):ℕ)/Real.sqrt (width m T M + M : ℕ)) ≤ _
  rw [denom, mul_div_assoc', mul_div_assoc', ← add_div]
  apply le_trans _ price
  apply div_le_div_of_nonneg_right _ (by positivity)
  change _ ≤ w*U+v*V+(3*w+v)*(Real.sqrt G + 1)
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have bu := mul_le_mul_of_nonneg_left (show (W.outerRow.card:ℝ) ≤ U by exact_mod_cast hu) hw.le
  have bv := mul_le_mul_of_nonneg_left (show (W.middleRow.card:ℝ) ≤ V by exact_mod_cast hv') hv.le
  have be := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 3*w+v)
  linarith only [bu,bv,be]

#print axioms seedApproximation_of_priced
end ROCore.Amplified
