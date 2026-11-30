import FixedCardinality
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Postage
open Filter
open scoped Topology

def coefficient (k : ℕ) : ℝ := (range k : ℝ) / (k : ℝ)^2

theorem coefficient_le_one (k : ℕ) : coefficient k ≤ 1 := by
  classical
  have hu : range k ≤ k^2 := Finset.sup_le fun r hr =>
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [coefficient]
  · rw [coefficient,div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hk)),one_mul]
    exact_mod_cast hu

theorem coefficient_from_feasible {μ ν : ROCore.FM} (hf : ROCore.Feasible μ ν)
    (hp : 0 < (μ.mass:ℝ)) : 2 / (μ.mass : ℝ)^2 ≤ liminf coefficient atTop := by
  have hε (e : ℝ) (he : 0 < e) : 2 / ((μ.mass:ℝ) + e)^2 ≤ liminf coefficient atTop := by
    let d : ℝ := μ.mass + e
    have hd : 0 < d := add_pos hp he
    have hlim : Tendsto (fun k : ℕ => 2/d^2 - 2/(k:ℝ)^2) atTop (𝓝 (2/d^2)) := by
      have h0 := (tendsto_const_div_atTop_nhds_zero_nat 2).mul
        (tendsto_const_div_atTop_nhds_zero_nat 1)
      simpa only [div_mul_div_comm, mul_one, ← sq, zero_pow (by decide : 2 ≠ 0), sub_zero] using
        (tendsto_const_nhds (x := 2/d^2)).sub h0
    apply (le_liminf_iff (isCoboundedUnder_ge_of_le _ coefficient_le_one)
      (show IsBoundedUnder (· ≥ ·) atTop coefficient from
        ⟨0, (show ∀ᶠ k : ℕ in atTop, 0 ≤ coefficient k from
          Eventually.of_forall fun k => by unfold coefficient; positivity)⟩)).2
    intro c hc
    filter_upwards [hlim.eventually (lt_mem_nhds hc),fixed_cardinality hf he,
      eventually_ge_atTop 1] with k hlow hk hk1
    obtain ⟨A,hA,hcard⟩ := hk
    have hkpos : (0:ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
    have hr : 2*(⌊((k:ℝ)/d)^2⌋₊:ℝ) ≤ (range k:ℝ) := by exact_mod_cast le_range hA hcard
    have hflo := Nat.sub_one_lt_floor (((k:ℝ)/d)^2)
    apply hlow.trans_le
    rw [coefficient, le_div_iff₀ (sq_pos_of_pos hkpos)]
    calc
      (2/d^2-2/(k:ℝ)^2)*(k:ℝ)^2 = 2*(((k:ℝ)/d)^2-1) := by field_simp; ring
      _ ≤ _ := by linarith
  have hsmall := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsum := (tendsto_const_nhds (x := (μ.mass:ℝ))).add hsmall
  have hdiv := (tendsto_const_nhds (x := (2:ℝ))).div (hsum.pow 2) (by positivity)
  apply le_of_tendsto (by simpa only [add_zero] using hdiv)
  exact Eventually.of_forall fun i => hε _ (by positivity)

/-- The full numerical corollary follows once the endpoint density supplies this feasible pair. -/
theorem pi_eight_of_profile {μ ν : ROCore.FM} (hf : ROCore.Feasible μ ν)
    (hm : (μ.mass:ℝ) = 4 / Real.sqrt Real.pi) : Real.pi / 8 ≤ liminf coefficient atTop := by
  have hs := Real.sqrt_pos.2 Real.pi_pos
  have h := coefficient_from_feasible hf (by rw [hm]; positivity)
  rw [hm] at h
  convert h using 1
  field_simp
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

#print axioms coefficient_from_feasible
#print axioms pi_eight_of_profile
end Postage
