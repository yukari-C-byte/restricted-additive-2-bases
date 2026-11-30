import ROCore.FinalTheorems

noncomputable section
namespace Postage
open Filter Finset
open scoped Topology

/-- A restricted basis of inclusive range `2*n`, counting zero in its size. -/
def Restricted (n : ℕ) (A : Finset ℤ) : Prop :=
  A ⊆ RO.J n ∧ RO.ISum A A = RO.J (2*n)

theorem pad {n k : ℕ} {B : Finset ℤ} (h : Restricted n B)
    (hB : B.card ≤ k) (hk : k ≤ n+1) : ∃ A, Restricted n A ∧ A.card = k := by
  have hcard : (RO.J n).card = n + 1 := by simp [RO.J, Int.card_Icc]
  obtain ⟨A,hBA,hAJ,hAk⟩ := Finset.exists_subsuperset_card_eq h.1 hB (hcard ▸ hk)
  refine ⟨A,⟨hAJ,Finset.Subset.antisymm (RO.sum_subset hAJ hAJ) ?_⟩,hAk⟩
  intro x hx
  rw [← h.2] at hx
  obtain ⟨a,ha,b,hb,hab⟩ := RO.mem_ISum.mp hx
  exact RO.mem_ISum.mpr ⟨a,hBA ha,b,hBA hb,hab⟩

open Classical in
/-- Ordinary maximal inclusive range, with an explicit bound from the ordered pairs. -/
def range (k : ℕ) : ℕ := ((Finset.range (k^2+1)).filter fun r =>
    ∃ A : Finset ℤ, A.card = k ∧ (∀ a ∈ A, 0 ≤ a) ∧ RO.J r ⊆ RO.ISum A A).sup id
  
attribute [local instance] Classical.propDecidable in
/-- Every restricted witness gives an ordinary range lower bound. -/
theorem le_range {n k : ℕ} {A : Finset ℤ} (h : Restricted n A) (hk : A.card = k) :
    2*n ≤ range k := by
  have hcard : 2*n + 1 ≤ k^2 := by
    have hc := Finset.card_image_le (s := A ×ˢ A) (f := fun p : ℤ × ℤ => p.1+p.2)
    change (RO.ISum A A).card ≤ _ at hc
    rw [h.2,RO.J, Int.card_Icc] at hc
    simp [hk,pow_two] at hc
    exact_mod_cast (by simpa only [pow_two] using hc : (2:ℤ)*n+1 ≤ (k:ℤ)^2)
  unfold range
  apply Finset.le_sup (f := id) (b := 2*n)
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),A,hk,?_,h.2.ge⟩
  exact fun a ha => (Finset.mem_Icc.mp (h.1 ha)).1

/-- For every positive tolerance and all large cardinalities, the prescribed half-width is
realized by a restricted basis. This is conditional only on the stated feasible pair. -/
theorem fixed_cardinality {μ ν : ROCore.FM} (hf : ROCore.Feasible μ ν)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ k : ℕ in atTop,
    let n := ⌊((k : ℝ) / (μ.mass + ε))^2⌋₊
    ∃ A : Finset ℤ, Restricted n A ∧ A.card = k := by
  let d : ℝ := μ.mass + ε
  have hd : 0 < d := add_pos_of_nonneg_of_pos μ.mass.coe_nonneg he
  obtain ⟨N,hN⟩ := ROCore.fullWidthRowRecovery μ ν hf ε he
  obtain ⟨K,hK⟩ := exists_nat_ge (max ((N : ℝ)*d^2) (max (d^2) 1))
  filter_upwards [eventually_ge_atTop K] with k hk
  have hbig := hK.trans (Nat.cast_le.mpr hk : (K:ℝ) ≤ k)
  have h1 : (1:ℝ) ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hbig)
  have hd2 : d^2 ≤ (k:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hbig)
  have hN2 : (N:ℝ)*d^2 ≤ k := (le_max_left _ _).trans hbig
  let n := ⌊((k:ℝ)/d)^2⌋₊
  have hnN : N ≤ n := by
    apply Nat.le_floor
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos hd)]
    exact hN2.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg (α:=ℝ) k)])
  have hnk : k ≤ n := by
    apply Nat.le_floor
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos hd)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd2) (Nat.cast_nonneg (α:=ℝ) k)]
  have hnpos : 0 < n := lt_of_lt_of_le (by exact_mod_cast (lt_of_lt_of_le zero_lt_one h1)) hnk
  obtain ⟨B,C,hBC,hB,_⟩ := hN n hnN
  have hflo : (n:ℝ) ≤ ((k:ℝ)/d)^2 := Nat.floor_le (sq_nonneg _)
  have hs : Real.sqrt n ≤ (k:ℝ)/d := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,hflo⟩
  have hb : (B.card:ℝ) ≤ k := calc
    _ ≤ d * Real.sqrt n := (div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hnpos))).mp hB
    _ ≤ d * ((k:ℝ)/d) := mul_le_mul_of_nonneg_left hs hd.le
    _ = k := by field_simp
  exact pad (n := n) ⟨hBC.1,hBC.2.2.1⟩ (by exact_mod_cast hb) (Nat.le_succ_of_le hnk)

#print axioms pad
#print axioms le_range
#print axioms fixed_cardinality
end Postage
