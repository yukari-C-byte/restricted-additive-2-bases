import ROCore.SampledEdges

noncomputable section
namespace ROCore.Sampled
open MeasureTheory Set PhaseSampling PhaseTable Quantization
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {M : ℕ} [NeZero M]

def rowTest {W : ℕ} (tag : Bool) (j : ZMod M × window W) : Finset (Site M W) := {(tag,j)}

theorem row_mem {W : ℕ} (tag : Bool) (ω : Site M W → Bool) (j : ZMod M × window W) :
    j ∈ realized (rowTest tag) ω ↔ ω (tag,j) = true := by simp [realized,rowTest,hits]

private theorem upper_tail {A E : Type*} [Fintype A] [Fintype E]
    (μ : A → Measure Bool) [∀ a, IsProbabilityMeasure (μ a)] (T : E → Finset A)
    (hd : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (δ : ℝ) (hδ : 0 < δ) :
    let P := Measure.pi μ
    let b := ∑ e, P.real (hits (T e))
    P.real {ω | b+δ ≤ ((realized T ω).card:ℝ)} ≤ b/δ^2 := by
  let P := Measure.pi μ
  let b := ∑ e, P.real (hits (T e))
  let S := {ω | b+δ ≤ ((realized T ω).card:ℝ)}
  change P.real S ≤ b/δ^2
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).2
  rw [←avg_mark P S,avg,Finset.sum_mul]
  apply le_trans _ (count_variance μ T hd)
  apply Finset.sum_le_sum
  intro ω _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  by_cases h : ω ∈ S
  · rw [mark,if_pos h,one_mul]
    change δ^2 ≤ (((realized T ω).card:ℝ)-b)^2
    change b+δ ≤ ((realized T ω).card:ℝ) at h
    exact sq_le_sq' (by linarith) (by linarith)
  · simp [mark,h,sq_nonneg]

/-- The same Bernoulli draw used for edge counts controls the actual row
cost. Its mean uses the mass of the original row and the prescribed inflation. -/
theorem row_cost {m k : ℕ} (hk : 0 < k) (L c : ℝ≥0) (B D : ZMod M → FM)
    (valid : ∀ j, prob (m := m) (k := k) L B D j ≤ 1) (tag : Bool) (μ₀ : FM)
    (hs : ∀ r, Supported ((if tag then D else B) r).toMeasure)
    (mass : (∑ r, ((if tag then D else B) r).toMeasure) = c • μ₀.toMeasure)
    (δ : ℝ) (hδ : 0 < δ) :
    let P := Measure.pi (siteLaw (m := m) (k := k) L B D)
    let T := rowTest (M := M) (W := m+k) tag
    let b := (↑(L*c) : ℝ) * μ₀.mass
    avg P (fun ω => ((realized T ω).card:ℝ)) = b ∧ P.real {ω | b+δ ≤ ((realized T ω).card:ℝ)} ≤ b/δ^2 := by
  let R := if tag then D else B
  let T := rowTest (M := M) (W := m+k) tag
  let μ := siteLaw (m := m) (k := k) L B D
  let P := Measure.pi μ
  haveI (j) : IsProbabilityMeasure (μ j) := coin_prob _ (valid j)
  have sep (i j) (h : i ≠ j) : Disjoint (T i) (T j) := by
    simp [T,rowTest,h,h.symm]
  have single (j : ZMod M × window (m+k)) :
      P.real (hits (T j)) = (intensity m k L R j.1 j.2).toReal := by
    rw [hit_prob]
    simp only [T,rowTest,Finset.prod_singleton,μ,siteLaw,measureReal_def,coin_true]
    rfl
  have full (r : ZMod M) :
      (∑ u : window (m+k), intensity m k L R r u) = ∑' u, intensity m k L R r u := by
    rw [Finset.sum_coe_sort]
    exact (tsum_eq_sum (fun u hu => outside m hk L R r (hs r) u hu)).symm
  have F : ∑ j : ZMod M × window (m+k), intensity m k L R j.1 j.2 =
      (↑(L*c):ℝ≥0∞)*μ₀.toMeasure univ := by
    rw [Fintype.sum_prod_type]
    simp_rw [full]
    exact total_intensity m hk L c R μ₀ mass
  have mean : ∑ j, P.real (hits (T j)) = (L*c:ℝ≥0) * (μ₀.mass:ℝ) := by
    simp_rw [single]
    have finite (j : ZMod M × window (m+k)) : intensity m k L R j.1 j.2 ≠ ⊤ :=
      ((valid (tag,j)).trans_lt ENNReal.one_lt_top).ne
    rw [← ENNReal.toReal_sum (fun j _ => finite j),F,ENNReal.toReal_mul,
      ← FiniteMeasure.ennreal_mass]
    rfl
  change avg P _ = _ ∧ P.real _ ≤ _
  rw [←mean]
  refine ⟨?_, upper_tail μ T sep δ hδ⟩
  convert count_mean μ T using 1
  · dsimp only [P,T]
    congr 1 <;> apply Subsingleton.elim
  · simp only [P,hit_prob]

/-- Uniform shortfall estimate for a color-specific integer quota. Pushing
the mean upward improves the bound, so a single certified floor works on all
interior targets of a block. -/
theorem quota_error {m k : ℕ} (hk : 0 < k) (L : ℝ≥0) (B D : ZMod M → FM)
    (valid : ∀ j, prob (m := m) (k := k) L B D j ≤ 1) (tag : Bool) (t r : ZMod M) (a : ℤ)
    (sep : tag = true ∨ r ≠ t-r) (hB : Supported (B r).toMeasure)
    (hD : Supported ((if tag then D else B) (t-r)).toMeasure)
    (K : ℕ) (b e : ℝ) (hb : 0 < b) (he : 0 < e)
    (hmean : b ≤ (load m k L B (if tag then D else B) t r a).toReal)
    (hq : (K:ℝ) ≤ (1-e)*b) :
    let P := Measure.pi (siteLaw (m := m) (k := k) L B D)
    let T := test (W := m+k) (b := a-carry t r) tag r (t-r)
    P.real {ω | (realized T ω).card < K} ≤ 1/(e^2*b) := by
  let μ := siteLaw (m := m) (k := k) L B D
  let P := Measure.pi μ
  let T := test (W := m+k) (b := a-carry t r) tag r (t-r)
  let z := (load m k L B (if tag then D else B) t r a).toReal
  have hz : 0 < z := hb.trans_le hmean
  have he1 : e ≤ 1 := by
    by_contra! hh
    exact (not_lt_of_ge ((Nat.cast_nonneg K).trans hq)) (mul_neg_of_neg_of_pos (sub_neg.mpr hh) hb)
  have qz : (K:ℝ) ≤ (1-e)*z := hq.trans (mul_le_mul_of_nonneg_left hmean (by linarith))
  haveI (j) : IsProbabilityMeasure (μ j) := coin_prob _ (valid j)
  haveI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.pi μ))
  have H := (sampled_color hk L B D valid tag t r a sep hB hD (e*z) (mul_pos he hz)).2
  change P.real _ ≤ _
  calc
    _ ≤ P.real {ω | ((realized T ω).card:ℝ) ≤ z-e*z} := by
      refine measureReal_mono ?_ (measure_ne_top P _)
      intro ω hω
      have hh : ((realized T ω).card:ℝ) < K := by exact_mod_cast (show (realized T ω).card < K from hω)
      change ((realized T ω).card:ℝ) ≤ _
      nlinarith only [hh,qz]
    _ ≤ z/(e*z)^2 := H
    _ = 1/(e^2*z) := by field_simp; ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hmean (sq_nonneg _))

#print axioms row_mem
#print axioms row_cost
#print axioms quota_error
end ROCore.Sampled
