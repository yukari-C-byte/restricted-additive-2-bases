import ROCore.PhaseQuota
import ROCore.SamplingScale

noncomputable section
namespace ROCore.Sampled
open Set MeasureTheory PhaseSampling PhaseTable
open scoped ENNReal NNReal BigOperators
variable {M m k : ℕ} [NeZero M]
attribute [local instance] Classical.propDecidable

private theorem finite_mean (hk : 0 < k) (L : ℝ≥0) (B D : ZMod M → FM)
    (valid : ∀ j, prob (m := m) (k := k) L B D j ≤ 1)
    (hB : ∀ r, Supported (B r).toMeasure) (hD : ∀ r, Supported (D r).toMeasure)
    (b : Bool) (t r : ZMod M) (a : ℤ) :
    load m k L B (if b then D else B) t r a ≠ ⊤ := by
  have hs : Supported ((if b then D else B) (t-r)).toMeasure := by cases b <;> first | apply hB | apply hD
  rw [finite_load hk L _ _ r t a (hB r) hs]
  refine ENNReal.sum_ne_top.mpr (fun u _ => ENNReal.mul_ne_top ?_ ?_)
  · exact ((valid (leftSite r u)).trans_lt ENNReal.one_lt_top).ne
  · exact ((valid (rightSite b (t-r) u)).trans_lt ENNReal.one_lt_top).ne

/-- The coefficient used to round slots is a common lower bound on all
actual per-color means throughout the interior of the coarse aperture. -/
theorem coefficient_load {μ ν : FM} (hf : Feasible μ ν) (law : CyclicLaw M)
    (c L : ℝ≥0) (B D : ZMod M → FM)
    (splitRow : ∀ r, B r = scaleFM (c*weightNN law r) μ ∧ D r = scaleFM (c/M) ν)
    (hm : 0 < m) (hk : 0 < k)
    (valid : ∀ j, prob (m := m) (k := k) L B D j ≤ 1)
    (hB : ∀ r, Supported (B r).toMeasure) (hD : ∀ r, Supported (D r).toMeasure)
    (tag : Bool) (t r : ZMod M) (a : ℤ) (lo : 2*(k:ℤ)-2 ≤ a) (hi : a ≤ 2*(m:ℤ)-1) :
    (L:ℝ)^2*(unitMass m k).toReal/M * (coefficient law c tag t r:ℝ) ≤
      (load m k L B (if tag then D else B) t r a).toReal := by
  have h := color_loads hf law c L B D splitRow hm hk t r a lo hi
  have fin := finite_mean hk L B D valid hB hD tag t r a
  have nz : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  cases tag
  · by_cases ok : allowed law t r
    · have realbound := ENNReal.toReal_mono fin (h.1 ok)
      simp only [coefficient,Bool.false_eq_true,if_false,if_pos ok,NNReal.coe_mul,
        NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_natCast,ENNReal.toReal_mul,ENNReal.coe_toReal,
        ENNReal.toReal_ofNat] at realbound ⊢
      apply le_trans (le_of_eq ?_) realbound
      field_simp <;> ring
    · simp [coefficient,ok]
  · have realbound := ENNReal.toReal_mono fin h.2
    simp only [coefficient,if_true,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_div,
      NNReal.coe_natCast,ENNReal.toReal_mul,ENNReal.coe_toReal] at realbound ⊢
    apply le_trans (le_of_eq ?_) realbound
    ring

/-- The amplitude A*n preserves strict multiplicative slack when the
histogram aperture is h*n² and the smoothing length is n². -/
theorem square_load_scale (h : ℕ) (hh : 0 < h) (A : ℝ≥0) (b : ℝ)
    (slack : b*(h:ℝ)*M < (A:ℝ)^2) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      b ≤ ((A:ℝ)*n)^2 * (unitMass (h*n^2) (n^2)).toReal / M := by
  let g := (A:ℝ)^2 - b*h*M
  have hg : 0 < g := sub_pos.mpr slack
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt ((A:ℝ)^2/g)
  refine ⟨n₀+1,fun n hn => ?_⟩
  have hn' : 0 < n := by omega
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hs : n₀ ≤ n^2 := by nlinarith
  have hg' := (div_le_iff₀ hg).mp (hn₀.le.trans (show (n₀:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hs))
  have hm : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  have hhr : (0:ℝ) < h := by exact_mod_cast hh
  have hu : 0 ≤ (((n^2:ℕ):ℝ)-1)/((h*n^2:ℕ):ℝ) := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n^2 by nlinarith))
  rw [unitMass, ENNReal.toReal_mul, ENNReal.toReal_ofReal hu, ENNReal.toReal_inv,
    ENNReal.toReal_natCast,Nat.cast_mul,Nat.cast_pow]
  have eq : ((A:ℝ)*n)^2 * (((n:ℝ)^2)⁻¹ * (((n:ℝ)^2-1)/(h*(n:ℝ)^2))) / M =
      (A:ℝ)^2*((n:ℝ)^2-1) / ((n:ℝ)^2*h*M) := by field_simp; ring
  rw [eq]
  apply (le_div_iff₀ (by positivity)).mpr
  dsimp [g] at hg'
  nlinarith only [hg']

#print axioms coefficient_load
#print axioms square_load_scale
end ROCore.Sampled
