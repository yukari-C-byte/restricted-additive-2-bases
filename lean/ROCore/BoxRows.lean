import ROCore.Quantization
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Data.Int.Interval

noncomputable section
namespace ROCore.Quantization
open MeasureTheory Set
open scoped ENNReal

/-- Uniform finite jitter on the k consecutive integer sites starting at zero. -/
def box (k : ℕ) : Measure ℤ :=
  (k : ℝ≥0∞)⁻¹ • Measure.count.restrict (Ico (0:ℤ) k)

theorem box_probability {k : ℕ} (hk : 0 < k) : IsProbabilityMeasure (box k) := by
  constructor
  simp only [box, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ← Finset.coe_Ico, Measure.count_apply_finset, Int.card_Ico, sub_zero,
    Int.toNat_natCast]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top _)

private theorem box_point (k : ℕ) (x : ℤ) :
    box k {x} = if x ∈ Ico (0:ℤ) k then (k:ℝ≥0∞)⁻¹ else 0 := by
  classical
  by_cases hx : x ∈ Ico (0:ℤ) k
  · have hsub : {x} ⊆ Ico (0:ℤ) k := singleton_subset_iff.mpr hx
    simp [box, Measure.smul_apply, Measure.restrict_apply, inter_eq_left.mpr hsub, hx]
  · simp [box, Measure.smul_apply, Measure.restrict_apply, hx]

theorem blur_point (ρ : Measure ℤ) {k : ℕ} (hk : 0 < k) (a : ℤ) :
    (ρ.conv (box k)) {a} = (k : ℝ≥0∞)⁻¹ * ρ (Icc (a-k+1) a) := by
  letI := box_probability hk
  rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton _),
    Measure.prod_apply ((measurableSet_singleton _).preimage measurable_add)]
  rw [← lintegral_indicator_const measurableSet_Icc]
  apply lintegral_congr
  intro x
  have pre : (fun y : ℤ => x+y) ⁻¹' {a} = {a-x} := by ext y; change x+y=a ↔ y=a-x; omega
  change box k ((fun y : ℤ => x+y) ⁻¹' {a}) = _
  rw [pre, box_point]
  by_cases hx : x ∈ Icc (a-k+1) a
  · have hy : a-x ∈ Ico (0:ℤ) k := by rcases hx with ⟨l,u⟩; constructor <;> omega
    simp [hy, hx]
  · have hy : a-x ∉ Ico (0:ℤ) k := by
      rintro ⟨l,u⟩
      apply hx
      constructor <;> omega
    simp [hy, hx]

/-- A second independent jitter preserves any uniform singleton lower bound
on the preceding k sites. -/
theorem second_box (ρ : Measure ℤ) [SFinite ρ] {k : ℕ} (hk : 0 < k) (a : ℤ)
    (d : ℝ≥0∞) (lower : ∀ i ∈ Ico (0:ℤ) k, d ≤ ρ {a-i}) :
    d ≤ (ρ.conv (box k)) {a} := by
  letI := box_probability hk
  have supp : ∀ᵐ i ∂box k, i ∈ Ico (0:ℤ) k := by
    rw [ae_iff]
    change box k (Ico (0:ℤ) k)ᶜ = 0
    simp [box, Measure.smul_apply, Measure.restrict_apply, measurableSet_Ico]
  rw [Measure.conv_comm, Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton _),
    Measure.prod_apply ((measurableSet_singleton _).preimage measurable_add)]
  calc
    d = ∫⁻ _ : ℤ, d ∂box k := by simp
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [supp] with i hi
      change d ≤ ρ ((fun y : ℤ => i+y) ⁻¹' {a})
      have pre : (fun y : ℤ => i+y) ⁻¹' {a} = {a-i} := by ext y; change i+y=a ↔ y=a-i; omega
      rw [pre]
      exact lower i hi

def boxRow (m : ℕ) (k : ℕ) (μ : FM) : Measure ℤ := (histogram m μ).conv (box k)

theorem boxRow_mass (m : ℕ) {k : ℕ} (hk : 0 < k) (μ : FM) :
    boxRow m k μ univ = μ.toMeasure univ := by
  letI := box_probability hk
  rw [boxRow, Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, preimage_univ,
    ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := box k), mul_one, histogram,
    Measure.map_apply (measurable_bin _) MeasurableSet.univ, preimage_univ]

theorem boxRow_bound (m : ℕ) {k : ℕ} (hk : 0 < k) (μ : FM) (a : ℤ) :
    boxRow m k μ {a} ≤ (k:ℝ≥0∞)⁻¹ * μ.toMeasure univ := by
  rw [boxRow, blur_point _ hk]
  apply mul_le_mul_left'
  calc
    _ ≤ histogram (m:ℝ) μ univ := measure_mono (subset_univ _)
    _ = _ := by rw [histogram, Measure.map_apply (measurable_bin _) MeasurableSet.univ, preimage_univ]

theorem boxRow_supported (m : ℕ) {k : ℕ} (hk : 0 < k) {μ : FM} (hs : Supported μ.toMeasure) :
    ∀ᵐ z ∂boxRow m k μ, z ∈ Icc (0:ℤ) ((m:ℤ)+k-1) := by
  letI := box_probability hk
  have hμ : ∀ᵐ x ∂μ.toMeasure, x ∈ Icc (0:ℝ) 1 := ae_iff.mpr hs
  have hH : ∀ᵐ i ∂histogram m μ, i ∈ Icc (0:ℤ) m := by
    apply (ae_map_iff (measurable_bin (m:ℝ)).aemeasurable measurableSet_Icc).mpr
    filter_upwards [hμ] with x hx
    refine ⟨Int.le_floor.mpr ?_, ?_⟩
    · simpa using mul_nonneg (Nat.cast_nonneg m) hx.1
    · apply Int.floor_le_iff.mpr
      have h := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg m : (0:ℝ) ≤ m)
      push_cast
      linarith
  have hbox : ∀ᵐ i ∂box k, i ∈ Ico (0:ℤ) k := by
    rw [ae_iff]
    change box k (Ico (0:ℤ) k)ᶜ = 0
    simp [box, Measure.smul_apply, Measure.restrict_apply, measurableSet_Ico]
  unfold boxRow Measure.conv
  apply (ae_map_iff measurable_add.aemeasurable measurableSet_Icc).mpr
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_add)).mpr
  filter_upwards [hH] with x hx
  filter_upwards [hbox] with y hy
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hy0,hy1⟩ := hy
  change 0 ≤ x+y ∧ x+y ≤ (m:ℤ)+k-1
  constructor <;> omega

private instance (m : ℝ) (μ : FM) : IsFiniteMeasure (histogram m μ) := by
  unfold histogram
  infer_instance

private theorem paired (m k : ℕ) (hk : 0 < k) (μ ν : FM) :
    (boxRow m k μ).conv (boxRow m k ν) =
      (((histogram m μ).conv (histogram m ν)).conv (box k)).conv (box k) := by
  letI := box_probability hk
  unfold boxRow
  rw [Measure.conv_assoc, ← Measure.conv_assoc (box k) (histogram m ν) (box k),
    Measure.conv_comm (box k) (histogram m ν), Measure.conv_assoc (histogram m ν) (box k) (box k),
    ← Measure.conv_assoc, ← Measure.conv_assoc]

/-- Each interior physical site receives the prescribed two-layer capacity
after rounding both rows and adding an independent uniform box to each. -/
theorem feasible_atoms {μ ν : FM} (h : Feasible μ ν) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (a : ℤ) (lo : 2*(k:ℤ)-3 ≤ a) (hi : a ≤ 2*(m:ℤ)-1) :
    let d := ENNReal.ofReal (((k:ℝ)-1)/m)
    (k:ℝ≥0∞)⁻¹ * (d+d) ≤ ((boxRow m k μ).conv (boxRow m k μ)) {a} ∧
    (k:ℝ≥0∞)⁻¹ * d ≤ ((boxRow m k μ).conv (boxRow m k ν)) {a} := by
  letI := box_probability hk
  have windows (i : ℤ) (hin : i ∈ Ico (0:ℤ) k) :
      let d := ENNReal.ofReal (((k:ℝ)-1)/m)
      d+d ≤ ((histogram m μ).conv (histogram m μ)) (Icc (a-i-k+1) (a-i)) ∧
      d ≤ ((histogram m μ).conv (histogram m ν)) (Icc (a-i-k+1) (a-i)) := by
    rcases hin with ⟨i0, ik⟩
    have hl : (0:ℝ) ≤ ((a-i-(k:ℤ)+1:ℤ):ℝ)+1 := by
      exact_mod_cast (show (0:ℤ) ≤ a-i-k+1+1 by omega)
    have hr : ((a-i:ℤ):ℝ)+1 ≤ 2*(m:ℝ) := by
      exact_mod_cast (show a-i+1 ≤ 2*(m:ℤ) by omega)
    have W := feasible_windows (m := (m:ℝ)) (by exact_mod_cast hm) h
      (a-i-k+1) (a-i) hl hr
    have E : ((a-i:ℤ):ℝ) - ((a-i-(k:ℤ)+1:ℤ):ℝ) = (k:ℝ)-1 := by push_cast; ring
    dsimp only at W
    rw [E] at W
    exact W
  dsimp only
  rw [paired m k hk, paired m k hk]
  constructor
  · apply second_box _ hk
    intro i hi
    rw [blur_point _ hk]
    exact mul_le_mul_left' (windows i hi).1 _
  · apply second_box _ hk
    intro i hi
    rw [blur_point _ hk]
    exact mul_le_mul_left' (windows i hi).2 _

#print axioms feasible_atoms
#print axioms boxRow_mass
#print axioms boxRow_bound
#print axioms boxRow_supported
#print axioms box_probability
#print axioms blur_point
#print axioms second_box
end ROCore.Quantization
