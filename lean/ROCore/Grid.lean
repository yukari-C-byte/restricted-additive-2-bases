import ROCore.Continuous

noncomputable section
namespace ROCore.Grid

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

def segment (a b : ℝ) : Measure ℝ := volume.restrict (Icc a b)

instance (a b : ℝ) : IsFiniteMeasure (segment a b) :=
  isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top

/-- Counting measure on all N+1 grid points, including both endpoints. -/
def grid (h : ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => grid h n + Measure.dirac ((n+1 : ℕ)*h)

instance grid_finite (h : ℝ) (N : ℕ) : IsFiniteMeasure (grid h N) := by
  induction N with
  | zero => dsimp [grid]; infer_instance
  | succ n ih => dsimp only [grid]; infer_instance

theorem grid_sum (h : ℝ) (N : ℕ) :
    grid h N = ∑ i ∈ Finset.range (N+1), Measure.dirac ((i:ℝ)*h) := by
  induction N with
  | zero => simp [grid]
  | succ n ih => rw [Finset.sum_range_succ, grid, ih]

theorem translate_segment (x a b : ℝ) :
    Measure.map (fun y : ℝ => x+y) (segment a b) = segment (x+a) (x+b) := by
  have hp : (fun y : ℝ => x+y) ⁻¹' Icc (x+a) (x+b) = Icc a b := by
    ext y
    change (x+a ≤ x+y ∧ x+y ≤ x+b) ↔ a ≤ y ∧ y ≤ b
    simp
  have ht := Measure.restrict_map (μ := (volume : Measure ℝ))
    (measurable_const.add measurable_id : Measurable (fun y : ℝ => x+y))
    (measurableSet_Icc : MeasurableSet (Icc (x+a) (x+b)))
  rw [map_add_left_eq_self, hp] at ht
  exact ht.symm

private theorem slide (x h : ℝ) :
    (Measure.dirac x).conv (segment 0 h) = segment x (x+h) := by
  rw [Measure.conv, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [add_zero] using translate_segment x 0 h

private theorem split_at (a b c : ℝ) :
    segment a c ≤ segment a b + segment b c :=
  (Measure.restrict_mono_set volume Icc_subset_Icc_union_Icc).trans (Measure.restrict_union_le _ _)

theorem cells_cover (N : ℕ) (h : ℝ) :
    segment 0 (((N:ℝ)+1)*h) ≤ (grid h N).conv (segment 0 h) := by
  induction N with
  | zero => simp [grid]
  | succ n ih =>
    rw [grid, Measure.add_conv, slide]
    push_cast
    convert (split_at 0 (((n:ℝ)+1)*h) ((((n:ℝ)+1)*h)+h)).trans
      (add_le_add ih le_rfl) using 2 <;> ring

/-- Any probability jitter supported on [0,h] preserves the interior lower bound. -/
theorem interior {h L : ℝ} (μ σ : Measure ℝ) [SFinite μ] [IsProbabilityMeasure σ]
    (cover : segment 0 L ≤ μ) (hs : ∀ᵐ x ∂σ, x ∈ Icc 0 h) :
    segment h L ≤ σ.conv μ := by
  apply Measure.le_iff.mpr
  intro s hmeas
  rw [Measure.conv, Measure.map_apply (by fun_prop) hmeas, Measure.prod_apply (hmeas.preimage (by fun_prop))]
  calc
    _ = ∫⁻ _ : ℝ, segment h L s ∂σ := by simp
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hs] with x hx
      change segment h L s ≤ μ ((fun y : ℝ => x+y) ⁻¹' s)
      have hset : Icc h L ⊆ Icc (x+0) (x+L) :=
        Icc_subset_Icc (by simpa using hx.2) (by linarith [hx.1])
      calc
        _ ≤ segment (x+0) (x+L) s := Measure.restrict_mono_set volume hset s
        _ = segment 0 L ((fun y : ℝ => x+y) ⁻¹' s) := by
          rw [← translate_segment, Measure.map_apply (by fun_prop) hmeas]
        _ ≤ _ := cover _

def uniformCell (h : ℝ) : Measure ℝ := (ENNReal.ofReal h)⁻¹ • segment 0 h

theorem uniform_probability {h : ℝ} (hh : 0 < h) : IsProbabilityMeasure (uniformCell h) := by
  constructor
  simp [uniformCell, segment, Measure.smul_apply, Real.volume_Icc, hh,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top]

theorem uniform_supported (h : ℝ) : ∀ᵐ x ∂uniformCell h, x ∈ Icc 0 h := by
  rw [ae_iff]
  change uniformCell h (Icc 0 h)ᶜ = 0
  simp [uniformCell, Measure.smul_apply, segment, Measure.restrict_apply, measurableSet_Icc]

theorem smeared_grid (N : ℕ) {h : ℝ} (hh : 0 < h) :
    segment h (((N:ℝ)+1)*h) ≤ (uniformCell h).conv ((grid h N).conv (segment 0 h)) := by
  letI := uniform_probability hh
  exact interior _ _ (cells_cover N h) (uniform_supported h)

theorem edge_deficit {h : ℝ} :
    Lambda ≤ segment h (2-h) + (segment 0 h + segment (2-h) 2) ∧
    (segment 0 h + segment (2-h) 2) univ = ENNReal.ofReal h + ENNReal.ofReal h := by
  constructor
  · calc
      Lambda ≤ segment 0 h + segment h 2 := split_at 0 h 2
      _ ≤ _ := by
        simpa only [add_left_comm, add_assoc, add_comm] using
          add_le_add_left (split_at h (2-h) 2) (segment 0 h)
  · simp [segment, Real.volume_Icc]

/-- h = 1/(n+1) puts the physical row, including its jitter, inside [0,1]. -/
theorem normalized_grid (n : ℕ) :
    let h := ((n:ℝ)+1)⁻¹
    let recovered := (uniformCell h).conv ((grid h (2*n)).conv (segment 0 h))
    let loss := segment 0 h + segment (2-h) 2
    Lambda ≤ recovered + loss ∧ loss univ = ENNReal.ofReal h + ENNReal.ofReal h := by
  let h := ((n:ℝ)+1)⁻¹
  have hpos : 0 < h := by dsimp [h]; positivity
  have eq : (((2*n : ℕ) : ℝ)+1)*h = 2-h := by
    dsimp [h]
    push_cast
    field_simp
    ring
  have lower := smeared_grid (2*n) hpos
  rw [eq] at lower
  exact ⟨edge_deficit.1.trans (add_le_add_right lower _),edge_deficit.2⟩

#print axioms cells_cover
#print axioms interior
#print axioms normalized_grid
end ROCore.Grid
