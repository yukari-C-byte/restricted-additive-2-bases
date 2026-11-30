import ROCore.Continuous

/-! A sliding integer window captures a real convolution interval, with a
loss of only one cell due to the carry between the two rounded coordinates. -/
noncomputable section
namespace ROCore.Quantization
open MeasureTheory Set
open scoped ENNReal

def bin (m x : ℝ) : ℤ := ⌊m*x⌋
def histogram (m : ℝ) (μ : FM) : Measure ℤ := μ.toMeasure.map (bin m)

theorem measurable_bin (m : ℝ) : Measurable (bin m) := by
  have hf : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable fun z => by
    simpa only [Int.preimage_floor_singleton] using measurableSet_Ico
  exact hf.comp (measurable_const.mul measurable_id)

theorem window_capture {m : ℝ} (hm : 0 < m) (μ ν : FM) (A B : ℤ) :
    (μ.toMeasure.conv ν.toMeasure) (Ico (((A:ℝ)+1)/m) (((B:ℝ)+1)/m)) ≤
      ((histogram m μ).conv (histogram m ν)) (Icc A B) := by
  let hquant := measurable_bin m
  simp only [histogram, Measure.conv, Measure.map_prod_map _ _ hquant hquant,
    Measure.map_map measurable_add (hquant.prodMap hquant),
    Measure.map_apply measurable_add measurableSet_Ico,
    Measure.map_apply (measurable_add.comp (hquant.prodMap hquant)) measurableSet_Icc]
  apply measure_mono
  rintro ⟨x, y⟩ h
  change ((A:ℝ)+1)/m ≤ x+y ∧ x+y < ((B:ℝ)+1)/m at h
  change A ≤ ⌊m*x⌋ + ⌊m*y⌋ ∧ ⌊m*x⌋ + ⌊m*y⌋ ≤ B
  have hlo : A+1 ≤ ⌊m*x+m*y⌋ := Int.le_floor.mpr (by
    push_cast
    linarith only [(div_le_iff₀ hm).1 h.1])
  have hhi : ⌊m*x+m*y⌋ ≤ B := Int.floor_le_iff.mpr (by
    linarith only [(lt_div_iff₀ hm).1 h.2])
  exact ⟨by have := Int.le_floor_add_floor (m*x) (m*y); omega,
    (Int.le_floor_add _ _).trans hhi⟩

private theorem lambda_window {m : ℝ} (hm : 0 < m) {A B : ℤ}
    (hA : 0 ≤ (A:ℝ)+1) (hB : (B:ℝ)+1 ≤ 2*m) :
    Lambda (Ico (((A:ℝ)+1)/m) (((B:ℝ)+1)/m)) = ENNReal.ofReal (((B:ℝ)-A)/m) := by
  have sub : Ico (((A:ℝ)+1)/m) (((B:ℝ)+1)/m) ⊆ Icc (0:ℝ) 2 :=
    fun x hx => ⟨(div_nonneg hA hm.le).trans hx.1,
      hx.2.le.trans ((div_le_iff₀ hm).2 hB)⟩
  rw [Lambda, Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr sub, Real.volume_Ico]
  congr 1
  ring

/-- Both original layers give integer window bounds, for general feasible
rows, including atomic rows. The width B-A is the price of losing one cell. -/
theorem feasible_windows {m : ℝ} (hm : 0 < m) {μ ν : FM} (h : Feasible μ ν) (A B : ℤ)
    (hA : 0 ≤ (A:ℝ)+1) (hB : (B:ℝ)+1 ≤ 2*m) :
    let d := ENNReal.ofReal (((B:ℝ)-A)/m)
    d+d ≤ ((histogram m μ).conv (histogram m μ)) (Icc A B) ∧
    d ≤ ((histogram m μ).conv (histogram m ν)) (Icc A B) := by
  let I := Ico (((A:ℝ)+1)/m) (((B:ℝ)+1)/m)
  have hs := (h.2.2.1 I).trans (window_capture hm μ μ A B)
  have ht := (h.2.2.2 I).trans (window_capture hm μ ν A B)
  dsimp only [I] at hs ht
  rw [Measure.add_apply, lambda_window hm hA hB] at hs
  rw [lambda_window hm hA hB] at ht
  exact ⟨hs, ht⟩

#print axioms window_capture
#print axioms feasible_windows
end ROCore.Quantization
