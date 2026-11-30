import ROCore.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
namespace Postage
open MeasureTheory Set Filter
open scoped ENNReal Interval

/-- The symmetric open-interval density, with the endpoint values set to zero. -/
def f (x : ℝ) : ℝ≥0∞ :=
  (Ioo (0:ℝ) 1).indicator
    (fun y => ENNReal.ofReal (Real.sqrt (2/Real.pi) * (Real.sqrt (min y (1-y)))⁻¹)) x

theorem profile_measurable : Measurable f := by
  unfold f
  apply Measurable.indicator _ measurableSet_Ioo
  fun_prop

theorem profile_reflect (x : ℝ) : f (1-x) = f x := by
  have he : 1-(1-x) = x := by ring
  by_cases h : x ∈ Ioo (0:ℝ) 1
  · have h' : 1-x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.2],by linarith [h.1]⟩
    simp [f,h,h',he,min_comm]
  · have h' : 1-x ∉ Ioo (0:ℝ) 1 := by
      intro h'; exact h ⟨by linarith [h'.2],by linarith [h'.1]⟩
    simp [f,h,h']

theorem profile_lower {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    ENNReal.ofReal (Real.sqrt (2/Real.pi) * (Real.sqrt x)⁻¹) ≤ f x := by
  rw [f,indicator_of_mem (show x ∈ Ioo (0:ℝ) 1 from ⟨hx,hx'⟩)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact inv_anti₀ (Real.sqrt_pos.mpr (lt_min hx (by linarith)))
    (Real.sqrt_le_sqrt (min_le_left _ _))

private def halfShape : ℝ → ℝ≥0∞ := (Ioc (0:ℝ) (1/2)).indicator
  (fun x => ENNReal.ofReal (Real.sqrt (2/Real.pi) * x^(-(1/2):ℝ)))

private theorem half_measurable : Measurable halfShape := by
  unfold halfShape
  apply Measurable.indicator _ measurableSet_Ioc
  fun_prop

private theorem half_apply {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    halfShape x = ENNReal.ofReal (Real.sqrt (2/Real.pi) * (Real.sqrt x)⁻¹) := by
  rw [halfShape,indicator_of_mem hx,Real.rpow_neg hx.1.le,← Real.sqrt_eq_rpow]

private theorem decomposition : ∀ᵐ x : ℝ, f x = halfShape x + halfShape (1-x) := by
  filter_upwards [(countable_singleton (1/2:ℝ)).ae_not_mem volume] with x hn
  have hhalf : x ≠ 1/2 := by simpa using hn
  by_cases h : x ∈ Ioo (0:ℝ) 1
  · rw [f,indicator_of_mem h]
    rcases lt_or_gt_of_ne hhalf with h₁ | h₁
    · have y : 1-x ∉ Ioc (0:ℝ) (1/2) := fun hy => by linarith [hy.2]
      rw [half_apply ⟨h.1,h₁.le⟩,show halfShape (1-x)=0 from indicator_of_not_mem y _,
        add_zero,min_eq_left (by linarith)]
    · have y : x ∉ Ioc (0:ℝ) (1/2) := fun hy => by linarith [hy.2]
      rw [show halfShape x=0 from indicator_of_not_mem y _,zero_add,
        half_apply ⟨by linarith [h.2],by linarith⟩,min_eq_right (by linarith)]
  · have h₁ : x ∉ Ioc (0:ℝ) (1/2) := fun hx => h ⟨hx.1,by linarith [hx.2]⟩
    have h₂ : 1-x ∉ Ioc (0:ℝ) (1/2) := fun hx => h ⟨by linarith [hx.2],by linarith [hx.1]⟩
    rw [show f x=0 from indicator_of_not_mem h _,
      show halfShape x=0 from indicator_of_not_mem h₁ _,
      show halfShape (1-x)=0 from indicator_of_not_mem h₂ _,add_zero]

private theorem half_integral :
    ∫⁻ x, halfShape x = ENNReal.ofReal (2/Real.sqrt Real.pi) := by
  let r : ℝ := -(1/2)
  have hr : -1 < r := by norm_num [r]
  have hi := (intervalIntegral.intervalIntegrable_rpow' hr (a:=0) (b:=1/2)).1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) (1/2))]
      (fun x : ℝ => Real.sqrt (2/Real.pi) * x^r) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hx.1.le _)
  rw [halfShape,lintegral_indicator measurableSet_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul (Real.sqrt (2/Real.pi))) hn]
  congr 1
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1/2 by norm_num),
    integral_rpow (Or.inl hr)]
  have he : r+1 = 1/2 := by norm_num [r]
  rw [he, Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0), sub_zero,← Real.sqrt_eq_rpow,
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),
    Real.sqrt_one]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

private theorem profile_integral : ∫⁻ x, f x = ENNReal.ofReal (4/Real.sqrt Real.pi) := by
  letI : (volume : Measure ℝ).IsNegInvariant := ⟨by
    simpa using Real.map_volume_mul_left (a := -1) (by norm_num)⟩
  rw [lintegral_congr_ae decomposition,lintegral_add_left half_measurable,
    lintegral_sub_left_eq_self halfShape 1,half_integral,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

def profileMass : ROCore.FM :=
  ⟨volume.withDensity f, ⟨by rw [withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,profile_integral]; exact ENNReal.ofReal_lt_top⟩⟩

theorem profile_supported : ROCore.Supported profileMass.toMeasure := by
  unfold ROCore.Supported
  change volume.withDensity f (Icc (0:ℝ) 1)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Icc.compl]
  rw [← lintegral_zero_fun (μ:=volume.restrict (Icc (0:ℝ) 1)ᶜ)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc.compl] with x hx
  have h : x ∉ Ioo (0:ℝ) 1 := fun h => hx ⟨h.1.le,h.2.le⟩
  simp [f,h]

theorem profile_mass : (profileMass.mass:ℝ) = 4/Real.sqrt Real.pi := by
  have h := FiniteMeasure.ennreal_mass (μ:=profileMass)
  change (profileMass.mass:ℝ≥0∞) = volume.withDensity f univ at h
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,profile_integral] at h
  simpa [ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 4/Real.sqrt Real.pi)] using congrArg ENNReal.toReal h

#print axioms profile_mass
end Postage
