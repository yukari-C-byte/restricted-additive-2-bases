import DensityConvolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace Postage
open MeasureTheory Set Filter
open scoped ENNReal

private theorem good_low {p : ℝ → ℝ≥0∞} {s : ℝ} (hs1 : s < 1)
    (profile : ∀ x, 0 < x → x < 1 → ENNReal.ofReal (Real.sqrt (2/Real.pi) * (Real.sqrt x)⁻¹) ≤ p x)
    (beta : ∫ x in Ioo 0 s, (Real.sqrt x)⁻¹ * (Real.sqrt (s-x))⁻¹ = Real.pi) :
    2 ≤ convolutionDensity p p s := by
  let c := Real.sqrt (2/Real.pi)
  let u := fun x : ℝ => (Real.sqrt x)⁻¹ * (Real.sqrt (s-x))⁻¹
  have hcu : c*c = 2/Real.pi := Real.mul_self_sqrt (by positivity)
  have hi : IntegrableOn u (Ioo 0 s) := by
    by_contra h
    have h0 := integral_undef h
    change ∫ x in Ioo 0 s, (Real.sqrt x)⁻¹ * (Real.sqrt (s-x))⁻¹ = 0 at h0
    linarith [Real.pi_pos]
  have ht : ∫ x in Ioo 0 s, c*c*u x = 2 := by
    rw [integral_const_mul,hcu,show ∫ x in Ioo 0 s, u x = Real.pi from beta]
    field_simp
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 s)] fun x => c*c*u x :=
    Eventually.of_forall fun x => by dsimp [c,u]; positivity
  have hE := ofReal_integral_eq_lintegral_ofReal (hi.const_mul (c*c)) hnn
  rw [ht] at hE
  calc
    2 = ∫⁻ x in Ioo 0 s, ENNReal.ofReal (c*c*u x) := by simpa using hE
    _ ≤ ∫⁻ x in Ioo 0 s, p x * p (s-x) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioo] with x hx
      have hx' := profile x hx.1 (hx.2.trans hs1)
      have hy' := profile (s-x) (by linarith [hx.2]) (by linarith [hx.1])
      rw [show c*c*u x = (c*(Real.sqrt x)⁻¹)*(c*(Real.sqrt (s-x))⁻¹) by dsimp [u];ring,
        ENNReal.ofReal_mul (by dsimp [c];positivity)]
      exact mul_le_mul' hx' hy'
    _ ≤ convolutionDensity p p s := setLIntegral_le_lintegral _ _

/-- Reflecting both summands transports the lower bound to the high half. -/
theorem conv_dominates {p : ℝ → ℝ≥0∞} (hp : Measurable p) [IsFiniteMeasure (volume.withDensity p)]
    (sym : ∀ x, p (1-x) = p x)
    (profile : ∀ x, 0 < x → x < 1 → ENNReal.ofReal (Real.sqrt (2/Real.pi) * (Real.sqrt x)⁻¹) ≤ p x)
    (beta : ∀ s : ℝ, 0 < s → ∫ x in Ioo 0 s, (Real.sqrt x)⁻¹ * (Real.sqrt (s-x))⁻¹ = Real.pi) :
    ROCore.Lambda + ROCore.Lambda ≤ (volume.withDensity p).conv (volume.withDensity p) := by
  letI : (volume : Measure ℝ).IsNegInvariant := ⟨by
    simpa using Real.map_volume_mul_left (a := -1) (by norm_num)⟩
  have href (s : ℝ) : convolutionDensity p p (2-s) = convolutionDensity p p s := by
    unfold convolutionDensity
    rw [← lintegral_sub_left_eq_self (μ := (volume:Measure ℝ)) (fun x => p x * p ((2-s)-x)) 1]
    congr 1; ext x; rw [sym,show 2-s-(1-x)=1-(s-x) by ring,sym]
  have hlow (s : ℝ) (h1 : 0 < s) (h2 : s < 1) := good_low h2 profile (beta s h1)
  have hne (x : ℝ) : ∀ᵐ s ∂(volume:Measure ℝ), s ≠ x := (countable_singleton x).ae_not_mem _
  have hfull : ∀ᵐ s ∂(volume:Measure ℝ), s ∈ Icc (0:ℝ) 2 → 2 ≤ convolutionDensity p p s := by
    filter_upwards [hne 0,hne 1,hne 2] with s h0 h1 h2
    intro hs
    rcases lt_or_gt_of_ne h1 with h | h
    · exact hlow s (lt_of_le_of_ne hs.1 (Ne.symm h0)) h
    · rw [← href]; exact hlow _ (by linarith [lt_of_le_of_ne hs.2 h2]) (by linarith)
  rw [withDensity_conv hp hp,ROCore.Lambda,← withDensity_indicator_one measurableSet_Icc,
    ← withDensity_add_left]
  apply withDensity_mono
  filter_upwards [hfull] with s hs
  by_cases ht : s ∈ Icc (0:ℝ) 2
  · simpa [ht,one_add_one_eq_two] using hs ht
  · simp [ht]
  all_goals exact measurable_const.indicator measurableSet_Icc

#print axioms conv_dominates
end Postage
