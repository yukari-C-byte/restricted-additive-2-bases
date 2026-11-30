import ROCore.Continuous
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.LIntegral

noncomputable section
namespace Postage
open MeasureTheory Set
open scoped ENNReal

def convolutionDensity (f g : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ := ∫⁻ x, f x * g (s-x)

private theorem measurable_convolutionDensity {f g : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) : Measurable (convolutionDensity f g) := by
  exact (show Measurable (fun p : ℝ×ℝ => f p.2 * g (p.1-p.2)) from by fun_prop).lintegral_prod_right

/-- The Lebesgue density of the pushforward of the product by addition. -/
theorem withDensity_conv {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure (volume.withDensity g)] :
    (volume.withDensity f).conv (volume.withDensity g) = volume.withDensity (convolutionDensity f g) := by
  apply Measure.ext_of_lintegral
  intro φ hφ
  rw [Measure.lintegral_conv hφ, lintegral_withDensity_eq_lintegral_mul volume
    (measurable_convolutionDensity hf hg) hφ]
  have hinner (x : ℝ) : ∫⁻ y, φ (x+y) ∂volume.withDensity g =
      ∫⁻ s, g (s-x)*φ s := by
    rw [lintegral_withDensity_eq_lintegral_mul volume hg (show Measurable (fun y : ℝ => φ (x+y)) by fun_prop)]
    have ht := lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) (fun s => g (s-x)*φ s) x
    simpa [Pi.mul_apply] using ht
  simp_rw [hinner]
  rw [lintegral_withDensity_eq_lintegral_mul _ hf (show Measurable
    (fun x : ℝ => ∫⁻ s, g (s-x)*φ s) from
    (show Measurable (fun p : ℝ×ℝ => g (p.2-p.1)*φ p.2) from by fun_prop).lintegral_prod_right)]
  simp only [Pi.mul_apply,convolutionDensity]
  calc
    ∫⁻ x : ℝ, f x * ∫⁻ s, g (s-x)*φ s = ∫⁻ x : ℝ, ∫⁻ s, f x * (g (s-x)*φ s) := by
      congr 1; ext x; exact (lintegral_const_mul _ (by fun_prop)).symm
    _ = ∫⁻ s : ℝ, ∫⁻ x, f x * (g (s-x)*φ s) := lintegral_lintegral_swap (by fun_prop)
    _ = _ := by
      congr 1; ext s; simp only [← mul_assoc]; exact lintegral_mul_const _ (by fun_prop)

#print axioms withDensity_conv
end Postage
