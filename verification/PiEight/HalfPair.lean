import ROCore.Continuous

noncomputable section
namespace Postage
open MeasureTheory Set
open scoped NNReal ENNReal

def middle (μ : ROCore.FM) : ROCore.FM := (1/2 : ℝ≥0) • μ

theorem half_feasible {μ : ROCore.FM} (hs : ROCore.Supported μ.toMeasure)
    (h : ROCore.Lambda + ROCore.Lambda ≤ μ.toMeasure.conv μ.toMeasure) :
    ROCore.Feasible μ (middle μ) := by
  have double : (middle μ).toMeasure + (middle μ).toMeasure = μ.toMeasure := by
    rw [middle,FiniteMeasure.toMeasure_smul,← add_smul,show (1/2+1/2:ℝ≥0)=1 by ext; norm_num,one_smul]
  refine ⟨hs,?_,h,?_⟩
  · unfold ROCore.Supported at *
    rw [middle,FiniteMeasure.toMeasure_smul,Measure.smul_apply,hs,smul_zero]
  · have h' : ROCore.Lambda + ROCore.Lambda ≤ μ.toMeasure.conv (middle μ).toMeasure + μ.toMeasure.conv (middle μ).toMeasure := by
      rwa [← Measure.conv_add,double]
    intro S
    apply (ENNReal.mul_le_mul_left (a := 2) (by norm_num) (by norm_num)).mp
    simpa only [two_mul,Measure.add_apply] using h' S

theorem middle_mass (μ : ROCore.FM) : ((middle μ).mass:ℝ) = (μ.mass:ℝ)/2 := by
  change ((middle μ) univ:ℝ) = (μ univ:ℝ)/2
  rw [middle,FiniteMeasure.smul_apply,smul_eq_mul]
  push_cast
  ring

#print axioms half_feasible
#print axioms middle_mass
end Postage
