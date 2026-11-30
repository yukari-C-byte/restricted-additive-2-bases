import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals

noncomputable section
namespace Postage
open MeasureTheory Set
open scoped Interval ENNReal

def kernel (s x : ℝ) := (Real.sqrt x)⁻¹ * (Real.sqrt (s-x))⁻¹

/-- The beta integral B(1/2,1/2) in the real normalization used in the profile. -/
theorem beta_kernel : ∫ x in (0:ℝ)..1, kernel 1 x = Real.pi := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  calc
    _ = Complex.betaIntegral (1/2) (1/2) := by
      unfold Complex.betaIntegral
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have h (y : ℝ) (hy : 0 ≤ y) : ((Real.sqrt y)⁻¹ : ℝ) = y ^ (-(1/2):ℝ) := by
        rw [Real.rpow_neg hy, Real.sqrt_eq_rpow]
      dsimp only [kernel]
      rw [Complex.ofReal_mul,h x hx.1,h (1-x) (sub_nonneg.mpr hx.2),
        Complex.ofReal_cpow hx.1,Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
      push_cast
      norm_num
    _ = _ := by
      have hb := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 1/2) (t := 1/2) (by norm_num) (by norm_num)
      norm_num [Complex.Gamma_one, Complex.Gamma_one_half_eq] at hb
      rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_one, ← Complex.ofReal_div] at hb
      rw [← Complex.ofReal_cpow Real.pi_pos.le] at hb
      rw [← Complex.ofReal_mul, ← Real.sqrt_eq_rpow, Real.mul_self_sqrt Real.pi_pos.le] at hb
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hb.symm

theorem scaled_kernel {s : ℝ} (hs : 0 < s) : ∫ x in (0:ℝ)..s, kernel s x = Real.pi := by
  have h := intervalIntegral.smul_integral_comp_mul_left (kernel s) (a := 0) (b := 1) s
  simp only [mul_zero,mul_one,smul_eq_mul] at h
  rw [← h, ← intervalIntegral.integral_const_mul, ← beta_kernel]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  dsimp only [kernel]
  rw [show s - s*x = s*(1-x) by ring, Real.sqrt_mul hs.le,Real.sqrt_mul hs.le]
  rw [mul_inv_rev,mul_inv_rev]
  have hsq := Real.sq_sqrt hs.le
  have hz := (Real.sqrt_pos.2 hs).ne'
  calc
    _ = ((s * (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹)) * ((Real.sqrt x)⁻¹ * (Real.sqrt (1-x))⁻¹) := by ring
    _ = _ := by rw [show s * (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ = 1 by field_simp]
                simp

#print axioms beta_kernel
#print axioms scaled_kernel
end Postage
