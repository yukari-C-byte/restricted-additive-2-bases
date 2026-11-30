import RangeMeaning
import RangeLimit
import BetaKernel
import EndpointProfile
import ProfileBridge
import HalfPair

noncomputable section
namespace Postage
open MeasureTheory Set Filter

theorem endpoint_feasible : ROCore.Feasible profileMass (middle profileMass) := by
  letI : IsFiniteMeasure (volume.withDensity f) := profileMass.property
  apply half_feasible profile_supported
  apply conv_dominates profile_measurable profile_reflect
  · exact fun _ hx hy => profile_lower hx hy
  · intro s hs
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.le]
    exact scaled_kernel hs

theorem endpoint_middle_mass : ((middle profileMass).mass:ℝ) = 2 / Real.sqrt Real.pi := by
  rw [middle_mass, profile_mass]; ring

/-- For ordinary two-bases of exactly k nonnegative integers including zero, the maximal
inclusive range has lower asymptotic coefficient at least π/8. -/
theorem pi_eight : Real.pi / 8 ≤ liminf coefficient atTop :=
  pi_eight_of_profile endpoint_feasible profile_mass

#print axioms endpoint_feasible
#print axioms endpoint_middle_mass
#print axioms pi_eight
end Postage
