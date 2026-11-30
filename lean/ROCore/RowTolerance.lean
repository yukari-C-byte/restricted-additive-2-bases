import ROCore.RecoveryTolerance

noncomputable section
namespace ROCore.Deployment
open Filter
open scoped Topology

/-- One tolerance makes both physical row estimates valid on the same seed. -/
theorem row_tolerance (u t δ : ℝ) (hδ : 0<δ) :
    ∃ η : ℝ, 0<η ∧
      tolerancePrice 1 0 (1+η) (1+η) η η η u ≤ u+δ ∧
      tolerancePrice 0 1 (1+η) (1+η) η η η t ≤ t+δ := by
  let F := fun η : ℝ => tolerancePrice 1 0 (1+η) (1+η) η η η u
  let G := fun η : ℝ => tolerancePrice 0 1 (1+η) (1+η) η η η t
  have hcF : Continuous F := by unfold F tolerancePrice; fun_prop
  have hcG : Continuous G := by unfold G tolerancePrice; fun_prop
  have boundF : ∀ᶠ η in 𝓝 (0:ℝ), F η < u+δ :=
    hcF.continuousAt.tendsto.eventually_lt_const (by simpa [F,tolerancePrice] using hδ)
  have boundG : ∀ᶠ η in 𝓝 (0:ℝ), G η < t+δ :=
    hcG.continuousAt.tendsto.eventually_lt_const (by simpa [G,tolerancePrice] using hδ)
  obtain ⟨r,hr,small⟩ := Metric.eventually_nhds_iff.mp (boundF.and boundG)
  have near : dist (r/2) 0 < r := by rw [Real.dist_eq, sub_zero,abs_of_pos (by positivity)]; linarith
  exact ⟨r/2,by positivity,(small near).1.le,(small near).2.le⟩

#print axioms row_tolerance
end ROCore.Deployment
