import ROCore.StockPrice

noncomputable section
namespace ROCore.Deployment
open Filter
open scoped Topology

/-- The explicit old-width bill after paying the actual two rows, both
macro loss sets, endpoints, and the fixed unit charge. -/
def tolerancePrice (w v α c ε β ζ cost : ℝ) : ℝ :=
  (1+ε)*(α*c*cost+(w+v)*β) + (3*w+v)*(Real.sqrt (2*ζ)+Real.sqrt ζ)

theorem coarse_price_le {a b q N M z₁ z₂ : ℕ} {w v α c ε β ζ u t : ℝ}
    (hw : 0≤w) (hv : 0≤v) (he : 0≤ε) (hq : 0<q) (hN : 0<N+M)
    (ha : (a:ℝ) ≤ α*c*q*Real.sqrt (N+M:ℕ)*u + β*q*Real.sqrt (N+M:ℕ))
    (hb : (b:ℝ) ≤ α*c*q*Real.sqrt (N+M:ℕ)*t + β*q*Real.sqrt (N+M:ℕ))
    (hz : (max z₁ z₂:ℕ) ≤ ζ*(N+M:ℕ))
    (hbound : ((3*M+2:ℕ):ℝ)/(N+M:ℕ) ≤ ζ)
    (hunit : 1/Real.sqrt (N+M:ℕ) ≤ Real.sqrt ζ) :
    coarsePrice w v ε a b q N M z₁ z₂ ≤ tolerancePrice w v α c ε β ζ (w*u+v*t) := by
  let S : ℝ := (N+M:ℕ)
  have hS : 0<S := by dsimp only [S]; exact_mod_cast hN
  have hroot : 0 < Real.sqrt S := Real.sqrt_pos.2 hS
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have bound := (div_le_iff₀ hS).mp hbound
  have hζ : 0 ≤ ζ := le_trans (by positivity) hbound
  have sq : ((max z₁ z₂ + 3*M+2:ℕ):ℝ) ≤ 2*ζ*S := by
    have add : ((max z₁ z₂ + 3*M+2:ℕ):ℝ) = ((max z₁ z₂:ℕ):ℝ)+((3*M+2:ℕ):ℝ) := by
      rw [add_assoc]
      push_cast
      ring
    rw [add]
    change ((max z₁ z₂:ℕ):ℝ) ≤ ζ*S at hz
    linarith
  have lim := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_mul (by positivity)] at lim
  have cost_rows : ((w*(1+ε)*a + v*(1+ε)*b)/q)/Real.sqrt S ≤
      (1+ε)*(α*c*(w*u+v*t)+(w+v)*β) := by
    apply (div_le_iff₀ hroot).mpr
    apply (div_le_iff₀ hq').mpr
    change (a:ℝ) ≤ α*c*q*Real.sqrt S*u + β*q*Real.sqrt S at ha
    change (b:ℝ) ≤ α*c*q*Real.sqrt S*t + β*q*Real.sqrt S at hb
    have l := mul_le_mul_of_nonneg_left ha (mul_nonneg hw (by linarith : 0≤1+ε))
    have r := mul_le_mul_of_nonneg_left hb (mul_nonneg hv (by linarith : 0≤1+ε))
    nlinarith only [l,r]
  have cost_bad : (Real.sqrt (max z₁ z₂+3*M+2:ℕ)+1)/Real.sqrt S ≤ Real.sqrt (2*ζ)+Real.sqrt ζ := by
    rw [add_div]
    exact add_le_add ((div_le_iff₀ hroot).mpr lim) hunit
  unfold coarsePrice tolerancePrice
  rw [add_div,mul_div_assoc]
  exact add_le_add cost_rows (mul_le_mul_of_nonneg_left cost_bad (by positivity))

/-- One common positive tolerance suffices. In the construction take α and
c equal to 1+η, and take ε, β and ζ equal to η. -/
theorem choose_tolerance (w v cost δ : ℝ) (hδ : 0<δ) :
    ∃ η : ℝ, 0<η ∧ η<1 ∧
      tolerancePrice w v (1+η) (1+η) η η η cost ≤ cost+δ := by
  let F := fun η : ℝ => tolerancePrice w v (1+η) (1+η) η η η cost
  have hF : Continuous F := by unfold F tolerancePrice; fun_prop
  have bound : ∀ᶠ η in 𝓝 (0:ℝ), F η < cost+δ :=
    hF.continuousAt.tendsto.eventually_lt_const (by simpa [F,tolerancePrice] using hδ)
  obtain ⟨r,hr,small⟩ := Metric.eventually_nhds_iff.mp bound
  let η := min (r/2) (1/2 : ℝ)
  have hp : 0<η := lt_min (by linarith) (by norm_num)
  have low : η<r := (min_le_left ..).trans_lt (by linarith)
  exact ⟨η,hp,(min_le_right ..).trans_lt (by norm_num),
    (small (by simpa [Real.dist_eq,abs_of_pos hp] using low)).le⟩

#print axioms coarse_price_le
#print axioms choose_tolerance
end ROCore.Deployment
