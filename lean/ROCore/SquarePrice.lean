import ROCore.RecoveryTolerance
import ROCore.SamplingPlan

noncomputable section
namespace ROCore.Deployment
open Sampled
open scoped NNReal

private theorem square_bounds {h n N M : ℕ} (hM : 0<M)
    (hN : N+1=(h*n^2+n^2)*M) :
    (h*M)*n^2 ≤ N+M ∧ n^2 ≤ N+M := by
  have expand : (h*n^2+n^2)*M=(h*M)*n^2+n^2*M := by ring
  have ne := Nat.mul_le_mul_left (n^2) hM
  rw [expand] at hN
  simp only [Nat.mul_one] at ne
  omega

theorem square_row_bound {h n N M q a : ℕ} (hM : 0<M) (hq : 0<q)
    (hN : N+1=(h*n^2+n^2)*M) (α c : ℝ≥0) {u β : ℝ} (hu : 0≤u) (hβ : 0≤β)
    (bound : (a:ℝ) ≤ (amplitude α q h M : ℝ)*n*c*u + β*n) :
    (a:ℝ) ≤ (α:ℝ)*c*q*Real.sqrt (N+M:ℕ)*u + β*q*Real.sqrt (N+M:ℕ) := by
  obtain ⟨h₁,h₂⟩ := square_bounds hM hN
  have rad : Real.sqrt ((h:ℝ)*M)*(n:ℝ) ≤ Real.sqrt (N+M:ℕ) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact_mod_cast h₁
  have nr : (n:ℝ) ≤ q*Real.sqrt (N+M:ℕ) := by
    have r : (n:ℝ) ≤ Real.sqrt (N+M:ℕ) := Real.le_sqrt_of_sq_le (by exact_mod_cast h₂)
    exact r.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by exact_mod_cast hq))
  have first := mul_le_mul_of_nonneg_left rad (by positivity : 0 ≤ (α:ℝ)*c*q*u)
  have second := mul_le_mul_of_nonneg_left nr hβ
  simp only [amplitude,NNReal.coe_mul,NNReal.coe_natCast,Real.coe_sqrt] at bound
  nlinarith only [first,second,bound]

/-- After M and the tolerances are fixed, a single lower threshold on the
old square scale controls both finite-width price terms. -/
theorem square_boundary (M : ℕ) (hM : 0<M) {ζ : ℝ} (hζ : 0<ζ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h N : ℕ, N+1=(h*n^2+n^2)*M →
      ((3*M+2:ℕ):ℝ)/(N+M:ℕ) ≤ ζ ∧ 1/Real.sqrt (N+M:ℕ) ≤ Real.sqrt ζ := by
  obtain ⟨a,ha⟩ := exists_nat_gt (((3*M+2:ℕ):ℝ)/ζ)
  refine ⟨a+1,fun n hn h N hN => ?_⟩
  have npos : 0<n := by omega
  have nN : n ≤ N+M :=
    (show n ≤ n^2 by nlinarith only [npos, Nat.one_le_pow 2 n npos]).trans (square_bounds hM hN).2
  have rt : 0 < ((N+M:ℕ):ℝ) := by exact_mod_cast (show 0<N+M by omega)
  have up : (((3*M+2:ℕ):ℝ)/ζ) ≤ (N+M:ℕ) :=
    ha.le.trans (by exact_mod_cast (show a ≤ N+M by omega))
  have price : ((3*M+2:ℕ):ℝ)/(N+M:ℕ) ≤ ζ := by
    rw [div_le_iff₀ rt]
    simpa [mul_comm] using (div_le_iff₀ hζ).mp up
  have one : (1:ℝ)/(N+M:ℕ) ≤ ζ := (div_le_div_of_nonneg_right
    (by exact_mod_cast (show 1≤3*M+2 by omega)) rt.le).trans price
  refine ⟨price,?_⟩
  simpa only [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one] using Real.sqrt_le_sqrt one

#print axioms square_row_bound
#print axioms square_boundary
end ROCore.Deployment
