import ROCore.Empirical
import ROCore.Targets

noncomputable section
namespace ROCore
open RO MeasureTheory Filter Topology
open scoped NNReal ENNReal

/-- Finite-width, unconditional conversion of a complete integer pair to a
bound on the infimum over genuinely feasible Borel measures. -/
theorem finite_lower {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v)
    {n : ℕ} {b c : Finset ℤ} (hp : PairOK n b c) :
    T w v ≤ (w*b.card + v*c.card) / Real.sqrt ((n:ℝ)+1) +
      4*(w+v)*Real.sqrt (((b.card:ℝ)+4)/((n:ℝ)+1)) := by
  let σ : FM := ⟨Empirical.defect n b, inferInstance⟩
  have hm : σ.mass = Empirical.step n * (b.card + 4) := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass]
    exact (Empirical.defect_mass n b).trans (by simp)
  let a := NNReal.sqrt σ.mass
  have hpos : 0 < Empirical.step n := by exact_mod_cast Empirical.step_pos n
  have ha : a ≠ 0 := by
    change NNReal.sqrt σ.mass ≠ 0
    rw [hm]
    positivity
  obtain ⟨u,v',hu,hb,hc⟩ := repair_layers (Empirical.row n b) (Empirical.row n c) σ
    (Empirical.row_supported hp.1) (Empirical.row_supported hp.2.1)
    (Empirical.self_defect hp) (Empirical.mixed_defect hp) a ha (by rw [NNReal.mul_self_sqrt])
  have hcost := T_le_cost hw hv hu
  have hb' : (u.mass : ℝ) ≤ (NNReal.sqrt (Empirical.step n):ℝ)*b.card + 4*(a:ℝ) := by
    rw [Empirical.row_mass] at hb
    exact_mod_cast hb
  have hc' : (v'.mass : ℝ) ≤ (NNReal.sqrt (Empirical.step n):ℝ)*c.card + 4*(a:ℝ) := by
    rw [Empirical.row_mass] at hc
    exact_mod_cast hc
  have h := hcost.trans (add_le_add (mul_le_mul_of_nonneg_left hb' hw)
    (mul_le_mul_of_nonneg_left hc' hv))
  have eq : (a : ℝ) = Real.sqrt (((b.card:ℝ)+4)/((n:ℝ)+1)) := by
    simp only [a, Real.coe_sqrt, hm, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
      Empirical.coe_step, NNReal.coe_ofNat, div_eq_inv_mul]
  rw [eq,Real.coe_sqrt,Empirical.coe_step,Real.sqrt_inv] at h
  convert h using 1 <;> ring

/-- Lower side of M16-08, with the required all-natural-width quantifier. -/
theorem eventually_lower {w v : ℝ} (hw : 0 < w) (hv : 0 < v) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, T w v - ε ≤ F w v n / Real.sqrt n := by
  let C := T w v / w
  have hC : 0 ≤ C := div_nonneg (T_nonneg hw.le hv.le) hw.le
  have hcst : C*w = T w v := div_mul_cancel₀ _ hw.ne'
  have lim : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    have H : ∀ᶠ n : ℕ in atTop, x^2 ≤ (n:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [H] with n hn
    exact (le_abs_self x).trans ((Real.sqrt_sq_eq_abs x) ▸ Real.sqrt_le_sqrt hn)
  have l0 : Tendsto (fun n : ℕ => (C+4) / Real.sqrt n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C+4)).mul lim.inv_tendsto_atTop
  have err : Tendsto (fun n : ℕ => 4*(w+v)*Real.sqrt ((C+4) / Real.sqrt n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 4*(w+v))).mul l0.sqrt
  filter_upwards [err.eventually_lt_const he, eventually_ge_atTop 1] with n hn hn1
  by_cases enough : T w v ≤ F w v n / Real.sqrt n
  · linarith
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hs1 : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt h1
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  obtain ⟨b,c,hp,hval⟩ := F_attained w v n
  have hcheap := (lt_of_not_ge enough)
  have hcost := (div_lt_iff₀ hs).mp hcheap
  have hb : (b.card:ℝ) ≤ C * Real.sqrt n := by
    apply (le_of_mul_le_mul_left (a := w) _ hw)
    rw [← hval, ← hcst] at hcost
    nlinarith [mul_nonneg hv.le (show (0:ℝ) ≤ c.card by positivity)]
  have hd : ((b.card:ℝ)+4) / ((n:ℝ)+1) ≤ (C+4) / Real.sqrt n := by
    apply (div_le_div_iff₀ (by positivity) hs).mpr
    nlinarith [mul_le_mul_of_nonneg_right hb hs.le, mul_nonneg (sub_nonneg.mpr hs1) hs.le,
      congrArg (C * ·) sq]
  have hmono : F w v n / Real.sqrt ((n:ℝ)+1) ≤ F w v n / Real.sqrt n := by
    apply div_le_div_of_nonneg_left _ hs (Real.sqrt_le_sqrt (by linarith))
    rw [← hval]
    positivity
  have hfin := finite_lower hw.le hv.le hp
  rw [hval] at hfin
  have hfinal := hfin.trans (add_le_add hmono
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (by positivity)))
  linarith

/-- The sole remaining implication for the value equality after the lower bound
is the full, unconditional upper recovery. This theorem records the interface. -/
theorem variationalLimit_of_fullWidthRecovery (upper : FullWidthRecovery) : VariationalLimit := by
  intro w v hw hv
  apply tendsto_order.2
  constructor
  · intro x hx
    have he : 0 < (T w v-x)/2 := by linarith
    filter_upwards [eventually_lower hw hv he] with n hn
    linarith
  · intro x hx
    obtain ⟨y,hy,hyx⟩ := exists_lt_of_csInf_lt (costs_nonempty w v) hx
    obtain ⟨μ,ν,hp,rfl⟩ := hy
    have he : 0 < (x - cost w v μ ν)/2 := by linarith
    obtain ⟨N,hN⟩ := upper w v hw hv μ ν hp _ he
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨b,c,hbc,hbudget⟩ := hN n hn
    have h := div_le_div_of_nonneg_right (F_le_cost w v hbc) (Real.sqrt_nonneg n)
    linarith

#print axioms finite_lower
#print axioms eventually_lower
#print axioms variationalLimit_of_fullWidthRecovery
end ROCore

