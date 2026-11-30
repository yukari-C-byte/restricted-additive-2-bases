import ROCore.BoxRows
import ROCore.PhaseMeasures

/-! Physical endpoint intensities for the special case in which a color is its
own residue class. Expected counts under independent site sampling are sums
of products of the two endpoint probabilities. -/
noncomputable section
namespace ROCore.PhaseSampling
open MeasureTheory Set PhaseTable Quantization
open scoped NNReal ENNReal BigOperators

variable {M : ℕ} [NeZero M]

def site (u : ℤ) (r : ZMod M) : ℤ := M*u+r.val
def carry (t r : ZMod M) : ℤ := if M ≤ r.val + (t-r).val then 1 else 0

theorem site_sum_iff (t r : ZMod M) (a u v : ℤ) :
    site u r + site v (t-r) = site a t ↔ v = a-carry t r-u := by
  have he : r + (t-r) = t := by abel
  have hm : (M:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hr : (r.val:ℤ) + (t-r).val = t.val + (M:ℤ)*carry t r := by
    unfold carry
    split_ifs with h
    · have hh := ZMod.val_add_val_of_le (a := r) (b := t-r) h
      rw [he] at hh
      simpa only [mul_one] using (show (r.val:ℤ) + (t-r).val = t.val + (M:ℤ) by exact_mod_cast hh)
    · have hh := ZMod.val_add_of_lt (a := r) (b := t-r) (lt_of_not_ge h)
      rw [he] at hh
      simpa only [mul_zero, add_zero] using (show (r.val:ℤ)+(t-r).val = t.val by exact_mod_cast hh.symm)
  unfold site
  constructor
  · intro e
    have H : (M:ℤ)*(u+v+carry t r-a) = 0 := by linarith only [hr,e]
    have := (mul_eq_zero.mp H).resolve_left hm
    omega
  · intro e
    subst v
    linarith only [hr]

def intensity (m k : ℕ) (L : ℝ≥0) (B : ZMod M → FM) (r : ZMod M) (u : ℤ) : ℝ≥0∞ :=
  L * boxRow m k (B r) {u}

/-- All intensity products for this ordered pair of physical residues, at
the exact integer target site a t. The coarse right endpoint is unique. -/
def load (m k : ℕ) (L : ℝ≥0) (B D : ZMod M → FM) (t r : ZMod M) (a : ℤ) : ℝ≥0∞ :=
  ∑' u : ℤ, intensity m k L B r u * intensity m k L D (t-r) (a-carry t r-u)

private theorem point_scale (m : ℕ) {k : ℕ} (hk : 0 < k) (x : ℝ≥0) (μ : FM) (u : ℤ) :
    boxRow m k (scaleFM x μ) {u} = x * boxRow m k μ {u} := by
  simp only [boxRow, blur_point _ hk, histogram, show (scaleFM x μ).toMeasure = x • μ.toMeasure from rfl,
    Measure.map_smul, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  ring

private theorem sum_pairs (P Q : Measure ℤ) [SFinite Q] (b : ℤ) :
    (∑' u : ℤ, P {u} * Q {b-u}) = (P.conv Q) {b} := by
  rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton _),
    Measure.prod_apply ((measurableSet_singleton _).preimage measurable_add),lintegral_countable']
  apply tsum_congr
  intro u
  have pre : (fun v : ℤ => u+v) ⁻¹' {b} = {b-u} := by ext v; change u+v=b ↔ v=b-u; omega
  change _ = Q ((fun v : ℤ => u+v) ⁻¹' {b}) * P {u}
  rw [pre, mul_comm]

theorem load_eq (m : ℕ) {k : ℕ} (hk : 0 < k) (L : ℝ≥0) {B D : ZMod M → FM}
    (t r : ZMod M) (a : ℤ) (x y : ℝ≥0) (μ ν : FM)
    (hB : B r = scaleFM x μ) (hD : D (t-r) = scaleFM y ν) :
    load m k L B D t r a = (↑(L^2*x*y) : ℝ≥0∞) *
      ((boxRow m k μ).conv (boxRow m k ν)) {a-carry t r} := by
  haveI : IsFiniteMeasure (boxRow m k ν) := ⟨by rw [boxRow_mass m hk]; exact measure_lt_top _ _⟩
  rw [load, ← sum_pairs, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro u
  simp only [intensity,hB,hD,point_scale m hk,ENNReal.coe_mul,ENNReal.coe_pow]
  ring

def allowed (law : CyclicLaw M) (t r : ZMod M) : Prop :=
  law.edge r (t-r) ∧ law.select t r ∧ ¬ law.select t (t-r)

theorem distinct_ends {law : CyclicLaw M} {t r : ZMod M} (h : allowed law t r) :
    r ≠ t-r := by
  intro e
  exact h.2.2 (e ▸ h.2.1)

theorem phase_of_site (u : ℤ) (r : ZMod M) : ((site u r : ℤ) : ZMod M) = r := by
  simp [site]

theorem physical_distinct {law : CyclicLaw M} {t r : ZMod M} (h : allowed law t r) (u v : ℤ) :
    site u r ≠ site v (t-r) := by
  intro e
  exact distinct_ends h (by simpa only [phase_of_site] using congrArg (fun z : ℤ => (z : ZMod M)) e)

def unitMass (m k : ℕ) : ℝ≥0∞ := (k:ℝ≥0∞)⁻¹ * ENNReal.ofReal (((k:ℝ)-1)/m)

/-- The same color-specific quota works throughout the interior. In the
outer layer only the orientation from the common selected set is counted. -/
theorem color_loads {μ ν : FM} (hf : Feasible μ ν) (law : CyclicLaw M)
    (c L : ℝ≥0) (B D : ZMod M → FM)
    (splitRow : ∀ x, B x = scaleFM (c*weightNN law x) μ ∧ D x = scaleFM (c/M) ν)
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (t r : ZMod M) (a : ℤ)
    (lo : 2*(k:ℤ)-2 ≤ a) (hi : a ≤ 2*(m:ℤ)-1) :
    (allowed law t r →
      (↑(L^2*(c*weightNN law r)*(c*weightNN law (t-r))) : ℝ≥0∞) * (2*unitMass m k) ≤
      load m k L B B t r a) ∧
    (↑(L^2*(c*weightNN law r)*(c/M)) : ℝ≥0∞) * unitMass m k ≤ load m k L B D t r a := by
  have hc : carry t r = 0 ∨ carry t r = 1 := by unfold carry; split <;> simp
  have cap := feasible_atoms hf hm hk (a-carry t r) (by omega) (by omega)
  rw [load_eq m hk L t r a _ _ _ _ (splitRow r).1 (splitRow (t-r)).1,
    load_eq m hk L t r a _ _ _ _ (splitRow r).1 (splitRow (t-r)).2]
  refine ⟨fun _ => mul_le_mul_left' ?_ _, mul_le_mul_left' cap.2 _⟩
  simpa only [unitMass,two_mul,mul_add] using cap.1

def eligibleLoad (m k : ℕ) (L : ℝ≥0) (B : ZMod M → FM) (law : CyclicLaw M)
    (t : ZMod M) (a : ℤ) : ℝ≥0∞ := by
  classical
  exact ∑ r, if allowed law t r then load m k L B B t r a else 0

/-- Sum the common per-color intensities at the true physical address.
Multiplication by M on the right makes the normalizing phase frequency explicit. -/
theorem total_loads {μ ν : FM} (hf : Feasible μ ν) (law : CyclicLaw M)
    (c L : ℝ≥0) (hc : 1 ≤ c) (B D : ZMod M → FM)
    (splitRow : ∀ x, B x = scaleFM (c*weightNN law x) μ ∧ D x = scaleFM (c/M) ν)
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (t : ZMod M) (a : ℤ)
    (amp : 1 ≤ c^2*law.orientedNN t*2) (lo : 2*(k:ℤ)-2 ≤ a) (hi : a ≤ 2*(m:ℤ)-1) :
    (↑(L^2) : ℝ≥0∞) * unitMass m k ≤ (M:ℝ≥0∞)*eligibleLoad m k L B law t a ∧
    (↑(L^2) : ℝ≥0∞) * unitMass m k ≤ (M:ℝ≥0∞)*∑ r, load m k L B D t r a := by
  classical
  let U := unitMass m k
  let w := weightNN law
  let g := fun r : ZMod M => if allowed law t r then w r*w (t-r) else 0
  have gid : (M:ℝ≥0)*∑ r, g r = law.orientedNN t := by
    unfold CyclicLaw.orientedNN
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : law.edge r (t-r) ∧ law.select t r ∧ ¬law.select t (t-r) <;>
      simp [g,allowed,h,w]
  have E := color_loads hf law c L B D splitRow hm hk t
  have out (r : ZMod M) : (g r : ℝ≥0∞) * (↑(L^2*c^2) * (2*U)) ≤
      (if allowed law t r then load m k L B B t r a else 0) := by
    by_cases h : allowed law t r
    · rw [if_pos h]
      apply le_trans (le_of_eq ?_) ((E r a lo hi).1 h)
      simp only [g,if_pos h,ENNReal.coe_mul,ENNReal.coe_pow,w,U]
      ring
    · simp [g,h]
  have mix (r : ZMod M) : (w r : ℝ≥0∞) * (↑(L^2*c*(c/M))*U) ≤ load m k L B D t r a := by
    apply le_trans (le_of_eq ?_) (E r a lo hi).2
    simp only [ENNReal.coe_mul,w,U]
    ring
  have gsum : (M:ℝ≥0∞)*(∑ r, (g r:ℝ≥0∞)) = (law.orientedNN t : ℝ≥0∞) := by exact_mod_cast gid
  have wsum : ∑ r, (w r : ℝ≥0∞) = 1 := by exact_mod_cast weightNN_sum law
  have Mpos : (M:ℝ≥0) ≠ 0 := by exact_mod_cast NeZero.ne M
  have csq : 1 ≤ c^2 := one_le_pow₀ hc
  constructor
  · calc
      _ ≤ ((L^2*(c^2*law.orientedNN t*2) : ℝ≥0) : ℝ≥0∞)*U := by
        apply mul_le_mul_right'
        exact ENNReal.coe_le_coe.mpr (le_mul_of_one_le_right (zero_le _) amp)
      _ = (M:ℝ≥0∞)*∑ r, (g r:ℝ≥0∞)*(↑(L^2*c^2)*(2*U)) := by
        rw [← Finset.sum_mul]
        push_cast
        rw [← gsum]
        ring
      _ ≤ _ := mul_le_mul_left' (Finset.sum_le_sum (fun r _ => out r)) _
  · calc
      _ ≤ ((L^2*c^2 : ℝ≥0) : ℝ≥0∞)*U := by
        apply mul_le_mul_right'
        exact ENNReal.coe_le_coe.mpr (le_mul_of_one_le_right (zero_le _) csq)
      _ = (M:ℝ≥0∞)*∑ r, (w r:ℝ≥0∞)*(↑(L^2*c*(c/M))*U) := by
        rw [← Finset.sum_mul,wsum,one_mul,← mul_assoc]
        congr 1
        exact_mod_cast (show L^2*c^2 = (M:ℝ≥0)*(L^2*c*(c/M)) by field_simp; ring)
      _ ≤ _ := mul_le_mul_left' (Finset.sum_le_sum (fun r _ => mix r)) _

theorem intensity_cap (m : ℕ) {k : ℕ} (hk : 0 < k) (L : ℝ≥0) (B : ZMod M → FM)
    (r : ZMod M) (u : ℤ) :
    intensity m k L B r u ≤ L*((k:ℝ≥0∞)⁻¹*(B r).toMeasure univ) :=
  mul_le_mul_left' (boxRow_bound m hk (B r) u) _

/-- Sum over all actual locations, grouped by their unique residue. -/
theorem total_intensity (m : ℕ) {k : ℕ} (hk : 0 < k) (L c : ℝ≥0) (B : ZMod M → FM)
    (μ : FM) (hs : (∑ r, (B r).toMeasure) = c • μ.toMeasure) :
    ∑ r, ∑' u : ℤ, intensity m k L B r u = ↑(L*c) * μ.toMeasure univ := by
  have row (r : ZMod M) : (∑' u : ℤ, intensity m k L B r u) = L * (B r).toMeasure univ := by
    simp only [intensity, ENNReal.tsum_mul_left]
    congr 1
    have one := lintegral_countable' (μ := boxRow m k (B r)) (fun _ : ℤ => (1:ℝ≥0∞))
    simpa only [lintegral_const,one_mul,boxRow_mass m hk] using one.symm
  simp_rw [row]
  rw [← Finset.mul_sum, ← Measure.finset_sum_apply Finset.univ (fun r => (B r).toMeasure) univ,hs,
    Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.coe_mul,mul_assoc]

#print axioms intensity_cap
#print axioms total_intensity
#print axioms total_loads
#print axioms physical_distinct
#print axioms site_sum_iff
#print axioms load_eq
#print axioms distinct_ends
#print axioms color_loads
end ROCore.PhaseSampling
