import ROCore.Counting
import ROCore.Grid
import ROCore.LossRepair
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace ROCore.Empirical
open RO MeasureTheory Set
open scoped BigOperators NNReal ENNReal

def step (n : ℕ) : ℝ≥0 := ((n:ℝ≥0)+1)⁻¹

@[simp] theorem coe_step (n : ℕ) : ((step n : ℝ≥0) : ℝ) = ((n:ℝ)+1)⁻¹ := by simp [step]

theorem step_pos (n : ℕ) : 0 < (step n : ℝ) := by rw [coe_step]; positivity

def jitter (n : ℕ) := Grid.uniformCell (step n)

instance (n : ℕ) : IsProbabilityMeasure (jitter n) := Grid.uniform_probability (step_pos n)

def atomSum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : Measure ℝ := ∑ i ∈ s, Measure.dirac (f i)

@[simp] theorem atomSum_mass {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    atomSum s f univ = s.card := by
  simp [atomSum, Measure.finset_sum_apply]

instance {ι : Type*} (s : Finset ι) (f : ι → ℝ) : IsFiniteMeasure (atomSum s f) :=
  ⟨by simp⟩

private theorem atomSum_conv {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (μ : Measure ℝ) [SFinite μ] :
    (atomSum s f).conv μ = ∑ i ∈ s, (Measure.dirac (f i)).conv μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [atomSum]
  | @insert x s hx ih =>
    have e : atomSum (insert x s) f = Measure.dirac (f x) + atomSum s f := by
      simp [atomSum, hx]
    rw [e, Measure.add_conv, ih, Finset.sum_insert hx]

private theorem pair_atoms (h : ℝ) (b c : Finset ℤ) :
    (atomSum b (fun z => z*h)).conv (atomSum c (fun z => z*h)) =
      ∑ p ∈ b ×ˢ c, Measure.dirac (((p.1+p.2:ℤ):ℝ)*h) := by
  rw [atomSum_conv, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Measure.conv_comm, atomSum_conv]
  apply Finset.sum_congr rfl
  intro j hj
  rw [shift_conv, Measure.map_dirac (by fun_prop)]
  congr 1
  push_cast
  ring

private theorem target_atoms (n : ℕ) (h : ℝ) :
    atomSum (J n) (fun z => z*h) = Grid.grid h n := by
  have e : J n = (Finset.range (n+1)).image (fun z : ℕ => (z : ℤ)) := by
    ext x
    simp only [J, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h0,hn⟩
      exact ⟨x.toNat,by omega,by omega⟩
    · rintro ⟨t,ht,rfl⟩
      omega
  rw [atomSum, e, Finset.sum_image (by intro i hi j hj he; exact_mod_cast he), Grid.grid_sum]
  simp

def raw (n : ℕ) (b : Finset ℤ) := atomSum b (fun z => z*(step n:ℝ))

def diag (n : ℕ) (b : Finset ℤ) := atomSum b (fun z => (↑(z+z:ℤ):ℝ)*(step n))

instance (n : ℕ) (b : Finset ℤ) : IsFiniteMeasure (raw n b) := by unfold raw; infer_instance
instance (n : ℕ) (b : Finset ℤ) : IsFiniteMeasure (diag n b) := by unfold diag; infer_instance

theorem raw_coverage {n : ℕ} {b c : Finset ℤ} (hp : PairOK n b c) :
    Grid.grid (step n) (2*n) ≤ (raw n b).conv (raw n c) ∧
    Grid.grid (step n) (2*n) + Grid.grid (step n) (2*n) ≤ (raw n b).conv (raw n b) + diag n b := by
  letI : IsOrderedAddMonoid (Measure ℝ) := { add_le_add_left := fun _ _ e k => add_le_add_left e k }
  let f := fun z : ℤ => Measure.dirac ((z:ℝ)*step n)
  have pos : ∀ z ∈ J (2*n), 0 ≤ f z := fun _ _ s => show (0:ℝ≥0∞) ≤ _ from zero_le _
  rw [← target_atoms]
  exact ⟨(mixed_test_sum hp f pos).trans_eq (pair_atoms _ _ _).symm,
    (self_test_sum hp f pos).trans_eq (congrArg (fun μ => μ + diag n b) (pair_atoms _ _ _).symm)⟩

private theorem conv_mass (μ ν : Measure ℝ) [SFinite ν] :
    μ.conv ν univ = μ univ * ν univ := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    ← univ_prod_univ, Measure.prod_prod]

def row (n : ℕ) (b : Finset ℤ) : FM :=
  ⟨NNReal.sqrt (step n) • (raw n b).conv (jitter n), inferInstance⟩

theorem row_mass (n : ℕ) (b : Finset ℤ) : (row n b).mass = NNReal.sqrt (step n) * b.card := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass]
  change (NNReal.sqrt (step n) • (raw n b).conv (jitter n)) univ = _
  simp only [Measure.smul_apply, conv_mass, measure_univ, mul_one, raw, atomSum_mass,
    ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_natCast]

theorem row_supported {n : ℕ} {b : Finset ℤ} (hb : b ⊆ J n) : Supported (row n b).toMeasure := by
  let h : ℝ := step n
  have hn : ((n:ℝ)+1)*h = 1 := by dsimp [h]; rw [coe_step]; field_simp
  change (NNReal.sqrt (step n) • (raw n b).conv (jitter n)) (Icc (0:ℝ) 1)ᶜ = 0
  rw [Measure.smul_apply]
  suffices e : (raw n b).conv (jitter n) (Icc (0:ℝ) 1)ᶜ = 0 by rw [e,smul_zero]
  rw [raw, atomSum_conv, Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro z hz
  rw [shift_conv, Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
  have hz' := Finset.mem_Icc.mp (hb hz)
  have hz0 : 0 ≤ (z:ℝ) := by exact_mod_cast hz'.1
  have hzn : (z:ℝ) ≤ n := by exact_mod_cast hz'.2
  have h0 : 0 < h := step_pos n
  have hs := Grid.uniform_supported h
  change (Grid.uniformCell h) ((fun y : ℝ => z*h+y) ⁻¹' (Icc 0 1)ᶜ) = 0
  apply measure_zero_iff_ae_nmem.mpr
  filter_upwards [hs] with y hy
  change ¬ ¬ (0 ≤ (z:ℝ)*h+y ∧ (z:ℝ)*h+y ≤ 1)
  exact not_not.mpr ⟨add_nonneg (mul_nonneg hz0 h0.le) hy.1,
    by nlinarith only [mul_le_mul_of_nonneg_right hzn h0.le,hy.2,hn]⟩

private def smear (n : ℕ) (μ : Measure ℝ) := step n • μ.conv ((jitter n).conv (jitter n))

private theorem smear_add (n : ℕ) (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    smear n (μ+ν) = smear n μ + smear n ν := by simp only [smear,Measure.add_conv,smul_add]

private theorem smear_mono (n : ℕ) {μ ν : Measure ℝ} (h : μ ≤ ν) : smear n μ ≤ smear n ν := by
  apply Measure.le_iff.mpr
  intro s hs
  simp only [smear, Measure.smul_apply, Measure.conv, Measure.map_apply (by fun_prop :
    Measurable (fun p : ℝ × ℝ => p.1+p.2)) hs, Measure.prod_apply (hs.preimage (by fun_prop :
    Measurable (fun p : ℝ × ℝ => p.1+p.2))), ENNReal.smul_def,smul_eq_mul]
  exact mul_le_mul_left' (lintegral_mono' h le_rfl) _

private theorem swap_middle (A B U : Measure ℝ) [SFinite A] [SFinite B] [SFinite U] :
    (A.conv U).conv (B.conv U) = (A.conv B).conv (U.conv U) := by
  rw [Measure.conv_assoc, ← Measure.conv_assoc U B U, Measure.conv_comm U B,
    Measure.conv_assoc B U U, ← Measure.conv_assoc]

private theorem row_conv (n : ℕ) (b c : Finset ℤ) :
    (row n b).toMeasure.conv (row n c).toMeasure = smear n ((raw n b).conv (raw n c)) := by
  change (NNReal.sqrt (step n) • (raw n b).conv (jitter n)).conv
    (NNReal.sqrt (step n) • (raw n c).conv (jitter n)) = _
  rw [smul_conv_left, Measure.conv_comm ((raw n b).conv (jitter n)), smul_conv_left,
    Measure.conv_comm ((raw n c).conv (jitter n)), smul_smul, NNReal.mul_self_sqrt, swap_middle] <;> rfl

private theorem cell_eq (n : ℕ) : Grid.segment 0 (step n) = step n • jitter n := by
  ext s hs
  have hn : step n ≠ 0 := by apply ne_of_gt; exact_mod_cast step_pos n
  simp only [jitter, Grid.uniformCell, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.ofReal_coe_nnreal, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hn : (step n : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top, one_mul]

def edge (n : ℕ) := Grid.segment 0 (step n) + Grid.segment (2-step n) 2

private theorem grid_lower (n : ℕ) :
    Lambda ≤ smear n (Grid.grid (step n) (2*n)) + edge n := by
  have h := (Grid.normalized_grid n).1
  rw [← coe_step] at h
  change Lambda ≤ (jitter n).conv ((Grid.grid (step n) (2*n)).conv (Grid.segment 0 (step n))) + edge n at h
  rw [cell_eq, Measure.conv_comm (Grid.grid _ _) (_ • _), smul_conv_left,
    Measure.conv_comm (jitter n) (_ • _), smul_conv_left, Measure.conv_comm (jitter n) (Grid.grid _ _),
    Measure.conv_assoc] at h
  exact h

def defect (n : ℕ) (b : Finset ℤ) := smear n (diag n b) + (edge n + edge n)

theorem mixed_defect {n : ℕ} {b c : Finset ℤ} (hp : PairOK n b c) :
    Lambda ≤ (row n b).toMeasure.conv (row n c).toMeasure + defect n b := by
  rw [row_conv]
  have he : edge n ≤ defect n b := Measure.le_add_left (Measure.le_add_right le_rfl)
  exact (grid_lower n).trans (add_le_add (smear_mono n (raw_coverage hp).1) he)

theorem self_defect {n : ℕ} {b c : Finset ℤ} (hp : PairOK n b c) :
    Lambda + Lambda ≤ (row n b).toMeasure.conv (row n b).toMeasure + defect n b := by
  rw [row_conv]
  have h := smear_mono n (raw_coverage hp).2
  rw [smear_add,smear_add] at h
  have e := add_le_add (grid_lower n) (grid_lower n)
  calc
    _ ≤ _ := e
    _ = (smear n (Grid.grid (step n) (2*n)) + smear n (Grid.grid (step n) (2*n))) +
        (edge n + edge n) := by ac_rfl
    _ ≤ _ := (add_le_add_right h _).trans_eq (add_assoc ..)

theorem defect_mass (n : ℕ) (b : Finset ℤ) :
    defect n b univ = (step n : ℝ≥0∞) * (b.card+4) := by
  have he : edge n univ = (step n : ℝ≥0∞) + (step n : ℝ≥0∞) := by
    simpa only [edge,ENNReal.ofReal_coe_nnreal] using (Grid.edge_deficit (h := (step n : ℝ))).2
  simp only [defect,smear,Measure.add_apply,Measure.smul_apply,conv_mass,measure_univ,mul_one,
    ENNReal.smul_def,smul_eq_mul,diag,atomSum_mass,he]
  ring

instance (n : ℕ) (b : Finset ℤ) : IsFiniteMeasure (defect n b) :=
  ⟨by rw [defect_mass]; finiteness⟩

#print axioms mixed_defect
#print axioms self_defect
#print axioms defect_mass
#print axioms raw_coverage
#print axioms row_mass
#print axioms row_supported
end ROCore.Empirical
