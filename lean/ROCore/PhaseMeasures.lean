import ROCore.UniversalLaw
import ROCore.LossRepair

noncomputable section
namespace ROCore.PhaseTable
open MeasureTheory Finset
open scoped ENNReal NNReal BigOperators

variable {M : ℕ} [NeZero M]

def weightNN (law : CyclicLaw M) (x : ZMod M) : ℝ≥0 :=
  ⟨(law.weight x : ℝ), by exact_mod_cast law.nonnegative x⟩

theorem weightNN_sum (law : CyclicLaw M) : ∑ x, weightNN law x = 1 := by
  apply NNReal.eq
  push_cast
  change ∑ x, ((law.weight x : ℚ) : ℝ) = 1
  exact_mod_cast law.normalized

def CyclicLaw.orientedNN (law : CyclicLaw M) (t : ZMod M) : ℝ≥0 := by
  classical
  exact M * ∑ x, if law.edge x (t-x) ∧ law.select t x ∧ ¬ law.select t (t-x)
    then weightNN law x * weightNN law (t-x) else 0

theorem coe_orientedNN (law : CyclicLaw M) (t : ZMod M) :
    (law.orientedNN t : ℝ) = (law.oriented t : ℝ) := by
  classical
  unfold CyclicLaw.orientedNN CyclicLaw.oriented
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp [*,weightNN]

private theorem scaled_conv (a b : ℝ≥0) (μ ν : FM) :
    (a • μ.toMeasure).conv (b • ν.toMeasure) = (a*b) • μ.toMeasure.conv ν.toMeasure := by
  rw [smul_conv_left, Measure.conv_comm μ.toMeasure, smul_conv_left,
    Measure.conv_comm ν.toMeasure, smul_smul]

def mixedPhase (B C : ZMod M → FM) (t : ZMod M) : Measure ℝ :=
  (M:ℝ≥0) • ∑ x, (B x).toMeasure.conv (C (t-x)).toMeasure

def CyclicLaw.outerPhase (law : CyclicLaw M) (B : ZMod M → FM) (t : ZMod M) :
    Measure ℝ := by
  classical
  exact (M:ℝ≥0) • ∑ x, if law.edge x (t-x) ∧ law.select t x ∧ ¬ law.select t (t-x)
    then (B x).toMeasure.conv (B (t-x)).toMeasure else 0

def scaleFM (a : ℝ≥0) (μ : FM) : FM := ⟨a • μ.toMeasure,inferInstance⟩

private theorem split_outer (law : CyclicLaw M) (c : ℝ≥0) (μ : FM) (t : ZMod M) :
    law.outerPhase (fun x => scaleFM (c*weightNN law x) μ) t =
      (c^2*law.orientedNN t) • μ.toMeasure.conv μ.toMeasure := by
  classical
  unfold CyclicLaw.outerPhase CyclicLaw.orientedNN
  let p := weightNN law
  let g := fun x : ZMod M => if law.edge x (t-x) ∧ law.select t x ∧ ¬ law.select t (t-x)
    then p x * p (t-x) else 0
  have he (x : ZMod M) :
      (if law.edge x (t-x) ∧ law.select t x ∧ ¬ law.select t (t-x)
      then (scaleFM (c*p x) μ).toMeasure.conv (scaleFM (c*p (t-x)) μ).toMeasure else 0)
      = (c^2*g x) • μ.toMeasure.conv μ.toMeasure := by
    by_cases h : law.edge x (t-x) ∧ law.select t x ∧ ¬ law.select t (t-x)
    · rw [if_pos h,show g x = p x * p (t-x) from if_pos h]
      change ((c*p x) • μ.toMeasure).conv ((c*p (t-x)) • μ.toMeasure) = _
      rw [scaled_conv]
      congr 1
      ring
    · simp [h,g]
  change (M:ℝ≥0) • _ = (c^2 * ((M:ℝ≥0)*∑ x, g x)) • _
  trans (M:ℝ≥0) • ∑ x, (c^2*g x) • μ.toMeasure.conv μ.toMeasure
  · apply congrArg ((M:ℝ≥0) • ·)
    exact Finset.sum_congr rfl fun x _ => he x
  rw [← Finset.sum_smul,← Finset.mul_sum,smul_smul]
  congr 1
  ring

private theorem split_mixed (law : CyclicLaw M) (c : ℝ≥0) (μ ν : FM) (t : ZMod M) :
    mixedPhase (fun x => scaleFM (c*weightNN law x) μ)
        (fun _ => scaleFM (c/(M:ℝ≥0)) ν) t = c^2 • μ.toMeasure.conv ν.toMeasure := by
  classical
  unfold mixedPhase
  trans (M:ℝ≥0) • ∑ x, ((c*weightNN law x)*(c/(M:ℝ≥0))) • μ.toMeasure.conv ν.toMeasure
  · apply congrArg ((M:ℝ≥0) • ·)
    exact Finset.sum_congr rfl fun x _ => scaled_conv _ _ μ ν
  rw [← Finset.sum_smul,← Finset.sum_mul,← Finset.mul_sum,weightNN_sum,smul_smul]
  congr 1
  have hM : (M:ℝ≥0) ≠ 0 := by exact_mod_cast NeZero.ne M
  field_simp
  ring

/-- The common independent set and all macro measures can be frozen before
any integer recovery. Each color is identified with its own phase. The two
rows sum to exactly the same prescribed inflation of the input measures. -/
theorem phase_measure_split (μ ν : FM) (h : Feasible μ ν) (c : ℝ≥0) (hc : 1 < c) :
    ∃ (M : ℕ) (_ : NeZero M) (law : CyclicLaw M) (B C : ZMod M → FM),
      (∑ x, (B x).toMeasure) = c • μ.toMeasure ∧
      (∑ x, (C x).toMeasure) = c • ν.toMeasure ∧
      (∀ x, Supported (B x).toMeasure ∧ Supported (C x).toMeasure) ∧
      (∀ t, Lambda ≤ mixedPhase B C t ∧ Lambda ≤ law.outerPhase B t) ∧
      (∀ x, B x = scaleFM (c*weightNN law x) μ ∧ C x = scaleFM (c/(M:ℝ≥0)) ν) ∧
      ∀ t, 1 ≤ c^2*law.orientedNN t*2 := by
  classical
  have hcr : (1:ℝ) < c := by exact_mod_cast hc
  have hsq : (1:ℝ) < (c:ℝ)^2 := by nlinarith
  let ε := 1 - 1/(c:ℝ)^2
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one (by positivity)).mpr hsq)
  obtain ⟨M,hM,law,hl⟩ := universal_oriented_phase ε hε
  let B := fun x => scaleFM (c*weightNN law x) μ
  let C := fun _ : ZMod M => scaleFM (c/(M:ℝ≥0)) ν
  have hm : (M:ℝ≥0) ≠ 0 := by exact_mod_cast NeZero.ne M
  have amplitude (t : ZMod M) : 1 ≤ (c^2*law.orientedNN t)*2 := by
    have hor := hl t
    rw [← coe_orientedNN] at hor
    have hpos : 0 < (c:ℝ)^2 := by linarith
    have ho : 1 ≤ (c:ℝ)^2 * (law.orientedNN t:ℝ) * 2 := by
      dsimp [ε] at hor
      rw [sub_sub_cancel,div_div] at hor
      have hh := (div_le_iff₀ (mul_pos hpos (by norm_num : (0:ℝ)<2))).mp hor
      linarith only [hh]
    exact_mod_cast ho
  refine ⟨M,hM,law,B,C,?_,?_,?_,fun t => ⟨?_,?_⟩,fun _ => ⟨rfl,rfl⟩,amplitude⟩
  · change (∑ x, (c * weightNN law x) • μ.toMeasure) = _
    rw [← Finset.sum_smul,← Finset.mul_sum,weightNN_sum,mul_one]
  · change (∑ _x : ZMod M, (c / (M:ℝ≥0)) • ν.toMeasure) = _
    rw [← Finset.sum_smul,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    congr 1
    field_simp
  · intro x
    change (_ • μ.toMeasure) _ = 0 ∧ (_ • ν.toMeasure) _ = 0
    simp only [Measure.smul_apply,show μ.toMeasure _ = 0 from h.1,
      show ν.toMeasure _ = 0 from h.2.1,smul_zero,and_self]
  · rw [show mixedPhase B C t = _ from split_mixed law c μ ν t]
    have h1 : (1:ℝ≥0) ≤ c^2 := by exact_mod_cast hsq.le
    intro s
    apply (h.2.2.2 s).trans
    change _ ≤ (↑(c^2:ℝ≥0):ℝ≥0∞) * _
    simpa using mul_le_mul_right' (ENNReal.coe_le_coe.mpr h1) (μ.toMeasure.conv ν.toMeasure s)
  · rw [show law.outerPhase B t = _ from split_outer law c μ t]
    have h1 := amplitude t
    intro s
    let a := c^2*law.orientedNN t
    change _ ≤ (↑a:ℝ≥0∞) * _
    have hh := h.2.2.1 s
    rw [Measure.add_apply,← two_mul] at hh
    calc
      Lambda s ≤ (↑(a*2):ℝ≥0∞)*Lambda s := by
        simpa using mul_le_mul_right' (ENNReal.coe_le_coe.mpr h1) (Lambda s)
      _ = (↑a:ℝ≥0∞)*(2*Lambda s) := by push_cast; ring
      _ ≤ _ := mul_le_mul_left' hh _

#print axioms phase_measure_split
end ROCore.PhaseTable
