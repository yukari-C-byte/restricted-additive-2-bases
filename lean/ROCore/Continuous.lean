import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! The finite Borel measures here are on the real line with its usual topology.
The feasibility witness uses a unit interval and two endpoint atoms. -/
noncomputable section
namespace ROCore
open MeasureTheory Set
open scoped ENNReal

def Lambda : Measure ℝ := volume.restrict (Icc 0 2)

theorem lambda_mass : Lambda univ = 2 := by
  norm_num [Lambda, Real.volume_Icc]

abbrev FM := FiniteMeasure ℝ

def Supported (μ : Measure ℝ) : Prop := μ (Icc (0 : ℝ) 1)ᶜ = 0

def Feasible (μ ν : FM) : Prop :=
  Supported μ.toMeasure ∧ Supported ν.toMeasure ∧
    Lambda + Lambda ≤ μ.toMeasure.conv μ.toMeasure ∧ Lambda ≤ μ.toMeasure.conv ν.toMeasure

def cost (w v : ℝ) (μ ν : FM) : ℝ := w * μ.mass + v * ν.mass

def costs (w v : ℝ) : Set ℝ := {a | ∃ μ ν, Feasible μ ν ∧ cost w v μ ν = a}

def T (w v : ℝ) : ℝ := sInf (costs w v)

private def unitVol : Measure ℝ := volume.restrict (Icc 0 1)
private def ends : Measure ℝ := Measure.dirac 0 + Measure.dirac 1

private instance : IsFiniteMeasure unitVol :=
  isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
private instance : IsFiniteMeasure ends := by unfold ends; infer_instance

private theorem translated_unit :
    (Measure.dirac (1 : ℝ)).conv unitVol = volume.restrict (Icc 1 2) := by
  have hp : (fun x : ℝ => 1+x) ⁻¹' (Icc 1 2) = Icc 0 1 := by
    ext x
    change (1 ≤ 1+x ∧ 1+x ≤ 2) ↔ 0 ≤ x ∧ x ≤ 1
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  have ht := Measure.restrict_map (μ := (volume : Measure ℝ))
    (measurable_const.add measurable_id : Measurable (fun x : ℝ => 1+x))
    (measurableSet_Icc : MeasurableSet (Icc (1 : ℝ) 2))
  rw [map_add_left_eq_self, hp] at ht
  rw [Measure.conv, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  exact ht.symm

private theorem mixed_lower : Lambda ≤ ends.conv unitVol := by
  have h : Icc (0 : ℝ) 2 = Icc 0 1 ∪ Icc 1 2 := by
    ext x
    change (0 ≤ x ∧ x ≤ 2) ↔ (0 ≤ x ∧ x ≤ 1) ∨ (1 ≤ x ∧ x ≤ 2)
    constructor
    · rintro ⟨h,k⟩
      rcases le_total x 1 with h' | h'
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr ⟨h',k⟩
    · rintro (⟨h',k⟩ | ⟨h',k⟩) <;> constructor <;> linarith
  rw [ends, Measure.add_conv, Measure.dirac_zero_conv, translated_unit, Lambda, h]
  exact Measure.restrict_union_le _ _

private theorem supported_unit : Supported unitVol := by
  simp [Supported, unitVol, Measure.restrict_apply, measurableSet_Icc]

private theorem supported_ends : Supported ends := by
  simp [Supported, ends, Measure.add_apply, Measure.dirac_apply' _ measurableSet_Icc.compl,
    Set.indicator_of_not_mem]

theorem feasible_nonempty : ∃ μ ν : FM, Feasible μ ν := by
  let μ : FM := ⟨ends + unitVol, inferInstance⟩
  let ν : FM := ⟨unitVol, inferInstance⟩
  refine ⟨μ, ν, ?_, supported_unit, ?_, ?_⟩
  · change (ends + unitVol) _ = 0
    rw [Measure.add_apply, show ends _ = 0 from supported_ends,
      show unitVol _ = 0 from supported_unit, add_zero]
  · change Lambda + Lambda ≤ (ends + unitVol).conv (ends + unitVol)
    rw [Measure.add_conv, Measure.conv_add, Measure.conv_add, Measure.conv_comm unitVol ends]
    exact add_le_add (mixed_lower.trans (fun s => le_add_self)) (mixed_lower.trans (fun s => le_self_add))
  · change Lambda ≤ (ends + unitVol).conv unitVol
    rw [Measure.add_conv]
    exact mixed_lower.trans (fun s => le_self_add)

theorem costs_nonempty (w v : ℝ) : (costs w v).Nonempty := by
  obtain ⟨μ,ν,h⟩ := feasible_nonempty
  exact ⟨_,μ,ν,h,rfl⟩

theorem cost_nonneg {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) (μ ν : FM) :
    0 ≤ cost w v μ ν := add_nonneg (mul_nonneg hw μ.mass.coe_nonneg) (mul_nonneg hv ν.mass.coe_nonneg)

theorem costs_bddBelow {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) : BddBelow (costs w v) := by
  refine ⟨0, ?_⟩
  rintro a ⟨μ,ν,_,rfl⟩
  exact cost_nonneg hw hv μ ν

theorem T_nonneg {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) : 0 ≤ T w v := by
  apply le_csInf (costs_nonempty w v)
  rintro a ⟨μ,ν,_,rfl⟩
  exact cost_nonneg hw hv μ ν

theorem T_le_cost {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) {μ ν : FM}
    (h : Feasible μ ν) : T w v ≤ cost w v μ ν :=
  csInf_le (costs_bddBelow hw hv) ⟨μ,ν,h,rfl⟩

#print axioms lambda_mass
#print axioms feasible_nonempty
#print axioms T_nonneg
#print axioms T_le_cost
end ROCore


