import SPEC
import ROCore.UniversalLaw
import Mathlib.Data.Rat.BigOperators

/-! Theorem 3.1. Transport one cyclic law, including its graph and all targets. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace Comparison
open ROCore.PhaseTable

variable {M : ℕ} [NeZero M]

/-- The distribution is extended along ℚ → ℝ. No vertices or edges are dropped. -/
def phaseLaw (A : CyclicLaw M) : RO0001.PhaseLaw M where
  weight x := (A.weight x : ℝ)
  nonneg x := by exact_mod_cast A.nonnegative x
  normalized := by rw [← Rat.cast_sum, A.normalized, Rat.cast_one]
  graph := {
    Adj := A.edge
    symm := fun {x y} => A.symmetric x y
    loopless := A.irreflexive
  }
  short t := {x | A.select t x}
  independent := A.independent

theorem phase_weight (A : CyclicLaw M) (x : ZMod M) :
    (phaseLaw A).weight x = (A.weight x : ℝ) := rfl

theorem phase_edge (A : CyclicLaw M) (x y : ZMod M) :
    (phaseLaw A).graph.Adj x y ↔ A.edge x y := Iff.rfl

theorem phase_short (A : CyclicLaw M) (t x : ZMod M) :
    x ∈ (phaseLaw A).short t ↔ A.select t x := Iff.rfl

/-- For fixed first endpoint and target, only y = t - x contributes. -/
theorem density_ordered (A : CyclicLaw M) (t : ZMod M) :
    (phaseLaw A).density ((phaseLaw A).hit t) = (A.ordered t : ℝ) := by
  unfold RO0001.PhaseLaw.density CyclicLaw.ordered
  rw [Rat.cast_mul, show ((M : ℚ) : ℝ) = (M : ℝ) by simp, Rat.cast_sum]
  apply congrArg ((M : ℝ) * ·)
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.sum_eq_single_of_mem (t - x) (Finset.mem_univ _)]
  · have hs : x + (t - x) = t := by rw [add_comm, sub_add_cancel]
    by_cases he : A.edge x (t - x) ∧ (A.select t x ∨ A.select t (t - x)) <;>
      simp [RO0001.PhaseLaw.hit, phaseLaw, hs, he]
  · intro y _ hy
    have hs : x + y ≠ t := fun h => hy (eq_sub_iff_add_eq.mpr ((add_comm y x).trans h))
    simp [RO0001.PhaseLaw.hit, hs]

/-- The two independently proved orientation identities agree on the same law. -/
theorem density_oriented (A : CyclicLaw M) (t : ZMod M) :
    (phaseLaw A).density ((phaseLaw A).directed t) = (A.oriented t : ℝ) := by
  have h := density_ordered A t
  rw [RO0001.PhaseLaw.density_hit, A.ordered_eq_twice, Rat.cast_mul, Rat.cast_ofNat] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h

/-- Obtain the witness once. Both bounds hold for it at every target. -/
theorem phase31 : RO0001.Theorem31 := by
  intro ε hε
  obtain ⟨M, hM, A, hA⟩ := universal_phase ε hε
  refine ⟨M, hM, phaseLaw A, fun t => ?_⟩
  rw [density_ordered, density_oriented]
  refine ⟨hA t, ?_⟩
  have h := hA t
  rw [A.ordered_eq_twice, Rat.cast_mul, Rat.cast_ofNat] at h
  linarith

end Comparison
