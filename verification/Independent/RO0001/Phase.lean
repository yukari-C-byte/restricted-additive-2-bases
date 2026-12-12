import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic

/-! Section 3, pp. 4–6. Only the elementary symmetry of the two directions is proved. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace RO0001

/-- One graph and one law. Each target gets its own independent set in that graph. -/
structure PhaseLaw (M : ℕ) [NeZero M] where
  weight : ZMod M → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  normalized : ∑ x, weight x = 1
  graph : SimpleGraph (ZMod M)
  short : ZMod M → Set (ZMod M)
  independent : ∀ t x y, x ∈ short t → y ∈ short t → ¬ graph.Adj x y

namespace PhaseLaw

variable {M : ℕ} [NeZero M] (L : PhaseLaw M)

/-- The two independent draws form an ordered pair. -/
def density (E : ZMod M → ZMod M → Prop) : ℝ :=
  (M : ℝ) * ∑ x, ∑ y, if E x y then L.weight x * L.weight y else 0

def hit (t x y : ZMod M) : Prop :=
  x + y = t ∧ L.graph.Adj x y ∧ (x ∈ L.short t ∨ y ∈ L.short t)

def directed (t x y : ZMod M) : Prop :=
  x + y = t ∧ L.graph.Adj x y ∧ x ∈ L.short t ∧ y ∉ L.short t

theorem split_hit (t x y : ZMod M) :
    L.hit t x y ↔ L.directed t x y ∨ L.directed t y x := by
  constructor
  · rintro ⟨hs, ha, hx | hy⟩
    · exact .inl ⟨hs, ha, hx, fun hy => L.independent t x y hx hy ha⟩
    · exact .inr ⟨(add_comm y x).trans hs, ha.symm, hy,
        fun hx => L.independent t x y hx hy ha⟩
  · rintro (⟨hs, ha, hx, _⟩ | ⟨hs, ha, hy, _⟩)
    · exact ⟨hs, ha, .inl hx⟩
    · exact ⟨(add_comm x y).trans hs, ha.symm, .inr hy⟩

/-- A check on both orientation and normalization, independent of the construction. -/
theorem density_hit (t : ZMod M) :
    L.density (L.hit t) = 2 * L.density (L.directed t) := by
  let f := fun x y => if L.directed t x y then L.weight x * L.weight y else 0
  have decomp (x y : ZMod M) :
      (if L.hit t x y then L.weight x * L.weight y else 0) = f x y + f y x := by
    by_cases h : L.directed t x y
    · have h' : ¬ L.directed t y x := fun k => h.2.2.2 k.2.2.1
      simp [f, L.split_hit, h, h']
    · by_cases k : L.directed t y x <;> simp [f, L.split_hit, h, k, mul_comm]
  unfold density
  simp_rw [decomp, Finset.sum_add_distrib]
  rw [show (∑ x, ∑ y, f y x) = ∑ x, ∑ y, f x y from Finset.sum_comm,
      mul_add, two_mul]

end PhaseLaw

/-- Theorem 3.1, including the oriented bound on exactly the same data. -/
def Theorem31 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (M : ℕ) (_ : NeZero M) (L : PhaseLaw M), ∀ t : ZMod M,
      1 - ε ≤ L.density (L.hit t) ∧
      (1 - ε) / 2 ≤ L.density (L.directed t)

end RO0001
