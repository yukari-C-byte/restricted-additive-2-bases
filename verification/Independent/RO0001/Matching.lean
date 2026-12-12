import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.SetTheory.Cardinal.Finite

/-! Section 4. Edges are stored with one arbitrary ordering of their two endpoints. -/
set_option autoImplicit false
namespace RO0001

abbrev Slot (q : ℕ) := Fin (q ^ 2 + 1)

namespace Edge

variable {X : Type}

def touches (e : X × X) (x : X) : Prop := x = e.1 ∨ x = e.2

def apart (e f : X × X) : Prop := ∀ x, touches e x → ¬ touches f x

def same (e f : X × X) : Prop := e = f ∨ e = f.swap

/-- Membership of z in the actual sum of the two endpoint sets. -/
def realizes {V : Type} [Add V] (P : X → Set V) (e : X × X) (z : V) : Prop :=
  ∃ a ∈ P e.1, ∃ b ∈ P e.2, a + b = z

theorem swap_realizes {V : Type} [AddCommGroup V] (P : X → Set V)
    (e : X × X) (z : V) (hz : realizes P e z) : realizes P e.swap z := by
  obtain ⟨a, ha, b, hb, h⟩ := hz
  exact ⟨b, hb, a, ha, (add_comm b a).trans h⟩

end Edge

/-- q times the subgroup size equals the real square root of the ambient size. -/
def price (q n N : ℕ) : Prop := (q : ℝ) * (n : ℝ) = Real.sqrt (N : ℝ)

theorem price_iff_square (q n N : ℕ) : price q n N ↔ (q * n) ^ 2 = N := by
  unfold price
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg N)
    (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg n)), eq_comm]
  norm_cast

/-- Slot indexing assigns exactly q²+1 pairwise vertex-disjoint graph edges to each d. -/
structure Matchings {X B : Type} {q : ℕ} (G : SimpleGraph X)
    (E : B → Slot q → X × X) : Prop where
  adjacent : ∀ d s, G.Adj (E d s).1 (E d s).2
  disjoint : ∀ d s t, s ≠ t → Edge.apart (E d s) (E d t)
  noRepeat : ∀ d d', d ≠ d' → ∀ s t, ¬ Edge.same (E d s) (E d' t)

/-- Theorem 4.1. V and all vertex subgroups precede both universal conclusions. -/
def Theorem41 : Prop :=
  ∀ q : ℕ, IsPrimePow q →
  ∀ (X B : Type) [Finite X] [Finite B] (G : SimpleGraph X)
    (E : B → Slot q → X × X), Matchings G E →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Finite V) (P : X → AddSubgroup V),
      (∀ x, price q (Nat.card ↥(P x)) (Nat.card V)) ∧
      ∀ d (z : V), ∃ s, Edge.realizes (fun x => ↑(P x)) (E d s) z

end RO0001
