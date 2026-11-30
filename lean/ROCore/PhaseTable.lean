import ROCore.Universal
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Data.Rat.Cast.Order

/-! Concrete roles, supports, graph and target-independent iid endpoint law. -/
namespace ROCore.PhaseTable
open Finset
open scoped BigOperators

/-- The redundant ordered blocks include every pair of oriented disjoint base edges.
There is no target parameter in the graph. -/
abbrev Block (R : Type*) := {p : (R × R) × (R × R) //
  p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2 ∧ p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧
  p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2}

abbrev Index (R : Type*) (k : ℕ) := Block R × Fin k

variable {R : Type*} [Fintype R] [DecidableEq R] [AddCommGroup R] {k : ℕ}
variable {Q : Index R k → ℕ} [∀ i, NeZero (Q i)]

abbrev Priv (Q : Index R k → ℕ) := (j : Index R k) → ZMod (Q j)
abbrev Full (Q : Index R k → ℕ) := R × Priv Q

def support (D : ∀ i, Finset (ZMod (Q i))) (r : R) (i : Index R k) : Finset (ZMod (Q i)) :=
  if r = i.1.val.1.2 then D i else if r = i.1.val.2.2 then (D i).image Neg.neg else univ

noncomputable def box (D : ∀ i, Finset (ZMod (Q i))) (r : R) : Finset (Priv Q) := by
  classical exact Fintype.piFinset (support D r)

theorem box_nonempty (D : ∀ i, Finset (ZMod (Q i))) (hD : ∀ i, (D i).Nonempty)
    (r : R) : (box D r).Nonempty := by
  classical
  have h (i : Index R k) : (support D r i).Nonempty := by
    unfold support
    split_ifs
    · exact hD i
    · exact (hD i).image _
    · exact univ_nonempty
  exact ⟨fun i => (h i).choose, Fintype.mem_piFinset.mpr fun i => (h i).choose_spec⟩

/-- Choose the base uniformly, then choose uniformly from its private
coordinate box. This gives equal weight to every actual clone of a base. -/
noncomputable def mass (D : ∀ i, Finset (ZMod (Q i))) (x : Full Q) : ℚ := by
  classical exact if x.2 ∈ box D x.1 then (Fintype.card R : ℚ)⁻¹ * ((box D x.1).card : ℚ)⁻¹ else 0

theorem mass_nonneg (D : ∀ i, Finset (ZMod (Q i))) (x : Full Q) : 0 ≤ mass D x := by
  classical
  unfold mass
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))
  · exact le_rfl

theorem mass_sum_one (D : ∀ i, Finset (ZMod (Q i))) (hD : ∀ i, (D i).Nonempty) :
    ∑ x : Full Q, mass D x = 1 := by
  classical
  have hr : (Fintype.card R : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hx (r : R) : ∑ v : Priv Q, mass D (r,v) = (Fintype.card R : ℚ)⁻¹ := by
    have hb : ((box D r).card : ℚ) ≠ 0 := by exact_mod_cast (box_nonempty D hD r).card_pos.ne'
    simp [mass,Finset.sum_ite_mem, nsmul_eq_mul, mul_left_comm, hb]
    exact mul_inv_cancel₀ hb
  rw [Fintype.sum_prod_type]
  simp [hx, nsmul_eq_mul, hr]

def Mask (D : ∀ i, Finset (ZMod (Q i))) (i : Index R k) (u v : ZMod (Q i)) : Prop :=
  ∃ d ∈ D i, ∃ e ∈ D i, u-v = -(d+e)

def Kills (D : ∀ i, Finset (ZMod (Q i))) (P : Block R) (x y : Full Q) : Prop :=
  x.1 = P.val.1.1 ∧ y.1 = P.val.2.1 ∧ ∀ j : Fin k, Mask D (P,j) (x.2 (P,j)) (y.2 (P,j))

def Adj (D : ∀ i, Finset (ZMod (Q i))) (x y : Full Q) : Prop :=
  x.1 ≠ y.1 ∧ (∀ P, ¬ Kills D P x y) ∧ ∀ P, ¬ Kills D P y x

theorem adj_symm (D : ∀ i, Finset (ZMod (Q i))) {x y : Full Q} (h : Adj D x y) : Adj D y x :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

/-- Membership tests the actual complementary phase vector in its legal box. -/
def Select (D : ∀ i, Finset (ZMod (Q i))) (rank : R ↪ ℕ) (t x : Full Q) : Prop :=
  rank x.1 < rank (t.1-x.1) ∧ (t.2-x.2) ∈ box D (t.1-x.1)

private theorem makes_block (rank : R ↪ ℕ) {s x y : R} (hn : x ≠ y)
    (hx : rank x < rank (s-x)) (hy : rank y < rank (s-y)) :
    ∃ P : Block R, P.val = ((x,s-x),(y,s-y)) := by
  refine ⟨⟨_, ?_⟩,rfl⟩
  change x ≠ s-x ∧ y ≠ s-y ∧ x ≠ y ∧ x ≠ s-y ∧ s-x ≠ y ∧ s-x ≠ s-y
  have hx' : x ≠ s-y := by
    intro h
    have h' : s-x=y := by rw [h]; abel
    rw [h'] at hx
    rw [← h] at hy
    omega
  exact ⟨fun h => hx.ne (congrArg rank h),fun h => hy.ne (congrArg rank h),hn,hx',
    fun h => hx' (by rw [← h]; abel),fun h => hn (sub_right_injective h)⟩

theorem selected_independent (D : ∀ i, Finset (ZMod (Q i))) (rank : R ↪ ℕ)
    {t x y : Full Q} (hx : Select D rank t x) (hy : Select D rank t y) : ¬ Adj D x y := by
  classical
  intro edge
  obtain ⟨P,hP⟩ := makes_block rank edge.1 hx.1 hy.1
  apply edge.2.1 P
  refine ⟨by simp [hP],by simp [hP], ?_⟩
  intro j
  have h1 := Fintype.mem_piFinset.mp hx.2 (P,j)
  have h2 := Fintype.mem_piFinset.mp hy.2 (P,j)
  have hne : t.1-y.1 ≠ t.1-x.1 := fun he => edge.1 (sub_right_injective he).symm
  change (t.2 (P,j)-x.2 (P,j)) ∈ support D (t.1-x.1) (P,j) at h1
  change (t.2 (P,j)-y.2 (P,j)) ∈ support D (t.1-y.1) (P,j) at h2
  simp [support,hP] at h1
  simp [support,hP,hne] at h2
  obtain ⟨v,hv,he⟩ := h2
  exact ⟨_,h1,v,hv,by rw [neg_eq_iff_eq_neg.mp he]; abel⟩

theorem retained_pair_hits (D : ∀ i, Finset (ZMod (Q i))) (rank : R ↪ ℕ)
    {x y : Full Q} (hx : x.2 ∈ box D x.1) (hy : y.2 ∈ box D y.1) (he : Adj D x y) :
    Select D rank (x+y) x ∨ Select D rank (x+y) y := by
  have hn : rank x.1 ≠ rank y.1 := fun h => he.1 (rank.injective h)
  rcases lt_or_gt_of_ne hn with h | h
  · left
    simpa [Select] using And.intro h hy
  · right
    simpa [Select] using And.intro h hx

#print axioms mass_sum_one
#print axioms selected_independent
#print axioms retained_pair_hits

end ROCore.PhaseTable
