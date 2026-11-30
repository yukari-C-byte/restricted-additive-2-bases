import Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ROCore

open RO Finset
open scoped BigOperators

variable {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]

private def addr (p : ℤ × ℤ) := p.1+p.2

private theorem addr_maps {n : ℕ} {b c : Finset ℤ} (h : ISum b c = J (2*n)) :
    ∀ p ∈ b ×ˢ c, addr p ∈ J (2*n) := by
  intro p hp
  rw [← h]
  exact mem_image_of_mem _ hp

/-- The mixed discrete convolution charges at least one copy of each test weight. -/
theorem mixed_test_sum {n : ℕ} {b c : Finset ℤ} (h : PairOK n b c)
    (f : ℤ → R) (hf : ∀ z ∈ J (2*n), 0 ≤ f z) :
    ∑ z ∈ J (2*n), f z ≤ ∑ p ∈ b ×ˢ c, f (p.1+p.2) := by
  change _ ≤ ∑ p ∈ b ×ˢ c, f (addr p)
  rw [← sum_fiberwise_of_maps_to' (addr_maps h.2.2.2) f]
  apply sum_le_sum
  intro z hz
  obtain ⟨a,ha,d,hd,e⟩ := mem_ISum.mp (h.2.2.2.symm ▸ hz)
  have hp : (a,d) ∈ (b ×ˢ c).filter (fun p => addr p = z) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ha,hd⟩,e⟩
  exact single_le_sum (f := fun _ => f z) (fun _ _ => hf z hz) hp

/-- For self-sums, a diagonal pair provides the second copy via the separate diagonal sum.
For any other representation the swapped ordered pair provides a distinct second copy. -/
theorem self_test_sum {n : ℕ} {b c : Finset ℤ} (h : PairOK n b c)
    (f : ℤ → R) (hf : ∀ z ∈ J (2*n), 0 ≤ f z) :
    (∑ z ∈ J (2*n), f z) + (∑ z ∈ J (2*n), f z) ≤
      (∑ p ∈ b ×ˢ b, f (p.1+p.2)) + ∑ a ∈ b, f (a+a) := by
  have di : ∀ a ∈ b, a+a ∈ J (2*n) := fun a ha =>
    addr_maps h.2.2.1 (a,a) (mem_product.mpr ⟨ha,ha⟩)
  change _ ≤ (∑ p ∈ b ×ˢ b, f (addr p)) + _
  rw [← sum_fiberwise_of_maps_to' (addr_maps h.2.2.1) f, ← sum_fiberwise_of_maps_to' di f,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  obtain ⟨a,ha,d,hd,e⟩ := mem_ISum.mp (h.2.2.1.symm ▸ hz)
  let s := (b ×ˢ b).filter (fun p => addr p = z)
  let t := b.filter (fun a => a+a=z)
  have hp : (a,d) ∈ s := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hd⟩,e⟩
  have pos := hf z hz
  change f z + f z ≤ (∑ _ ∈ s, f z) + ∑ _ ∈ t, f z
  by_cases he : a = d
  · subst d
    have hm : a ∈ t := mem_filter.mpr ⟨ha,e⟩
    exact add_le_add (single_le_sum (f := fun _ => f z) (fun _ _ => pos) hp)
      (single_le_sum (f := fun _ => f z) (fun _ _ => pos) hm)
  · have hq : (d,a) ∈ s := mem_filter.mpr ⟨mem_product.mpr ⟨hd,ha⟩,(add_comm ..).trans e⟩
    have ne : (a,d) ≠ (d,a) := fun eq => he (Prod.mk.inj eq).1
    exact (add_le_sum (f := fun _ => f z) (fun _ _ => pos) hp hq ne).trans
      (le_add_of_nonneg_right (sum_nonneg (fun _ _ => pos)))

/-- The diagonal remainder contains at most one test value per outer-row site. -/
theorem diagonal_test_bound {n : ℕ} {b c : Finset ℤ} (h : PairOK n b c)
    (f : ℤ → R) {M : R} (bound : ∀ z ∈ J (2*n), f z ≤ M) :
    ∑ a ∈ b, f (a+a) ≤ b.card • M := by
  calc
    _ ≤ ∑ _ ∈ b, M := sum_le_sum (fun a ha =>
      bound _ (addr_maps h.2.2.1 (a,a) (mem_product.mpr ⟨ha,ha⟩)))
    _ = _ := sum_const M

#print axioms mixed_test_sum
#print axioms self_test_sum
#print axioms diagonal_test_bound

end ROCore
