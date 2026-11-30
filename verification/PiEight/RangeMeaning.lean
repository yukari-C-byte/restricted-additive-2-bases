import FixedCardinality

namespace Postage
open Finset

/-- Feasible initial segments have length at most the number of ordered pairs. -/
theorem range_witness_bound {A : Finset ℤ} {r : ℕ} (h : RO.J r ⊆ RO.ISum A A) :
    r+1 ≤ A.card^2 := by
  have hc := Finset.card_le_card h
  have hi := Finset.card_image_le (s := A ×ˢ A) (f := fun p : ℤ × ℤ => p.1+p.2)
  change (RO.ISum A A).card ≤ _ at hi
  have hm := hc.trans hi
  simp [RO.J,Int.card_Icc] at hm
  simpa [pow_two] using hm

/-- The bounded natural-number supremum is maximal among all ordinary witnesses. -/
theorem ordinary_le_range {k r : ℕ} {A : Finset ℤ} (hk : A.card = k)
    (hpos : ∀ a ∈ A, 0 ≤ a) (hr : RO.J r ⊆ RO.ISum A A) : r ≤ range k := by
  classical
  have hb := range_witness_bound hr
  rw [hk] at hb
  unfold range
  apply Finset.le_sup (f := id) (b := r)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),A,hk,hpos,hr⟩

#print axioms ordinary_le_range
end Postage
