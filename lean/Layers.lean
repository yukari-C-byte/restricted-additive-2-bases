import Model

namespace RO
open Finset

private theorem ps_union_left (s t r : Finset Point) :
    PSum (s∪t) r = PSum s r ∪ PSum t r := by
  ext z
  simp only [mem_PSum, mem_union]
  aesop

private theorem ps_union_right (s t r : Finset Point) :
    PSum r (s∪t) = PSum r s ∪ PSum r t := by
  ext z
  simp only [mem_PSum, mem_union]
  aesop

private theorem level_ps (s t : Finset ℤ) (i j : ℤ) :
    PSum (level s i) (level t j) = level (ISum s t) (i+j) := by
  ext ⟨x,y⟩
  simp only [mem_PSum,Prod.exists,mem_level,Prod.mk.injEq,mem_ISum]
  aesop

private theorem row_union (r s : Finset Point) (i : ℤ) :
    row (r∪s) i = row r i ∪ row s i := by ext; simp

private theorem row_level (s : Finset ℤ) (i j : ℤ) :
    row (level s i) j = if j=i then s else ∅ := by
  ext x
  by_cases h : j=i <;> simp [h]

/-- Exact five slices, including the mixed central slice for unequal rows. -/
theorem five_rows (u c w : Finset ℤ) :
    let R := PSum (assemble u c w) (assemble u c w)
    row R 0 = ISum u u ∧ row R 1 = ISum u c ∧
    row R 2 = ISum u w ∪ ISum c c ∧
    row R 3 = ISum c w ∧ row R 4 = ISum w w := by
  dsimp only
  simp [assemble,ps_union_left,ps_union_right,level_ps,row_union,row_level,
    sum_comm c u,sum_comm w u,sum_comm w c,union_assoc,union_left_comm,union_comm]

theorem optimal_outer_sizes {n : ℕ} {A : Finset Point} (h : Basis n A)
    (hm : A.card = planarMin n) : (row A 0).card = (row A 2).card := by
  classical
  have lb (b c : Finset ℤ) (hp : PairOK n b c) : planarMin n ≤ 2*b.card+c.card := by
    rw [reduction]
    exact Nat.find_min' _ ⟨b,c,hp,le_rfl⟩
  obtain ⟨hu,hw⟩ := outer_conditions h
  have u := lb _ _ hu
  have w := lb _ _ hw
  have sz := card_assemble (row A 0) (row A 1) (row A 2)
  rw [recover h.1] at sz
  omega

#print axioms five_rows
#print axioms optimal_outer_sizes
end RO
