import Model
import Mathlib.Data.Nat.Sqrt

namespace ROCore

open RO Finset

private def digits (n s : ℕ) : Finset ℤ :=
  ((range (min s (n+1))).image fun i : ℕ => (i : ℤ)) ∪
  ((range (n/s+1)).image fun i => ((i*s : ℕ) : ℤ))

private theorem digits_sub {n s : ℕ} (hs : 0 < s) : digits n s ⊆ J n := by
  intro x hx
  rcases mem_union.mp hx with low | high
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp low
    have h := mem_range.mp hi
    apply mem_Icc.mpr
    omega
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp high
    have h := mem_range.mp hi
    have hi' : i*s ≤ n := (Nat.le_div_iff_mul_le hs).mp (by omega)
    apply mem_Icc.mpr
    omega

private theorem digits_cover {n s : ℕ} (hs : 0 < s) {x : ℤ} (hx : x ∈ J n) :
    x ∈ ISum (digits n s) (digits n s) := by
  obtain ⟨hx0,hxn⟩ := mem_Icc.mp hx
  let k := x.toNat
  have hk : k ≤ n := by dsimp [k]; omega
  have hq : k/s ≤ n/s := Nat.div_le_div_right hk
  have hr := Nat.mod_lt k hs
  have hr' := Nat.mod_le k s
  refine mem_ISum.mpr ⟨_,mem_union_left _ (mem_image_of_mem _ (mem_range.mpr
    (show k%s < min s (n+1) by omega))),_,
    mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (show k/s < n/s+1 by omega))),?_⟩
  have e := Nat.mod_add_div k s
  rw [Nat.mul_comm (k/s) s]
  rw [← Nat.cast_add, e]
  exact Int.toNat_of_nonneg hx0

/-- A symmetric digit construction works also for half-width zero. -/
theorem small_pair (n : ℕ) : ∃ b : Finset ℤ, PairOK n b b ∧ b.card ≤ 4*(n.sqrt+1) := by
  let s := n.sqrt+1
  have hs : 0 < s := Nat.succ_pos _
  let d := digits n s
  let r := d.image (fun x => (n : ℤ)-x)
  let b := d ∪ r
  have hd : d ⊆ J n := digits_sub hs
  have hb : b ⊆ J n := by
    intro x hx
    rcases mem_union.mp hx with low | high
    · exact hd low
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp high
      obtain ⟨h0,h1⟩ := mem_Icc.mp (hd hi)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  have full : ISum b b = J (2*n) := by
    apply Subset.antisymm (sum_subset hb hb)
    intro x hx
    obtain ⟨h0,h1⟩ := mem_Icc.mp hx
    push_cast at h1
    by_cases low : x ≤ (n:ℤ)
    · obtain ⟨a,ha,c,hc,e⟩ := mem_ISum.mp (digits_cover hs (mem_Icc.mpr ⟨h0,low⟩ : x ∈ J n))
      exact mem_ISum.mpr ⟨a,mem_union_left _ ha,c,mem_union_left _ hc,e⟩
    · have hm : 2*(n:ℤ)-x ∈ J n := mem_Icc.mpr ⟨by omega,by omega⟩
      obtain ⟨a,ha,c,hc,e⟩ := mem_ISum.mp (digits_cover hs hm)
      exact mem_ISum.mpr ⟨_,mem_union_right _ (mem_image_of_mem _ ha),
        _,mem_union_right _ (mem_image_of_mem _ hc),by omega⟩
  have hdcard : d.card ≤ min s (n+1) + (n/s+1) := by
    apply (card_union_le ..).trans
    apply Nat.add_le_add <;> exact (card_image_le.trans (le_of_eq (card_range _)))
  have hrcard : r.card ≤ d.card := card_image_le
  have hdiv : n/s < s := (Nat.div_lt_iff_lt_mul hs).mpr (Nat.sqrt_lt.mp (Nat.lt_succ_self _))
  have hmin := min_le_left s (n+1)
  have hc : b.card ≤ d.card + r.card := card_union_le ..
  exact ⟨b,⟨hb,hb,full,full⟩,by change b.card ≤ 4*s; omega⟩

/-- Append a row of the second physical interval at the right endpoint of the first. -/
def appendRow (n : ℕ) (b u : Finset ℤ) : Finset ℤ := b ∪ u.image (fun t => (n:ℤ)+t)

theorem appendRow_card (n : ℕ) (b u : Finset ℤ) :
    (appendRow n b u).card ≤ b.card + u.card :=
  (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

private theorem append_sub {n m : ℕ} {b u : Finset ℤ} (hb : b ⊆ J n) (hu : u ⊆ J m) :
    appendRow n b u ⊆ J (n+m) := by
  intro x hx
  rcases mem_union.mp hx with low | high
  · obtain ⟨h0,h1⟩ := mem_Icc.mp (hb low)
    apply mem_Icc.mpr
    push_cast
    exact ⟨h0,by omega⟩
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp high
    obtain ⟨h0,h1⟩ := mem_Icc.mp (hu ht)
    apply mem_Icc.mpr
    push_cast
    exact ⟨by omega,by omega⟩

private theorem append_cover {n m : ℕ} {b c u v : Finset ℤ}
    (hs : ISum b c = J (2*n)) (ht : ISum u v = J (2*m)) :
    J (2*(n+m)) ⊆ ISum (appendRow n b u) (appendRow n c v) := by
  intro x hx
  obtain ⟨h0,h1⟩ := mem_Icc.mp hx
  push_cast at h1
  by_cases low : x ≤ 2*(n:ℤ)
  · have hm : x ∈ J (2*n) := mem_Icc.mpr ⟨h0,by exact_mod_cast low⟩
    obtain ⟨a,ha,z,hz,e⟩ := mem_ISum.mp (hs.symm ▸ hm)
    exact mem_ISum.mpr ⟨_,mem_union_left _ ha,_,mem_union_left _ hz,e⟩
  · have hm : x-2*(n:ℤ) ∈ J (2*m) := by
      apply mem_Icc.mpr
      push_cast
      exact ⟨by omega,by omega⟩
    obtain ⟨a,ha,z,hz,e⟩ := mem_ISum.mp (ht.symm ▸ hm)
    exact mem_ISum.mpr ⟨_,mem_union_right _ (mem_image_of_mem _ ha),
      _,mem_union_right _ (mem_image_of_mem _ hz),by omega⟩

theorem append_pair {n m : ℕ} {b c u v : Finset ℤ} (hp : PairOK n b c) (hq : PairOK m u v) :
    PairOK (n+m) (appendRow n b u) (appendRow n c v) := by
  have hb := append_sub hp.1 hq.1
  have hc := append_sub hp.2.1 hq.2.1
  exact ⟨hb,hc,Subset.antisymm (sum_subset hb hb) (append_cover hp.2.2.1 hq.2.2.1),
    Subset.antisymm (sum_subset hb hc) (append_cover hp.2.2.2 hq.2.2.2)⟩

/-- Every residual integer width d is admissible, at most 4*(sqrt d+1) extra sites per row. -/
theorem fill_remainder {n : ℕ} {b c : Finset ℤ} (hp : PairOK n b c) (d : ℕ) :
    ∃ u v, PairOK (n+d) u v ∧ u.card ≤ b.card + 4*(d.sqrt+1) ∧ v.card ≤ c.card + 4*(d.sqrt+1) := by
  obtain ⟨a,ha,hsize⟩ := small_pair d
  exact ⟨_,_,append_pair hp ha,(appendRow_card ..).trans (Nat.add_le_add_left hsize _),
    (appendRow_card ..).trans (Nat.add_le_add_left hsize _)⟩

#print axioms small_pair
#print axioms append_pair
#print axioms fill_remainder

end ROCore
