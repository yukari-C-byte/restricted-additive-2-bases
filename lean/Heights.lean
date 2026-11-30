import Layers

namespace RO.Height
open Finset

def BasisH (n h : ℕ) (A : Finset Point) : Prop :=
  A ⊆ J n ×ˢ J h ∧ PSum A A = J (2*n) ×ˢ J (2*h)

private theorem sum_in_box {A : Finset Point} {n h : ℕ} (hs : A ⊆ J n ×ˢ J h) :
    PSum A A ⊆ J (2*n) ×ˢ J (2*h) := by
  rintro ⟨x,y⟩ hp
  obtain ⟨⟨a,i⟩,ha,⟨b,j⟩,hb,he⟩ := mem_PSum.mp hp
  cases he
  obtain ⟨ha,hi⟩ := mem_product.mp (hs ha)
  obtain ⟨hb,hj⟩ := mem_product.mp (hs hb)
  simp only [J, mem_Icc, mem_product, Nat.cast_mul, Nat.cast_ofNat] at *
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

private theorem slice_full {n h : ℕ} {A : Finset Point} (ok : BasisH n h A)
    (j : ℤ) (hj : j ∈ J (2*h)) : row (PSum A A) j = J (2*n) := by
  ext x
  rw [mem_row, ok.2, mem_product]
  simp [hj]

private theorem row_sub {A : Finset Point} {n h : ℕ} (hs : A ⊆ J n ×ˢ J h) (i : ℤ) :
    row A i ⊆ J n := fun _ hx => (mem_product.mp (hs (mem_row.mp hx))).1

private theorem level_disj (s t : Finset ℤ) (i j : ℤ) (h : i ≠ j) :
    Disjoint (level s i) (level t j) := by
  rw [Finset.disjoint_left]
  rintro ⟨x,y⟩ hs ht
  exact h ((mem_level.mp hs).2.symm.trans (mem_level.mp ht).2)

private theorem lift_sum {A : Finset Point} {s t : Finset ℤ} {i j x : ℤ}
    (hi : level s i ⊆ A) (hj : level t j ⊆ A) (hx : x ∈ ISum s t) :
    (x,i+j) ∈ PSum A A := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_ISum.mp hx
  exact mem_PSum.mpr ⟨(a,i),hi (mem_level.mpr ⟨ha,rfl⟩),(b,j),hj (mem_level.mpr ⟨hb,rfl⟩),rfl⟩

private theorem decompose {n h : ℕ} {A : Finset Point} (ok : BasisH n h A)
    {x : ℤ} (hx : x ∈ J (2*n)) (y : ℤ) (hy : y ∈ J (2*h)) :
    ∃ i j : ℤ, (0 ≤ i ∧ i ≤ h) ∧ (0 ≤ j ∧ j ≤ h) ∧ i+j=y ∧ x ∈ ISum (row A i) (row A j) := by
  have hm : (x,y) ∈ PSum A A := ok.2.symm ▸ mem_product.mpr ⟨hx,hy⟩
  obtain ⟨⟨a,i⟩,ha,⟨b,j⟩,hb,he⟩ := mem_PSum.mp hm
  obtain ⟨eqx,eqy⟩ := Prod.mk.inj he
  exact ⟨i,j,mem_Icc.mp (mem_product.mp (ok.1 ha)).2,mem_Icc.mp (mem_product.mp (ok.1 hb)).2,
    eqy,mem_ISum.mpr ⟨a,mem_row.mpr ha,b,mem_row.mpr hb,eqx⟩⟩

def rows1 (b c : Finset ℤ) : Finset Point :=
  level b 0 ∪ level c 1

private theorem recover1 {A : Finset Point} {n : ℕ} (hs : A ⊆ J n ×ˢ J 1) :
    rows1 (row A 0) (row A 1) = A := by
  ext ⟨x,y⟩
  simp only [rows1, mem_union, mem_level, mem_row]
  constructor
  · rintro hh
    rcases hh with (⟨hp,rfl⟩|⟨hp,rfl⟩) <;> exact hp
  · intro hp
    obtain ⟨hy0,hy1⟩ := mem_Icc.mp (mem_product.mp (hs hp)).2
    change y ≤ 1 at hy1
    interval_cases y <;> simp_all

private theorem size1 (b c : Finset ℤ) :
    (rows1 b c).card = b.card+c.card := by
  unfold rows1
  rw [card_union_of_disjoint (level_disj b c 0 1 (by decide))]
  simp [level]

private theorem box1 {n : ℕ} (b c : Finset ℤ) (hb : b ⊆ J n) (hc : c ⊆ J n) :
    rows1 b c ⊆ J n ×ˢ J 1 := by
  rintro ⟨x,y⟩ hp
  simp only [rows1, mem_union, mem_level] at hp
  rcases hp with (⟨hm,rfl⟩|⟨hm,rfl⟩)
  · exact mem_product.mpr ⟨hb hm,by dsimp [J]; decide⟩
  · exact mem_product.mpr ⟨hc hm,by dsimp [J]; decide⟩

theorem copy1 {n : ℕ} {b : Finset ℤ} (hb : b ⊆ J n) (bb : ISum b b = J (2*n)) :
    BasisH n 1 (rows1 b b) := by
  have hs := box1 b b hb hb
  refine ⟨hs,Subset.antisymm (sum_in_box hs) ?_⟩
  rintro ⟨x,y⟩ hm
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  obtain ⟨hy0,hy1⟩ := mem_Icc.mp hy
  change y ≤ 2 at hy1
  have hbb : x ∈ ISum b b := bb.symm ▸ hx
  have l0 : level b 0 ⊆ rows1 b b := by
    intro p hm
    simp only [rows1,mem_union]
    tauto
  have l1 : level b 1 ⊆ rows1 b b := by
    intro p hm
    simp only [rows1,mem_union]
    tauto
  interval_cases y
  · exact lift_sum l0 l0 hbb
  · exact lift_sum l0 l1 hbb
  · exact lift_sum l1 l1 hbb

theorem edges1 {n : ℕ} {A : Finset Point} (ok : BasisH n 1 A) :
    ISum (row A 0) (row A 0) = J (2*n) ∧ ISum (row A 1) (row A 1) = J (2*n) := by
  have s0 : ISum (row A 0) (row A 0) = J (2*n) := by
    apply Subset.antisymm
    · exact sum_subset (row_sub ok.1 _) (row_sub ok.1 _)
    · intro x hx
      obtain ⟨i,j,hi,hj,he,hm⟩ := decompose ok hx 0 (by dsimp [J]; decide)
      change 0 ≤ i ∧ i ≤ 1 at hi
      change 0 ≤ j ∧ j ≤ 1 at hj
      have alt : (i=0 ∧ j=0) := by omega
      rcases alt with ⟨rfl,rfl⟩
      · exact hm
  have s2 : ISum (row A 1) (row A 1) = J (2*n) := by
    apply Subset.antisymm
    · exact sum_subset (row_sub ok.1 _) (row_sub ok.1 _)
    · intro x hx
      obtain ⟨i,j,hi,hj,he,hm⟩ := decompose ok hx 2 (by dsimp [J]; decide)
      change 0 ≤ i ∧ i ≤ 1 at hi
      change 0 ≤ j ∧ j ≤ 1 at hj
      have alt : (i=1 ∧ j=1) := by omega
      rcases alt with ⟨rfl,rfl⟩
      · exact hm
  exact ⟨s0,s2⟩

def rows3 (b c d e : Finset ℤ) : Finset Point :=
  level b 0 ∪ level c 1 ∪ level d 2 ∪ level e 3

private theorem recover3 {A : Finset Point} {n : ℕ} (hs : A ⊆ J n ×ˢ J 3) :
    rows3 (row A 0) (row A 1) (row A 2) (row A 3) = A := by
  ext ⟨x,y⟩
  simp only [rows3, mem_union, mem_level, mem_row]
  constructor
  · rintro hh
    rcases hh with (((⟨hp,rfl⟩|⟨hp,rfl⟩)|⟨hp,rfl⟩)|⟨hp,rfl⟩) <;> exact hp
  · intro hp
    obtain ⟨hy0,hy1⟩ := mem_Icc.mp (mem_product.mp (hs hp)).2
    change y ≤ 3 at hy1
    interval_cases y <;> simp_all

private theorem size3 (b c d e : Finset ℤ) :
    (rows3 b c d e).card = b.card+c.card+d.card+e.card := by
  unfold rows3
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨level_disj b e 0 3 (by decide),level_disj c e 1 3 (by decide)⟩,level_disj d e 2 3 (by decide)⟩)]
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨level_disj b d 0 2 (by decide),level_disj c d 1 2 (by decide)⟩)]
  rw [card_union_of_disjoint (level_disj b c 0 1 (by decide))]
  simp [level]

private theorem box3 {n : ℕ} (b c d e : Finset ℤ) (hb : b ⊆ J n) (hc : c ⊆ J n) (hd : d ⊆ J n) (he : e ⊆ J n) :
    rows3 b c d e ⊆ J n ×ˢ J 3 := by
  rintro ⟨x,y⟩ hp
  simp only [rows3, mem_union, mem_level] at hp
  rcases hp with (((⟨hm,rfl⟩|⟨hm,rfl⟩)|⟨hm,rfl⟩)|⟨hm,rfl⟩)
  · exact mem_product.mpr ⟨hb hm,by dsimp [J]; decide⟩
  · exact mem_product.mpr ⟨hc hm,by dsimp [J]; decide⟩
  · exact mem_product.mpr ⟨hd hm,by dsimp [J]; decide⟩
  · exact mem_product.mpr ⟨he hm,by dsimp [J]; decide⟩

theorem copy3 {n : ℕ} {b c : Finset ℤ} (hp : PairOK n b c) :
    BasisH n 3 (rows3 b c c b) := by
  have hs := box3 b c c b hp.1 hp.2.1 hp.2.1 hp.1
  refine ⟨hs,Subset.antisymm (sum_in_box hs) ?_⟩
  rintro ⟨x,y⟩ hm
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  obtain ⟨hy0,hy1⟩ := mem_Icc.mp hy
  change y ≤ 6 at hy1
  have bb := hp.2.2.1
  have bc := hp.2.2.2
  have hbb : x ∈ ISum b b := bb.symm ▸ hx
  have hbc : x ∈ ISum b c := bc.symm ▸ hx
  have l0 : level b 0 ⊆ rows3 b c c b := by
    intro p hm
    simp only [rows3,mem_union]
    tauto
  have l1 : level c 1 ⊆ rows3 b c c b := by
    intro p hm
    simp only [rows3,mem_union]
    tauto
  have l2 : level c 2 ⊆ rows3 b c c b := by
    intro p hm
    simp only [rows3,mem_union]
    tauto
  have l3 : level b 3 ⊆ rows3 b c c b := by
    intro p hm
    simp only [rows3,mem_union]
    tauto
  interval_cases y
  · exact lift_sum l0 l0 hbb
  · exact lift_sum l0 l1 hbc
  · exact lift_sum l0 l2 hbc
  · exact lift_sum l0 l3 hbb
  · exact lift_sum l3 l1 hbc
  · exact lift_sum l3 l2 hbc
  · exact lift_sum l3 l3 hbb

theorem edges3 {n : ℕ} {A : Finset Point} (ok : BasisH n 3 A) :
    PairOK n (row A 0) (row A 1) ∧ PairOK n (row A 3) (row A 2) := by
  have s0 : ISum (row A 0) (row A 0) = J (2*n) := by
    apply Subset.antisymm
    · exact sum_subset (row_sub ok.1 _) (row_sub ok.1 _)
    · intro x hx
      obtain ⟨i,j,hi,hj,he,hm⟩ := decompose ok hx 0 (by dsimp [J]; decide)
      change 0 ≤ i ∧ i ≤ 3 at hi
      change 0 ≤ j ∧ j ≤ 3 at hj
      have alt : (i=0 ∧ j=0) := by omega
      rcases alt with ⟨rfl,rfl⟩
      · exact hm
  have s1 : ISum (row A 0) (row A 1) = J (2*n) := by
    apply Subset.antisymm
    · exact sum_subset (row_sub ok.1 _) (row_sub ok.1 _)
    · intro x hx
      obtain ⟨i,j,hi,hj,he,hm⟩ := decompose ok hx 1 (by dsimp [J]; decide)
      change 0 ≤ i ∧ i ≤ 3 at hi
      change 0 ≤ j ∧ j ≤ 3 at hj
      have alt : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by omega
      rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hm
      · rw [sum_comm] at hm
        exact hm
  have s5 : ISum (row A 3) (row A 2) = J (2*n) := by
    apply Subset.antisymm
    · exact sum_subset (row_sub ok.1 _) (row_sub ok.1 _)
    · intro x hx
      obtain ⟨i,j,hi,hj,he,hm⟩ := decompose ok hx 5 (by dsimp [J]; decide)
      change 0 ≤ i ∧ i ≤ 3 at hi
      change 0 ≤ j ∧ j ≤ 3 at hj
      have alt : (i=3 ∧ j=2) ∨ (i=2 ∧ j=3) := by omega
      rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hm
      · rw [sum_comm] at hm
        exact hm
  have s6 : ISum (row A 3) (row A 3) = J (2*n) := by
    apply Subset.antisymm
    · exact sum_subset (row_sub ok.1 _) (row_sub ok.1 _)
    · intro x hx
      obtain ⟨i,j,hi,hj,he,hm⟩ := decompose ok hx 6 (by dsimp [J]; decide)
      change 0 ≤ i ∧ i ≤ 3 at hi
      change 0 ≤ j ∧ j ≤ 3 at hj
      have alt : (i=3 ∧ j=3) := by omega
      rcases alt with ⟨rfl,rfl⟩
      · exact hm
  exact ⟨⟨row_sub ok.1 _,row_sub ok.1 _,s0,s1⟩,
    ⟨row_sub ok.1 _,row_sub ok.1 _,s6,s5⟩⟩

def rows4 (b c d e f : Finset ℤ) : Finset Point :=
  level b 0 ∪ level c 1 ∪ level d 2 ∪ level e 3 ∪ level f 4

private theorem recover4 {A : Finset Point} {n : ℕ} (hs : A ⊆ J n ×ˢ J 4) :
    rows4 (row A 0) (row A 1) (row A 2) (row A 3) (row A 4) = A := by
  ext ⟨x,y⟩
  simp only [rows4, mem_union, mem_level, mem_row]
  constructor
  · rintro hh
    rcases hh with ((((⟨hp,rfl⟩|⟨hp,rfl⟩)|⟨hp,rfl⟩)|⟨hp,rfl⟩)|⟨hp,rfl⟩) <;> exact hp
  · intro hp
    obtain ⟨hy0,hy1⟩ := mem_Icc.mp (mem_product.mp (hs hp)).2
    change y ≤ 4 at hy1
    interval_cases y <;> simp_all

private theorem size4 (b c d e f : Finset ℤ) :
    (rows4 b c d e f).card = b.card+c.card+d.card+e.card+f.card := by
  unfold rows4
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨level_disj b f 0 4 (by decide),level_disj c f 1 4 (by decide)⟩,level_disj d f 2 4 (by decide)⟩,level_disj e f 3 4 (by decide)⟩)]
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨level_disj b e 0 3 (by decide),level_disj c e 1 3 (by decide)⟩,level_disj d e 2 3 (by decide)⟩)]
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨level_disj b d 0 2 (by decide),level_disj c d 1 2 (by decide)⟩)]
  rw [card_union_of_disjoint (level_disj b c 0 1 (by decide))]
  simp [level]

private theorem box4 {n : ℕ} (b c d e f : Finset ℤ) (hb : b ⊆ J n) (hc : c ⊆ J n) (hd : d ⊆ J n) (he : e ⊆ J n) (hf : f ⊆ J n) :
    rows4 b c d e f ⊆ J n ×ˢ J 4 := by
  rintro ⟨x,y⟩ hp
  simp only [rows4, mem_union, mem_level] at hp
  rcases hp with ((((⟨hm,rfl⟩|⟨hm,rfl⟩)|⟨hm,rfl⟩)|⟨hm,rfl⟩)|⟨hm,rfl⟩)
  · exact mem_product.mpr ⟨hb hm,by dsimp [J]; decide⟩
  · exact mem_product.mpr ⟨hc hm,by dsimp [J]; decide⟩
  · exact mem_product.mpr ⟨hd hm,by dsimp [J]; decide⟩
  · exact mem_product.mpr ⟨he hm,by dsimp [J]; decide⟩
  · exact mem_product.mpr ⟨hf hm,by dsimp [J]; decide⟩

theorem copy4 {n : ℕ} {b c d : Finset ℤ} (hp : PairOK n b c)
    (hd : d ⊆ J n) (fill : ISum b d ∪ ISum c c = J (2*n)) :
    BasisH n 4 (rows4 b c d c b) := by
  have hs := box4 b c d c b hp.1 hp.2.1 hd hp.2.1 hp.1
  refine ⟨hs,Subset.antisymm (sum_in_box hs) ?_⟩
  rintro ⟨x,y⟩ hm
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  obtain ⟨hy0,hy1⟩ := mem_Icc.mp hy
  change y ≤ 8 at hy1
  have bb := hp.2.2.1
  have bc := hp.2.2.2
  have hbb : x ∈ ISum b b := bb.symm ▸ hx
  have hbc : x ∈ ISum b c := bc.symm ▸ hx
  have hfill := mem_union.mp (fill.symm ▸ hx : x ∈ ISum b d ∪ ISum c c)
  have l0 : level b 0 ⊆ rows4 b c d c b := by
    intro p hm
    simp only [rows4,mem_union]
    tauto
  have l1 : level c 1 ⊆ rows4 b c d c b := by
    intro p hm
    simp only [rows4,mem_union]
    tauto
  have l2 : level d 2 ⊆ rows4 b c d c b := by
    intro p hm
    simp only [rows4,mem_union]
    tauto
  have l3 : level c 3 ⊆ rows4 b c d c b := by
    intro p hm
    simp only [rows4,mem_union]
    tauto
  have l4 : level b 4 ⊆ rows4 b c d c b := by
    intro p hm
    simp only [rows4,mem_union]
    tauto
  interval_cases y
  · exact lift_sum l0 l0 hbb
  · exact lift_sum l0 l1 hbc
  · rcases hfill with hm|hm
    · exact lift_sum l0 l2 hm
    · exact lift_sum l1 l1 hm
  · exact lift_sum l0 l3 hbc
  · exact lift_sum l0 l4 hbb
  · exact lift_sum l4 l1 hbc
  · rcases hfill with hm|hm
    · exact lift_sum l4 l2 hm
    · exact lift_sum l3 l3 hm
  · exact lift_sum l4 l3 hbc
  · exact lift_sum l4 l4 hbb

theorem edges4 {n : ℕ} {A : Finset Point} (ok : BasisH n 4 A) :
    PairOK n (row A 0) (row A 1) ∧ PairOK n (row A 4) (row A 3) ∧
    (ISum (row A 0) (row A 2) ∪ ISum (row A 1) (row A 1) = J (2*n)) ∧
    (ISum (row A 4) (row A 2) ∪ ISum (row A 3) (row A 3) = J (2*n)) := by
  have s0 : ISum (row A 0) (row A 0) = J (2*n) := by
    apply Subset.antisymm
    · exact sum_subset (row_sub ok.1 _) (row_sub ok.1 _)
    · intro x hx
      obtain ⟨i,j,hi,hj,he,hm⟩ := decompose ok hx 0 (by dsimp [J]; decide)
      change 0 ≤ i ∧ i ≤ 4 at hi
      change 0 ≤ j ∧ j ≤ 4 at hj
      have alt : (i=0 ∧ j=0) := by omega
      rcases alt with ⟨rfl,rfl⟩
      · exact hm
  have s1 : ISum (row A 0) (row A 1) = J (2*n) := by
    apply Subset.antisymm
    · exact sum_subset (row_sub ok.1 _) (row_sub ok.1 _)
    · intro x hx
      obtain ⟨i,j,hi,hj,he,hm⟩ := decompose ok hx 1 (by dsimp [J]; decide)
      change 0 ≤ i ∧ i ≤ 4 at hi
      change 0 ≤ j ∧ j ≤ 4 at hj
      have alt : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by omega
      rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hm
      · rw [sum_comm] at hm
        exact hm
  have s2 : ISum (row A 0) (row A 2) ∪ ISum (row A 1) (row A 1) = J (2*n) := by
    apply Subset.antisymm
    · apply Finset.union_subset <;> exact sum_subset (row_sub ok.1 _) (row_sub ok.1 _)
    · intro x hx
      obtain ⟨i,j,hi,hj,he,hm⟩ := decompose ok hx 2 (by dsimp [J]; decide)
      change 0 ≤ i ∧ i ≤ 4 at hi
      change 0 ≤ j ∧ j ≤ 4 at hj
      have alt : (i=0 ∧ j=2) ∨ (i=1 ∧ j=1) ∨ (i=2 ∧ j=0) := by omega
      rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_union_left _ hm
      · exact mem_union_right _ hm
      · rw [sum_comm] at hm
        exact mem_union_left _ hm
  have s6 : ISum (row A 4) (row A 2) ∪ ISum (row A 3) (row A 3) = J (2*n) := by
    apply Subset.antisymm
    · apply Finset.union_subset <;> exact sum_subset (row_sub ok.1 _) (row_sub ok.1 _)
    · intro x hx
      obtain ⟨i,j,hi,hj,he,hm⟩ := decompose ok hx 6 (by dsimp [J]; decide)
      change 0 ≤ i ∧ i ≤ 4 at hi
      change 0 ≤ j ∧ j ≤ 4 at hj
      have alt : (i=4 ∧ j=2) ∨ (i=3 ∧ j=3) ∨ (i=2 ∧ j=4) := by omega
      rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_union_left _ hm
      · exact mem_union_right _ hm
      · rw [sum_comm] at hm
        exact mem_union_left _ hm
  have s7 : ISum (row A 4) (row A 3) = J (2*n) := by
    apply Subset.antisymm
    · exact sum_subset (row_sub ok.1 _) (row_sub ok.1 _)
    · intro x hx
      obtain ⟨i,j,hi,hj,he,hm⟩ := decompose ok hx 7 (by dsimp [J]; decide)
      change 0 ≤ i ∧ i ≤ 4 at hi
      change 0 ≤ j ∧ j ≤ 4 at hj
      have alt : (i=4 ∧ j=3) ∨ (i=3 ∧ j=4) := by omega
      rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hm
      · rw [sum_comm] at hm
        exact hm
  have s8 : ISum (row A 4) (row A 4) = J (2*n) := by
    apply Subset.antisymm
    · exact sum_subset (row_sub ok.1 _) (row_sub ok.1 _)
    · intro x hx
      obtain ⟨i,j,hi,hj,he,hm⟩ := decompose ok hx 8 (by dsimp [J]; decide)
      change 0 ≤ i ∧ i ≤ 4 at hi
      change 0 ≤ j ∧ j ≤ 4 at hj
      have alt : (i=4 ∧ j=4) := by omega
      rcases alt with ⟨rfl,rfl⟩
      · exact hm
  exact ⟨⟨row_sub ok.1 _,row_sub ok.1 _,s0,s1⟩,
    ⟨row_sub ok.1 _,row_sub ok.1 _,s8,s7⟩,by simpa [union_comm] using s2,by simpa [union_comm] using s6⟩

#print axioms copy1
#print axioms edges1
#print axioms copy3
#print axioms edges3
#print axioms copy4
#print axioms edges4
def Budget (n h k : ℕ) : Prop := ∃ A, BasisH n h A ∧ A.card ≤ k

theorem budget6 (n k : ℕ) : Budget n 3 k ↔
    ∃ b c, PairOK n b c ∧ 2*(b.card+c.card) ≤ k := by
  constructor
  · rintro ⟨A,ok,ha⟩
    obtain ⟨bot,top⟩ := edges3 ok
    have sz := size3 (row A 0) (row A 1) (row A 2) (row A 3)
    rw [recover3 ok.1] at sz
    by_cases h : (row A 0).card+(row A 1).card ≤ (row A 2).card+(row A 3).card
    · exact ⟨_,_,bot,by omega⟩
    · exact ⟨_,_,top,by omega⟩
  · rintro ⟨b,c,ok,h⟩
    exact ⟨_,copy3 ok,by rw [size3]; omega⟩

def TripleOK (n : ℕ) (b c d : Finset ℤ) : Prop :=
  PairOK n b c ∧ d ⊆ J n ∧ ISum b d ∪ ISum c c = J (2*n)

theorem budget8 (n k : ℕ) : Budget n 4 k ↔
    ∃ b c d, TripleOK n b c d ∧ 2*(b.card+c.card)+d.card ≤ k := by
  constructor
  · rintro ⟨A,ok,ha⟩
    obtain ⟨bot,top,fb,ft⟩ := edges4 ok
    have sz := size4 (row A 0) (row A 1) (row A 2) (row A 3) (row A 4)
    rw [recover4 ok.1] at sz
    by_cases h : (row A 0).card+(row A 1).card ≤ (row A 3).card+(row A 4).card
    · exact ⟨_,_,_,⟨bot,row_sub ok.1 _,fb⟩,by omega⟩
    · exact ⟨_,_,_,⟨top,row_sub ok.1 _,ft⟩,by omega⟩
  · rintro ⟨b,c,d,⟨hp,hd,fill⟩,h⟩
    exact ⟨_,copy4 hp hd fill,by rw [size4]; omega⟩

private theorem full_box (n h : ℕ) : BasisH n h (J n ×ˢ J h) := by
  refine ⟨Subset.rfl,Subset.antisymm (sum_in_box Subset.rfl) ?_⟩
  rintro ⟨x,y⟩ hm
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  obtain ⟨a,ha,b,hb,hab⟩ := mem_ISum.mp ((full_pair n).2.2.1.symm ▸ hx)
  obtain ⟨i,hi,j,hj,hij⟩ := mem_ISum.mp ((full_pair h).2.2.1.symm ▸ hy)
  exact mem_PSum.mpr ⟨(a,i),mem_product.mpr ⟨ha,hi⟩,(b,j),mem_product.mpr ⟨hb,hj⟩,Prod.ext hab hij⟩

noncomputable def kMin (n h : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ k, Budget n h k from ⟨_,_,full_box n h,le_rfl⟩)

private theorem kMin_le {n h k} (hk : Budget n h k) : kMin n h ≤ k := by
  classical
  unfold kMin
  exact Nat.find_min' _ hk

private theorem kMin_has (n h) : Budget n h (kMin n h) := by
  classical
  unfold kMin
  exact Nat.find_spec _

noncomputable def halfMin (n : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ k, ∃ b c, PairOK n b c ∧ b.card+c.card ≤ k from
    ⟨_,_,_,full_pair n,le_rfl⟩)

theorem height6 (n : ℕ) : kMin n 3 = 2*halfMin n := by
  classical
  have hs : ∃ b c, PairOK n b c ∧ b.card+c.card ≤ halfMin n := by
    unfold halfMin
    exact Nat.find_spec (p := fun k => ∃ b c, PairOK n b c ∧ b.card+c.card ≤ k) _
  obtain ⟨b,c,ok,lower⟩ := (budget6 n _).mp (kMin_has n 3)
  have hb : halfMin n ≤ b.card+c.card := by
    unfold halfMin
    exact Nat.find_min' _ ⟨b,c,ok,le_rfl⟩
  obtain ⟨u,v,huv,upper⟩ := hs
  exact Nat.le_antisymm (kMin_le ((budget6 n _).mpr ⟨_,_,huv,by omega⟩)) (by omega)

private theorem hasTriple (n : ℕ) : ∃ k, ∃ b c d, TripleOK n b c d ∧ 2*(b.card+c.card)+d.card ≤ k :=
  ⟨_,(budget8 n _).mp (kMin_has n 4)⟩

noncomputable def tripleMin (n : ℕ) : ℕ := by
  classical
  exact Nat.find (hasTriple n)

theorem height8 (n : ℕ) : kMin n 4 = tripleMin n := by
  classical
  apply Nat.le_antisymm
  · apply kMin_le
    apply (budget8 n _).mpr
    unfold tripleMin
    exact Nat.find_spec (hasTriple n)
  · unfold tripleMin
    exact Nat.find_min' _ ((budget8 n _).mp (kMin_has n 4))

theorem rows3_card_of_basis {n A} (h : BasisH n 3 A) :
    A.card = (row A 0).card+(row A 1).card+(row A 2).card+(row A 3).card := by
  have e := size3 (row A 0) (row A 1) (row A 2) (row A 3)
  rwa [recover3 h.1] at e

theorem balance6 {n A} (ok : BasisH n 3 A) (opt : A.card = kMin n 3) :
    (row A 0).card+(row A 1).card = (row A 2).card+(row A 3).card := by
  obtain ⟨bot,top⟩ := edges3 ok
  have low (b c : Finset ℤ) (p : PairOK n b c) : kMin n 3 ≤ 2*(b.card+c.card) :=
    kMin_le ((budget6 n _).mpr ⟨b,c,p,le_rfl⟩)
  have l := low _ _ bot
  have r := low _ _ top
  have sz := size3 (row A 0) (row A 1) (row A 2) (row A 3)
  rw [recover3 ok.1] at sz
  omega

theorem balance8 {n A} (ok : BasisH n 4 A) (opt : A.card = kMin n 4) :
    (row A 0).card+(row A 1).card = (row A 3).card+(row A 4).card := by
  obtain ⟨bot,top,fb,ft⟩ := edges4 ok
  have low (b c d : Finset ℤ) (p : TripleOK n b c d) :
      kMin n 4 ≤ 2*(b.card+c.card)+d.card :=
    kMin_le ((budget8 n _).mpr ⟨b,c,d,p,le_rfl⟩)
  have l := low _ _ _ ⟨bot,row_sub ok.1 _,fb⟩
  have r := low _ _ _ ⟨top,row_sub ok.1 _,ft⟩
  have sz := size4 (row A 0) (row A 1) (row A 2) (row A 3) (row A 4)
  rw [recover4 ok.1] at sz
  omega

theorem concavity (n : ℕ) : kMin n 1 + kMin n 3 ≤ 2 * kMin n 2 := by
  obtain ⟨A,ok,hsize⟩ := kMin_has n 2
  have orig : Basis n A := ok
  obtain ⟨b,c,hp,hcost⟩ := (budget_equiv n _).mp ⟨A,orig,hsize⟩
  have h2 : kMin n 1 ≤ b.card+b.card := kMin_le ⟨_,copy1 hp.1 hp.2.2.1,by rw [size1]⟩
  have h6 : kMin n 3 ≤ 2*(b.card+c.card) := kMin_le ((budget6 n _).mpr ⟨b,c,hp,le_rfl⟩)
  omega

#print axioms budget6
#print axioms budget8
#print axioms height6
#print axioms height8
#print axioms balance6
#print axioms balance8
#print axioms concavity

end RO.Height



