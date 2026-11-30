import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases

namespace RO
open Finset

def J (n : ℕ) : Finset ℤ := Icc 0 (n : ℤ)
abbrev Point := ℤ × ℤ

def ISum (s t : Finset ℤ) : Finset ℤ :=
  (s ×ˢ t).image fun p => p.1 + p.2

def PSum (s t : Finset Point) : Finset Point :=
  (s ×ˢ t).image fun p => (p.1.1 + p.2.1, p.1.2 + p.2.2)

@[simp] theorem mem_ISum {s t : Finset ℤ} {x : ℤ} :
    x ∈ ISum s t ↔ ∃ a ∈ s, ∃ b ∈ t, a + b = x := by
  simp [ISum, Prod.exists, and_assoc]

@[simp] theorem mem_PSum {s t : Finset Point} {x : Point} :
    x ∈ PSum s t ↔ ∃ a ∈ s, ∃ b ∈ t, (a.1+b.1,a.2+b.2) = x := by
  simp only [PSum, mem_image, Prod.exists, mem_product]
  aesop

def Basis (n : ℕ) (A : Finset Point) : Prop :=
  A ⊆ J n ×ˢ J 2 ∧ PSum A A = J (2*n) ×ˢ J 4

def PairOK (n : ℕ) (b c : Finset ℤ) : Prop :=
  b ⊆ J n ∧ c ⊆ J n ∧ ISum b b = J (2*n) ∧ ISum b c = J (2*n)

def row (A : Finset Point) (i : ℤ) : Finset ℤ :=
  (A.filter fun p => p.2 = i).image Prod.fst

def level (b : Finset ℤ) (i : ℤ) : Finset Point := b ×ˢ {i}

def assemble (u c w : Finset ℤ) : Finset Point := level u 0 ∪ level c 1 ∪ level w 2

@[simp] theorem mem_row {A : Finset Point} {x i : ℤ} :
    x ∈ row A i ↔ (x,i) ∈ A := by simp [row, Prod.exists]

@[simp] theorem mem_level {b : Finset ℤ} {x y i : ℤ} :
    (x,y) ∈ level b i ↔ x ∈ b ∧ y = i := by simp [level,eq_comm]

theorem recover {A : Finset Point} {n : ℕ} (h : A ⊆ J n ×ˢ J 2) :
    assemble (row A 0) (row A 1) (row A 2) = A := by
  ext ⟨x,y⟩
  simp only [assemble, mem_union, mem_level, mem_row]
  constructor
  · rintro (((h|h)|h)) <;> obtain ⟨ha,rfl⟩ := h <;> assumption
  · intro hp
    have hy := (mem_product.mp (h hp)).2
    change y ∈ Icc (0:ℤ) 2 at hy
    obtain ⟨h0,h2⟩ := mem_Icc.mp hy
    interval_cases y <;> simp_all

theorem card_assemble (u c w : Finset ℤ) :
    (assemble u c w).card = u.card+c.card+w.card := by
  have dis (s t : Finset ℤ) (i j : ℤ) (h : i ≠ j) : Disjoint (level s i) (level t j) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hs ht
    exact h ((mem_level.mp hs).2.symm.trans (mem_level.mp ht).2)
  rw [assemble, card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨dis u w 0 2 (by decide), dis c w 1 2 (by decide)⟩),
    card_union_of_disjoint (dis u c 0 1 (by decide))]
  simp [level]

theorem sum_comm (s t : Finset ℤ) : ISum s t = ISum t s := by
  ext x
  simp only [mem_ISum]
  constructor <;> rintro ⟨a,ha,b,hb,rfl⟩ <;> exact ⟨b,hb,a,ha,add_comm ..⟩

theorem sum_subset {n : ℕ} {s t : Finset ℤ} (hs : s ⊆ J n) (ht : t ⊆ J n) :
    ISum s t ⊆ J (2*n) := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_ISum.mp hx
  obtain ⟨ha,ha'⟩ := mem_Icc.mp (hs ha)
  obtain ⟨hb,hb'⟩ := mem_Icc.mp (ht hb)
  apply mem_Icc.mpr
  push_cast
  constructor <;> omega

theorem outer_conditions {n : ℕ} {A : Finset Point} (h : Basis n A) :
    PairOK n (row A 0) (row A 1) ∧ PairOK n (row A 2) (row A 1) := by
  have sub (i : ℤ) : row A i ⊆ J n := fun _ hx => (mem_product.mp (h.1 (mem_row.mp hx))).1
  have cover (x y : ℤ) (hx : x ∈ J (2*n)) (hy : y ∈ J 4) :
      ∃ a b c d : ℤ, (a,b) ∈ A ∧ (c,d) ∈ A ∧ a+c=x ∧ b+d=y ∧
        0 ≤ b ∧ b ≤ 2 ∧ 0 ≤ d ∧ d ≤ 2 := by
    have hm : (x,y) ∈ PSum A A := h.2.symm ▸ mem_product.mpr ⟨hx,hy⟩
    obtain ⟨⟨a,b⟩,hab,⟨c,d⟩,hcd,he⟩ := mem_PSum.mp hm
    obtain ⟨hx',hy'⟩ := Prod.mk.inj he
    obtain ⟨b0,b2⟩ := mem_Icc.mp (mem_product.mp (h.1 hab)).2
    obtain ⟨d0,d2⟩ := mem_Icc.mp (mem_product.mp (h.1 hcd)).2
    exact ⟨a,b,c,d,hab,hcd,hx',hy',b0,b2,d0,d2⟩
  have edge (i j : ℤ) (hk : (i,j)=(0,0) ∨ (i,j)=(0,1) ∨ (i,j)=(2,1) ∨ (i,j)=(2,2)) :
      ISum (row A i) (row A j) = J (2*n) := by
    apply Subset.antisymm (sum_subset (sub i) (sub j))
    intro x hx
    have hi : i+j ∈ J 4 := by rcases hk with h|h|h|h <;> cases h <;> decide
    obtain ⟨a,b,c,d,hab,hcd,hx',hy',b0,b2,d0,d2⟩ := cover x (i+j) hx hi
    have alt : (b=i ∧ d=j) ∨ (b=j ∧ d=i) := by
      rcases hk with he|he|he|he <;> cases he <;> omega
    rw [mem_ISum]
    rcases alt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨a,mem_row.mpr hab,c,mem_row.mpr hcd,hx'⟩
    · exact ⟨c,mem_row.mpr hcd,a,mem_row.mpr hab,(add_comm ..).trans hx'⟩
  exact ⟨⟨sub _,sub _,edge _ _ (by decide),edge _ _ (by decide)⟩,
    ⟨sub _,sub _,edge _ _ (by decide),edge _ _ (by decide)⟩⟩

theorem copy_basis {n : ℕ} {b c : Finset ℤ} (h : PairOK n b c) :
    Basis n (assemble b c b) := by
  have sub : assemble b c b ⊆ J n ×ˢ J 2 := by
    rintro ⟨x,y⟩ hp
    simp only [assemble, mem_union, mem_level] at hp
    rcases hp with ((⟨hb,rfl⟩|⟨hc,rfl⟩)|⟨hb,rfl⟩)
    · exact mem_product.mpr ⟨h.1 hb,by dsimp; decide⟩
    · exact mem_product.mpr ⟨h.2.1 hc,by dsimp; decide⟩
    · exact mem_product.mpr ⟨h.1 hb,by dsimp; decide⟩
  refine ⟨sub,Subset.antisymm ?_ ?_⟩
  · rintro ⟨x,y⟩ hp
    obtain ⟨⟨a,i⟩,ha,⟨b,j⟩,hb,he⟩ := mem_PSum.mp hp
    cases he
    obtain ⟨ha,hi⟩ := mem_product.mp (sub ha)
    obtain ⟨hb,hj⟩ := mem_product.mp (sub hb)
    simp only [J, mem_Icc] at *
    apply mem_product.mpr
    simp only [J, mem_Icc, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> constructor <;> omega
  · rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have bb := mem_ISum.mp (h.2.2.1.symm ▸ hx)
    have bc := mem_ISum.mp (h.2.2.2.symm ▸ hx)
    obtain ⟨p,hpb,q,hq,hpq⟩ := bb
    obtain ⟨s,hs,t,ht,hst⟩ := bc
    change y ∈ Icc (0:ℤ) 4 at hy
    obtain ⟨hy0,hy4⟩ := mem_Icc.mp hy
    apply mem_PSum.mpr
    interval_cases y
    · exact ⟨(p,0),by simp [assemble,hpb],(q,0),by simp [assemble,hq],by simp [hpq]⟩
    · exact ⟨(s,0),by simp [assemble,hs],(t,1),by simp [assemble,ht],by simp [hst]⟩
    · exact ⟨(p,0),by simp [assemble,hpb],(q,2),by simp [assemble,hq],by simp [hpq]⟩
    · exact ⟨(s,2),by simp [assemble,hs],(t,1),by simp [assemble,ht],by simp [hst]⟩
    · exact ⟨(p,2),by simp [assemble,hpb],(q,2),by simp [assemble,hq],by simp [hpq]⟩

theorem budget_equiv (n k : ℕ) :
    (∃ A, Basis n A ∧ A.card ≤ k) ↔
    ∃ b c, PairOK n b c ∧ 2*b.card+c.card ≤ k := by
  constructor
  · rintro ⟨A,h,hk⟩
    obtain ⟨hu,hw⟩ := outer_conditions h
    have sz := card_assemble (row A 0) (row A 1) (row A 2)
    rw [recover h.1] at sz
    by_cases hh : (row A 0).card ≤ (row A 2).card
    · exact ⟨_,_,hu,by omega⟩
    · exact ⟨_,_,hw,by omega⟩
  · rintro ⟨b,c,hok,hk⟩
    exact ⟨_,copy_basis hok,by rw [card_assemble]; omega⟩

theorem full_pair (n : ℕ) : PairOK n (J n) (J n) := by
  have eq : ISum (J n) (J n) = J (2*n) := by
    apply Subset.antisymm (sum_subset (fun _ h => h) (fun _ h => h))
    intro x hx
    obtain ⟨h0,h2⟩ := mem_Icc.mp hx
    push_cast at h2
    rw [mem_ISum]
    by_cases h : x ≤ (n:ℤ)
    · exact ⟨x,mem_Icc.mpr ⟨h0,h⟩,0,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · exact ⟨n,mem_Icc.mpr ⟨by omega,by omega⟩,x-n,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  exact ⟨fun _ h => h,fun _ h => h,eq,eq⟩

noncomputable def planarMin (n : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ k, ∃ A, Basis n A ∧ A.card ≤ k from
    ⟨_,_,copy_basis (full_pair n),le_rfl⟩)

noncomputable def pairMin (n : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ k, ∃ b c, PairOK n b c ∧ 2*b.card+c.card ≤ k from
    ⟨_,_,_,full_pair n,le_rfl⟩)

theorem pairMin_spec (n : ℕ) : ∃ b c, PairOK n b c ∧ 2*b.card+c.card ≤ pairMin n := by
  classical
  unfold pairMin
  apply Nat.find_spec (p := fun k => ∃ b c, PairOK n b c ∧ 2*b.card+c.card ≤ k)

theorem planarMin_spec (n : ℕ) : ∃ A, Basis n A ∧ A.card ≤ planarMin n := by
  classical
  unfold planarMin
  apply Nat.find_spec (p := fun k => ∃ A, Basis n A ∧ A.card ≤ k)

theorem reduction (n : ℕ) : planarMin n = pairMin n := by
  classical
  apply Nat.le_antisymm
  · apply Nat.find_min'
    exact (budget_equiv n _).mpr (pairMin_spec n)
  · apply Nat.find_min'
    exact (budget_equiv n _).mp (planarMin_spec n)

#print axioms mem_ISum
#print axioms mem_PSum
#print axioms recover
#print axioms card_assemble
#print axioms outer_conditions
#print axioms copy_basis
#print axioms budget_equiv
#print axioms full_pair
#print axioms reduction
end RO

