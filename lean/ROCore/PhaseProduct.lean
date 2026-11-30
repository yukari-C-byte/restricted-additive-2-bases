import ROCore.PhaseLocal

namespace ROCore.PhaseTable
open Finset
open scoped BigOperators
variable {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}
variable {Q : Index R k → ℕ} [∀ i, NeZero (Q i)]

noncomputable def candidates (D : ∀ i, Finset (ZMod (Q i))) (r s : R) (t : Priv Q) :
    Finset (Priv Q) := by
  classical exact Fintype.piFinset (fun i => fiber (support D r i) (support D s i) (t i))

theorem candidates_iff (D : ∀ i, Finset (ZMod (Q i))) (r s : R) (t x : Priv Q) :
    x ∈ candidates D r s t ↔ x ∈ box D r ∧ t-x ∈ box D s := by
  classical
  simp only [candidates,box,Fintype.mem_piFinset,fiber,mem_filter,Pi.sub_apply,forall_and]

def orderMask (D : ∀ i, Finset (ZMod (Q i))) (rev : Bool) (i : Index R k) (t x : ZMod (Q i)) :=
  if rev then Mask D i (t-x) x else Mask D i x (t-x)

private theorem reverse_mask_card (D : ∀ i, Finset (ZMod (Q i))) (i : Index R k) (u : ZMod (Q i)) :
    letI := Classical.propDecidable
    (univ.filter (orderMask D true i u)).card = (univ.filter (orderMask D false i u)).card := by
  classical
  let S := univ.filter (orderMask D false i u)
  have he : univ.filter (orderMask D true i u) = S.image (u-·) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image,S,orderMask,Bool.true_eq_false,
      if_true,if_false]
    constructor
    · intro h; exact ⟨u-x,by simpa using h,by abel⟩
    · rintro ⟨y,hy,rfl⟩; simpa using hy
  rw [he,card_image_of_injective _ (fun _ _ h => sub_right_injective h)]

def activeRoles (p : Block R) (rev : Bool) (r s : R) : Prop :=
  if rev then s=p.val.1.1 ∧ r=p.val.2.1 else r=p.val.1.1 ∧ s=p.val.2.1

noncomputable def bad (D : ∀ i, Finset (ZMod (Q i))) (p : Block R) (rev : Bool)
    (r s : R) (t : Priv Q) : Finset (Priv Q) := by
  classical
  exact if activeRoles p rev r s then Fintype.piFinset (fun i =>
    let F := fiber (support D r i) (support D s i) (t i)
    if i.1=p then F.filter (orderMask D rev i (t i)) else F) else ∅

private theorem active_uniform (D : ∀ i, Finset (ZMod (Q i))) (p : Block R) (rev : Bool)
    (r s : R) (ha : activeRoles p rev r s) (i : Index R k) (hi : i.1=p) :
    support D r i = univ ∧ support D s i = univ := by
  have ⟨h1,h2,h3,h4,h5,h6⟩ := p.property
  cases rev <;> simp only [activeRoles,Bool.false_eq_true,if_false,if_true] at ha <;>
    obtain ⟨h,h'⟩ := ha <;> simp [support,hi,h,h',h1,h2,h4,h5.symm]

theorem bad_bound (D : ∀ i, Finset (ZMod (Q i))) (q : Index R k → ℕ)
    (hq : ∀ i, 10 ≤ q i) (hQ : ∀ i, Q i = (q i)^2+q i+1) (ho : ∀ i, Odd (Q i))
    (hd : ∀ i, (D i).card=q i+1) (p : Block R) (rev : Bool) (r s : R) (t : Priv Q) :
    5^k * (bad D p rev r s t).card ≤ 3^k * (candidates D r s t).card := by
  classical
  by_cases ha : activeRoles p rev r s
  · let F := fun i => fiber (support D r i) (support D s i) (t i)
    let M := fun i => if i.1=p then (F i).filter (orderMask D rev i (t i)) else F i
    have hrow (i : Index R k) : (if i.1=p then 5 else 1)*(M i).card ≤
        (if i.1=p then 3 else 1)*(F i).card := by
      by_cases hi : i.1=p
      · obtain ⟨hr,hs⟩ := active_uniform D p rev r s ha i hi
        have hu : F i = univ := by simp [F,hr,hs,fiber_full_right]
        simp only [M,hi,if_true,hu,card_univ,ZMod.card]
        have h := active_card D i (q i) (hq i) (hQ i) (ho i) (hd i) (t i)
        cases rev
        · exact h
        · rw [reverse_mask_card]; exact h
      · simp [M,hi]
    have hp := Finset.prod_le_prod' (s := univ) (fun i _ => hrow i)
    have mult (c : ℕ) : (∏ i : Index R k, if i.1=p then c else 1) = c^k := by
      rw [Fintype.prod_prod_type]
      change (∏ x : Block R, ∏ _ : Fin k, if x=p then c else 1) = _
      calc _ = ∏ x : Block R, if x=p then c^k else 1 := by
             apply Finset.prod_congr rfl; intro x _; by_cases he : x=p <;> simp [he]
           _ = _ := by simp
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,mult 5,mult 3] at hp
    simpa only [bad,ha,if_true,candidates,Fintype.card_piFinset] using hp
  · simp [bad,ha]

theorem directed_kill_in_bad (D : ∀ i, Finset (ZMod (Q i))) {r s : R} {t x : Priv Q}
    (hx : x ∈ candidates D r s t) (p : Block R) :
    (Kills D p (r,x) (s,t-x) → x ∈ bad D p false r s t) ∧
    (Kills D p (s,t-x) (r,x) → x ∈ bad D p true r s t) := by
  classical
  constructor <;> rintro ⟨hr,hs,hmask⟩
  all_goals
    dsimp only at hr hs
    unfold bad
    simp only [activeRoles,if_true,Bool.false_eq_true,if_false,hr,hs,and_self]
    simp only [← hr,← hs]
    apply Fintype.mem_piFinset.mpr
    rintro ⟨P,j⟩
    by_cases hP : P=p
    · subst P
      simp only [if_true,mem_filter]
      exact ⟨Fintype.mem_piFinset.mp hx _,hmask j⟩
    · simpa [hP] using Fintype.mem_piFinset.mp hx (P,j)

noncomputable def retained (D : ∀ i, Finset (ZMod (Q i))) (r s : R) (t : Priv Q) :=
  (candidates D r s t) \ (univ.biUnion fun p => bad D p false r s t ∪ bad D p true r s t)

theorem retained_adj (D : ∀ i, Finset (ZMod (Q i))) {r s : R} (hrs : r ≠ s) {t x : Priv Q}
    (hx : x ∈ retained D r s t) : Adj D (r,x) (s,t-x) := by
  classical
  obtain ⟨hf,he⟩ := mem_sdiff.mp hx
  refine ⟨hrs,fun p hp => he ?_,fun p hp => he ?_⟩
  · exact mem_biUnion.mpr ⟨p,mem_univ _,mem_union_left _ ((directed_kill_in_bad D hf p).1 hp)⟩
  · exact mem_biUnion.mpr ⟨p,mem_univ _,mem_union_right _ ((directed_kill_in_bad D hf p).2 hp)⟩

/-- At every specified complete private sum and every distinct base pair, count
all surviving actual addresses by deleting the union of all directed masks. -/
theorem target_bound (D : ∀ i, Finset (ZMod (Q i))) (q : Index R k → ℕ)
    (hq : ∀ i, 10 ≤ q i) (hQ : ∀ i, Q i = (q i)^2+q i+1) (ho : ∀ i, Odd (Q i))
    (hd : ∀ i, (D i).card=q i+1) (r s : R) (t : Priv Q) :
    5^k*(candidates D r s t).card ≤ 5^k*(retained D r s t).card +
      Fintype.card (Block R) * (2 * (3^k*(candidates D r s t).card)) := by
  classical
  let A := candidates D r s t
  let U := fun p => bad D p false r s t ∪ bad D p true r s t
  have hsub : A ⊆ retained D r s t ∪ univ.biUnion U := by
    intro x hx
    by_cases hu : x ∈ univ.biUnion U
    · exact mem_union_right _ hu
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hu⟩)
  have hc := (card_le_card hsub).trans (card_union_le ..)
  have hg := Nat.mul_le_mul_left (5^k) (card_biUnion_le (s := univ) (t := U))
  have hb (p : Block R) : 5^k*(U p).card ≤ 2*(3^k*A.card) := by
    have h := Nat.mul_le_mul_left (5^k) (card_union_le (bad D p false r s t) (bad D p true r s t))
    have h0 := bad_bound D q hq hQ ho hd p false r s t
    have h1 := bad_bound D q hq hQ ho hd p true r s t
    rw [Nat.mul_add] at h
    change _*(U p).card ≤ _ at h
    change _ ≤ _*A.card at h0 h1
    omega
  have hs := Finset.sum_le_sum (s := univ) (fun p _ => hb p)
  rw [← Finset.mul_sum] at hs
  simp only [sum_const,card_univ,nsmul_eq_mul] at hs
  have h2 := Nat.mul_le_mul_left (5^k) hc
  rw [Nat.mul_add] at h2
  exact h2.trans (Nat.add_le_add_left (hg.trans hs) _)

#print axioms bad_bound
#print axioms retained_adj
#print axioms target_bound

end ROCore.PhaseTable
