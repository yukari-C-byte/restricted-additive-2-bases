import ROCore.SlotDiscard

noncomputable section
namespace ROCore.Registered
open RO0001 SlotStages SlotExposure Set Classical

abbrev Row (N J r : ℕ) := Fin J → Fin r → Bool → Fin (N+1)
abbrev Assignment (J r : ℕ) := Fin J → Fin r ↪ Fin r

@[ext] structure Query (J r : ℕ) where
  lo : Fin J
  hi : Fin J
  before : lo < hi
  lslot : Fin r
  hslot : Fin r
  lside : Bool
  hside : Bool

def Query.addr {N J r} (z : Query J r) (R : Row N J r) : Address N :=
  ⟨(R z.lo z.lslot z.lside).val + (R z.hi z.hslot z.hside).val,by
    have := (R z.lo z.lslot z.lside).isLt
    have := (R z.hi z.hslot z.hside).isLt
    omega⟩

def Consistent {N J r} (R : Row N J r) (d : ℕ) (f : Assignment J r) (x : Outcome N) : Prop :=
  ∀ a b (hab : a < b), b.val < d → ∀ i u v,
    x ((Query.mk a b hab (f a i) (f b i) u v).addr R) = true

variable {N J r : ℕ} (R : Row N J r)

private def Past (d : ℕ) (j : Address N) : Prop :=
  ∃ z : Query J r, z.hi.val < d ∧ z.addr R = j

private abbrev Hist (d : ℕ) := {j // Past R d j} → Bool
private def hist (d : ℕ) (x : Outcome N) : Hist R d := fun j => x j.val
private def cylinder (d : ℕ) (h : Hist R d) (j : Address N) : Set Bool :=
  if hj : Past R d j then {h ⟨j,hj⟩} else univ
private theorem mem_cylinder (d) (x : Outcome N) (h : Hist R d) :
    x ∈ univ.pi (cylinder R d h) ↔ hist R d x = h := by
  constructor
  · intro hx
    funext j
    simpa [cylinder,j.property,hist] using hx j.val (mem_univ _)
  · intro hx j _
    by_cases hj : Past R d j
    · simpa [cylinder,hj,hist] using congrFun hx ⟨j,hj⟩
    · simp [cylinder,hj]

private def choice (d : ℕ) (h : Hist R d) : Assignment J r :=
  if H : ∃ f x, hist R d x = h ∧ Consistent R d f x then H.choose
  else fun _ => Function.Embedding.refl _

private theorem chosen_valid {d} {x : Outcome N} (hx : ∃ f, Consistent R d f x) :
    Consistent R d (choice R d (hist R d x)) x := by
  have H : ∃ f y, hist R d y = hist R d x ∧ Consistent R d f y :=
    ⟨hx.choose,x,rfl,hx.choose_spec⟩
  unfold choice
  rw [dif_pos H]
  obtain ⟨y,he,hy⟩ := H.choose_spec
  intro a b hab hd i u v
  let z := Query.mk a b hab (H.choose a i) (H.choose b i) u v
  have hxy := congrFun he ⟨z.addr R,⟨z,hd,rfl⟩⟩
  exact hxy.symm.trans (hy a b hab hd i u v)

private def prev (d : Fin J) (h : Hist R d.val) (i : Fin r) (a : Fin d.val) :
    Bool → Fin (N+1) :=
  let b : Fin J := ⟨a.val,a.isLt.trans d.isLt⟩
  R b (choice R d.val h b i)

private theorem coord_iff (d : Fin J) (h : Hist R d.val) (e : Fin r × Fin r) (j : Address N) :
    j ∈ coordinates (prev R d h) (R d) e ↔
    ∃ a : Fin J, ∃ ha : a < d, ∃ u v : Bool,
      (Query.mk a d ha (choice R d.val h a e.1) e.2 u v).addr R = j := by
  constructor
  · rintro hj
    obtain ⟨⟨a,u,v⟩,_,he⟩ := Finset.mem_image.mp hj
    exact ⟨⟨a.val,a.isLt.trans d.isLt⟩,a.isLt,u,v,he⟩
  · rintro ⟨a,ha,u,v,he⟩
    exact Finset.mem_image.mpr ⟨(⟨a.val,ha⟩,u,v),Finset.mem_univ _,he⟩

private noncomputable def histEquiv (d : Fin J) :
    Hist R d.val ≃ Fin (Fintype.card (Hist R d.val)) := Fintype.equivFin _

/-- The finite cylinders reveal every candidate cross-sum strictly before
the present address. No chosen edge depends on a new discard bit. -/
def stage (inj : Function.Injective (fun z : Query J r => z.addr R)) (d : Fin J) :
    Stage N where
  r := r
  d := d.val
  histories := Fintype.card (Hist R d.val)
  past h := cylinder R d.val ((histEquiv R d).symm h)
  old h := prev R d ((histEquiv R d).symm h)
  next _ := R d
  cover := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨histEquiv R d (hist R d.val x),
      (mem_cylinder ..).mpr (by simp)⟩
  separate := by
    intro h k hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hne ((histEquiv R d).symm.injective
      (((mem_cylinder ..).mp hx).symm.trans ((mem_cylinder ..).mp hy)))
  fresh := by
    intro h e j hj
    obtain ⟨a,ha,u,v,rfl⟩ := (coord_iff ..).mp hj
    apply dif_neg
    rintro ⟨z,hz,he⟩
    have hh := congrArg Query.hi (inj he)
    simp only at hh
    omega
  unique_tests := by
    intro h e k hne
    apply Finset.disjoint_left.mpr
    intro j he hk
    obtain ⟨a,ha,u,v,h₁⟩ := (coord_iff ..).mp he
    obtain ⟨b,hb,w,z,h₂⟩ := (coord_iff ..).mp hk
    have hh := inj (h₁.trans h₂.symm)
    have lo := congrArg Query.lo hh
    dsimp only at lo
    subst b
    apply hne
    exact Prod.ext ((choice R d.val _ a).injective (congrArg Query.lslot hh))
      (congrArg Query.hslot hh)

/-- A successful history at each stage yields one simultaneous assignment
on all addresses and all r slots, using the very same global discard set. -/
theorem assignment_of_retained (inj : Function.Injective (fun z : Query J r => z.addr R))
    (x : Outcome N) (ok : ∀ d, x ∉ (stage R inj d).bad) :
    ∃ f, Consistent R J f x := by
  classical
  have extend (m : ℕ) (hm : m ≤ J) : ∃ f, Consistent R m f x := by
    induction m with
    | zero => exact ⟨fun _ => Function.Embedding.refl _,by intro a b hab h; omega⟩
    | succ m ih =>
      let d : Fin J := ⟨m,hm⟩
      let h := hist R m x
      let f := choice R m h
      have hf : Consistent R m f x := chosen_valid R (ih (by omega))
      have hc : x ∈ univ.pi (cylinder R m h) := (mem_cylinder ..).mpr rfl
      have hn : x ∉ SlotHall.failure (fun e => (hit (coordinates (prev R d h) (R d) e))ᶜ) := by
        intro bad
        apply ok d
        apply mem_iUnion.mpr
        refine ⟨histEquiv R d h,?_⟩
        simpa [stage] using And.intro hc bad
      have H : ∃ g : Fin r ↪ Fin r, ∀ i, x ∈ hit (coordinates (prev R d h) (R d) (i,g i)) := by
        simpa only [SlotHall.failure,mem_setOf_eq,mem_compl_iff,not_not] using hn
      obtain ⟨g,hg⟩ := H
      refine ⟨Function.update f d g,?_⟩
      intro a b hab hb i u v
      have ha : a ≠ d := by
        intro he
        subst a
        have hh : m < b.val := hab
        omega
      rw [Function.update_of_ne ha]
      by_cases hbd : b=d
      · subst b
        rw [Function.update_self]
        apply hg i
        exact (coord_iff ..).mpr ⟨a,hab,u,v,rfl⟩
      · rw [Function.update_of_ne hbd]
        have hb' : b.val < m := by
          have hh : b.val ≠ m := fun he => hbd (Fin.ext he)
          omega
        exact hf a b hab hb' i u v
  exact extend J le_rfl

def familyStages {C : Type*} [Fintype C] (J : ℕ) (r : C → ℕ)
    (row : ∀ c, Row N J (r c))
    (inj : ∀ c, Function.Injective (fun z : Query J (r c) => z.addr (row c)))
    (i : Fin (Fintype.card (C × Fin J))) : Stage N :=
  let a := (Fintype.equivFin (C × Fin J)).symm i
  stage (row a.1) (inj a.1) a.2

open MeasureTheory

/-- A single global deletion set pays the original target and Hall charges.
Every retained block has an actual simultaneous assignment in every color
class; all target addresses of that block are outside the deletion set. -/
theorem registered_blocks {B C : Type*} [Fintype B] [Fintype C] (len : B → ℕ)
    (sizes : B → C → ℕ) (row : ∀ b c, Row N (len b) (sizes b c))
    (inj : ∀ b c, Function.Injective (fun z : Query (len b) (sizes b c) => z.addr (row b c)))
    (targets : B → Finset (Address N)) (coin : Measure Bool) [IsProbabilityMeasure coin]
    (price : ℝ) (hp : 0 ≤ price) :
    let S := fun b => familyStages (len b) (sizes b) (row b) (inj b)
    ∃ x : Outcome N,
      (price*(removed x).card + (∑ b, if x ∈ lost (targets b) (S b) then ((targets b).card : ℝ) else 0)
        ≤ price*((2*N+1 : ℕ)*coin.real {true}) +
          ∑ b, ((targets b).card : ℝ)*((targets b).card*coin.real {true}+∑ i, (S b i).loss coin)) ∧
      ∀ b, x ∉ lost (targets b) (S b) →
        (∀ j ∈ targets b, x j = false) ∧
        ∃ f : ∀ c, Assignment (len b) (sizes b c), ∀ c, Consistent (row b c) (len b) (f c) x := by
  classical
  intro S
  obtain ⟨x,hx⟩ := sparse_discard_and_lost_targets targets _ S coin price hp
  refine ⟨x,hx,fun b hb => ⟨?_,?_⟩⟩
  · intro j hj
    by_contra! bad
    exact hb (Or.inl (mem_iUnion₂.mpr ⟨j,hj,by simpa using bad⟩))
  · have h (c) := assignment_of_retained (row b c) (inj b c) x (by
        intro d bad
        apply hb
        apply Or.inr
        refine mem_iUnion.mpr ⟨Fintype.equivFin _ (c,d),?_⟩
        let e := Fintype.equivFin (C × Fin (len b))
        have he := congrArg (fun a : C × Fin (len b) =>
          stage (row b a.1) (inj b a.1) a.2) (e.symm_apply_apply (c,d))
        exact Eq.mpr (congrArg (fun T : Stage N => x ∈ T.bad) he) bad)
    exact ⟨fun c => (h c).choose,fun c => (h c).choose_spec⟩

#print axioms stage
#print axioms assignment_of_retained
#print axioms registered_blocks
end ROCore.Registered
