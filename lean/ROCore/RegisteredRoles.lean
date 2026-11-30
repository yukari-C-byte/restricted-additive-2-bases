import ROCore.RegisteredCoordinates
import ROCore.FlagSites

noncomputable section
namespace ROCore.Registered
open Candidates Sampled PhaseTable PhaseSampling RO0001 SlotStages Matching

variable {M W N : ℕ} [NeZero M] {K D : Type}

abbrev Vertex (N : ℕ) := Fin ((2*N+1)+1)

def readSite (hN : N+1=W*M) (v : Vertex N) := (flagSite hN).symm v

def oldSite (hN : N+1=W*M) (v : Vertex N) : ℤ :=
  site (readSite hN v).2.2.val (readSite hN v).2.1

def role (hN : N+1=W*M) (v : Vertex N) : Option (ZMod M) :=
  if (readSite hN v).1 then none else some (readSite hN v).2.1

/-- A mixed block makes all middle entities short. An outer block makes
precisely the selected outer phases short. -/
def shortSet (law : CyclicLaw M) (hN : N+1=W*M) (mix : D → Bool)
    (phase : D → ZMod M) (d : D) : Set (Vertex N) :=
  {v | match role hN v with
    | none => mix d = true
    | some c => mix d = false ∧ law.select (phase d) c}

variable {hN : N+1=W*M} {ω : Site M W → Bool} {x : Outcome (2*N+1)}

abbrev DrawBlock (K : Type) (hN : N+1=W*M) (ω : Site M W → Bool) :=
  CandidateBlock K (ZMod M) (fun _ => ({true} : Set Bool)) (ω ∘ (flagSite hN).symm)

/-- Exactly the endpoint metadata emitted by the oriented sampled family. -/
def Marked (b : DrawBlock K hN ω) (tag : Bool) (t : ZMod M) : Prop :=
  ∀ c i k, let e := b.pick ⟨c,i,k⟩
    ((readSite hN (b.family.pt e false)).1 = false ∧
      (readSite hN (b.family.pt e false)).2.1 = c) ∧
    ((readSite hN (b.family.pt e true)).1 = tag ∧
      (readSite hN (b.family.pt e true)).2.1 = t-c)

/-- Both endpoints belong to the same physical realization. The slot fixes
their oriented phase pair before the choice of address. -/
def edgeMarks (hN : N+1=W*M) (ω : Site M W → Bool) (tag : Bool) (t c : ZMod M)
    (l r : Vertex N) : Prop :=
  ω (readSite hN l) = true ∧ ω (readSite hN r) = true ∧
  ((readSite hN l).1 = false ∧ (readSite hN l).2.1 = c) ∧
  ((readSite hN r).1 = tag ∧ (readSite hN r).2.1 = t-c)

theorem Registration.edge_marks {b : DrawBlock K hN ω} (reg : Registration b x)
    {tag : Bool} {t : ZMod M} (hm : Marked b tag t) (i : Fin b.len) (s : Option K) :
    edgeMarks hN ω tag t (b.slots s).1 (reg.point (i,s,false)) (reg.point (i,s,true)) := by
  let z := slotIndex b.slots reg.assign (i,s)
  have h := hm (b.slots s).1 i (reg.assign _ i (b.slots s).2)
  exact ⟨b.family.live (b.pick z) false,b.family.live (b.pick z) true,h⟩

theorem Registration.old_sum {b : DrawBlock K hN ω} (reg : Registration b x)
    {tag : Bool} {t : ZMod M} (hm : Marked b tag t) (i : Fin b.len) (s : Option K) :
    oldSite hN (reg.point (i,s,false)) + oldSite hN (reg.point (i,s,true)) =
      ((b.addr i).val:ℤ)/2 := by
  have val (v : Vertex N) : (v.val:ℤ) = 2*oldSite hN v + (readSite hN v).1.toNat := by
    simpa only [readSite,oldSite,Equiv.apply_symm_apply] using flagSite_val hN ((flagSite hN).symm v)
  have h := reg.edge_marks hm i s
  have sm : (((reg.point (i,s,false)).val:ℤ) + (reg.point (i,s,true)).val) = (b.addr i).val := by
    exact_mod_cast reg.point_sum i s
  rw [val,val,h.2.2.1.1,h.2.2.2.1] at sm
  cases tag <;> simp at sm <;> omega

theorem edge_deployment (law : CyclicLaw M) (mix : D → Bool) (phase : D → ZMod M)
    {d : D} {l r : Vertex N} {c : ZMod M}
    (h : edgeMarks hN ω (mix d) (phase d) c l r)
    (ha : mix d = false → allowed law (phase d) c) :
    (role hN l = some c ∧ role hN r = if mix d then none else some (phase d-c)) ∧
    role hN l ≠ role hN r ∧
    (∀ e, l ∈ shortSet law hN mix phase e → r ∉ shortSet law hN mix phase e) ∧
    (l ∈ shortSet law hN mix phase d ∨ r ∈ shortSet law hN mix phase d) := by
  have hl : role hN l = some c := by simp [role,h.2.2.1.1,h.2.2.1.2]
  have hr : role hN r = if mix d then none else some (phase d-c) := by
    simp [role,h.2.2.2.1,h.2.2.2.2]
  refine ⟨⟨hl,hr⟩,?_⟩
  cases hd : mix d with
  | true =>
    simp only [hd,if_true] at hr
    refine ⟨by simp [hl,hr],?_,Or.inr (by simpa [shortSet,hr] using hd)⟩
    intro e le re
    have he : mix e = false ∧ law.select (phase e) c := by simpa [shortSet,hl] using le
    have hf : mix e = true := by simpa [shortSet,hr] using re
    simp [he.1] at hf
  | false =>
    have H := ha hd
    simp only [hd,Bool.false_eq_true,if_false] at hr
    refine ⟨by simpa [hl,hr] using distinct_ends H,?_,Or.inl (by simpa [shortSet,hl,hd] using H.2.1)⟩
    intro e le re
    have a : mix e = false ∧ law.select (phase e) c := by simpa [shortSet,hl] using le
    have b : mix e = false ∧ law.select (phase e) (phase d-c) := by simpa [shortSet,hr] using re
    exact (law.independent (phase e) _ _ a.2 b.2) H.1

#print axioms Registration.edge_marks
#print axioms Registration.old_sum
#print axioms edge_deployment
end ROCore.Registered
