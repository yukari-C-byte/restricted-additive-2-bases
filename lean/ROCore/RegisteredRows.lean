import ROCore.RegisteredStock
import ROCore.SampledSeed

noncomputable section
namespace ROCore.Registered
open Candidates Sampled PhaseTable PhaseSampling RO0001 SlotStages Matching

variable {M W N k : ℕ} [NeZero M] {K D : Type}

private def rowEmbedding (hN : N+1=W*M) (tag : Bool) : ZMod M × window W ↪ Vertex N :=
  ⟨fun j => flagSite hN (tag,j),fun _ _ e => congrArg Prod.snd ((flagSite hN).injective e)⟩

/-- The old rows used by the lift contain exactly the occupied entities of
the original draw, including when both rows occupy the same old position. -/
def occupied (hN : N+1=W*M) (ω : Site M W → Bool) (tag : Bool) : Finset (Vertex N) :=
  (realized (rowTest tag) ω).map (rowEmbedding hN tag)

theorem occupied_card (hN : N+1=W*M) (ω : Site M W → Bool) (tag : Bool) :
    (occupied hN ω tag).card = (realized (rowTest tag) ω).card := Finset.card_map _

theorem mem_occupied (hN : N+1=W*M) (ω : Site M W → Bool) (tag : Bool) (v : Vertex N) :
    v ∈ occupied hN ω tag ↔ (readSite hN v).1 = tag ∧ ω (readSite hN v) = true := by
  constructor
  · intro hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
    change ((flagSite hN).symm (flagSite hN (tag,j))).1 = _ ∧
      ω ((flagSite hN).symm (flagSite hN (tag,j))) = true
    simpa only [Equiv.symm_apply_apply,true_and] using (row_mem tag ω j).mp hj
  · rintro ⟨ht,ho⟩
    let j := readSite hN v
    have h : (tag,j.2) = j := Prod.ext ht.symm rfl
    exact Finset.mem_map.mpr ⟨j.2,(row_mem tag ω j.2).mpr ((congrArg ω h).trans ho),
      (congrArg (flagSite hN) h).trans ((flagSite hN).apply_symm_apply v)⟩

theorem oldSite_bounds (hN : N+1=W*M) (v : Vertex N) : oldSite hN v ∈ RO.J N := by
  let j := readSite hN v
  let i := physicalEquiv hN j.2
  have he : (i.val:ℤ) = oldSite hN v := physical_value hN j.2.1 j.2.2
  rw [←he]
  have hi := i.isLt
  exact Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _,by omega⟩

def phaseLabel (hN : N+1=W*M) (v : Vertex N) : ℕ := (readSite hN v).2.1.val+1

theorem phaseLabel_bounds (hN : N+1=W*M) (v : Vertex N) :
    0 < phaseLabel hN v ∧ phaseLabel hN v ≤ M := by
  exact ⟨Nat.succ_pos _,(readSite hN v).2.1.val_lt⟩

variable {hN : N+1=W*M} {ω : Site M W → Bool} {x : Outcome (2*N+1)}

/-- The stock of real registered edges, specialized to the exact row
membership and positive phase labels of the coarse seed. -/
theorem row_stock (blocks : D → DrawBlock K hN ω)
    (table : ∀ d, Registration (blocks d) x)
    (separate : ∀ d e, d ≠ e → ∀ i j, (blocks d).addr i ≠ (blocks e).addr j)
    (law : CyclicLaw M) (mix : D → Bool) (phase : D → ZMod M)
    (colors : ZMod M ↪ Fin k) (d : D)
    (marked : Marked (blocks d) (mix d) (phase d))
    (valid : ∀ c, 0 < (blocks d).quota c → mix d = false → allowed law (phase d) c)
    (s : ℤ) (here : ∃ i, (((blocks d).addr i).val:ℤ)/2 = s)
    (previous : mix d = false → ∃ i, (((blocks d).addr i).val:ℤ)/2 = s-M) :
    let A := occupied hN ω false
    let B := occupied hN ω true
    Deployment.Stock (registeredSlots blocks table) (shortSet law hN mix phase)
      (fun v => (role hN v).map colors) (oldSite hN) M s (fun l r =>
        if mix d then (l∈A ∧ r∈B) ∨ (r∈A ∧ l∈B)
        else l∈A ∧ r∈A ∧ phaseLabel hN l ≠ phaseLabel hN r) := by
  obtain ⟨e,L,R,ne,supply⟩ := registered_stock blocks table separate law mix phase colors
    d marked valid s here previous
  refine ⟨e,L,R,ne,?_⟩
  intro j carry hc
  obtain ⟨l,r,eligible,⟨c,hm,hc'⟩,sum,top,safe,touch⟩ := supply j carry hc
  refine ⟨l,r,eligible,?_,sum,top,safe,touch⟩
  have hl := (mem_occupied hN ω false l).mpr ⟨hm.2.2.1.1,hm.1⟩
  have hr := (mem_occupied hN ω (mix d) r).mpr ⟨hm.2.2.2.1,hm.2.1⟩
  cases hd : mix d with
  | true => simpa only [hd,if_true] using Or.inl (And.intro hl (hd ▸ hr))
  | false =>
    simp only [hd,Bool.false_eq_true,if_false]
    refine ⟨hl,hd ▸ hr,?_⟩
    intro eq
    have he : c.val = (phase d-c).val := by simpa [phaseLabel,hm.2.2.1.2,hm.2.2.2.2] using eq
    exact distinct_ends (hc' hd) ((ZMod.val_injective M) he)

#print axioms occupied_card
#print axioms mem_occupied
#print axioms oldSite_bounds
#print axioms phaseLabel_bounds
#print axioms row_stock
end ROCore.Registered
