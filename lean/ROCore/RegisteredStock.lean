import ROCore.RegisteredRoles
import ROCore.BlockStock

noncomputable section
namespace ROCore.Registered
open Candidates Sampled PhaseTable PhaseSampling RO0001 SlotStages Recovery

variable {M W N k : ℕ} [NeZero M] {K D : Type}
variable {hN : N+1=W*M} {ω : Site M W → Bool} {x : Outcome (2*N+1)}

/-- Produce the actual supply used by the first integer amplification.
Only outer blocks require a second address. The two backup addresses carry
the same ordered top roles at every slot. -/
theorem registered_stock (blocks : D → DrawBlock K hN ω)
    (table : ∀ d, Registration (blocks d) x)
    (separate : ∀ d e, d ≠ e → ∀ i j, (blocks d).addr i ≠ (blocks e).addr j)
    (law : CyclicLaw M) (mix : D → Bool) (phase : D → ZMod M)
    (colors : ZMod M ↪ Fin k) (d : D)
    (marked : Marked (blocks d) (mix d) (phase d))
    (valid : ∀ c, 0 < (blocks d).quota c → mix d = false → allowed law (phase d) c)
    (s : ℤ) (here : ∃ i, (((blocks d).addr i).val:ℤ)/2 = s)
    (previous : mix d = false → ∃ i, (((blocks d).addr i).val:ℤ)/2 = s-M) :
    Deployment.Stock (registeredSlots blocks table) (shortSet law hN mix phase)
      (fun v => (role hN v).map colors) (oldSite hN) M s (fun l r =>
        ∃ c, edgeMarks hN ω (mix d) (phase d) c l r ∧ (mix d = false → allowed law (phase d) c)) := by
  let col := fun j : Option K => ((blocks d).slots j).1
  let L := fun j => some (colors (col j))
  let R := fun j => if mix d then none else some (colors (phase d-col j))
  have ok j := valid (col j) (Nat.zero_lt_of_lt ((blocks d).slots j).2.isLt)
  refine ⟨d,L,R,?_,?_⟩
  · intro j
    cases hd : mix d with
    | false =>
      intro h
      apply distinct_ends (ok j hd)
      exact colors.injective (Option.some.inj (by simpa only [L,R,hd,Bool.false_eq_true,if_false] using h))
    | true => simp [L,R,hd]
  · intro j c hc
    obtain ⟨i,hi⟩ : ∃ i, (((blocks d).addr i).val:ℤ)/2 = s-M*bit c := by
      cases c with
      | false => simpa [bit] using here
      | true =>
        have hd : mix d = false := by
          cases he : mix d with
          | false => rfl
          | true => simp [R,he] at hc
        simpa [bit] using previous hd
    let l := (table d).point (i,j,false)
    let r := (table d).point (i,j,true)
    have hm : edgeMarks hN ω (mix d) (phase d) (col j) l r := (table d).edge_marks marked i j
    obtain ⟨⟨hl,hr⟩,_,safe,touch⟩ := edge_deployment law mix phase hm (ok j)
    refine ⟨l,r,registered_eligible blocks table separate d i j,⟨col j,hm,ok j⟩,
      ((table d).old_sum marked i j).trans hi,Or.inl ⟨by simp [hl,L],?_⟩,safe,touch⟩
    cases hd : mix d <;> simp [hr,R,hd]

#print axioms registered_stock
end ROCore.Registered
