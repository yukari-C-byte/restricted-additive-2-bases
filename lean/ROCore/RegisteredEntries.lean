import ROCore.RegisteredLabels

noncomputable section
namespace ROCore.Registered
open Candidates RO0001 SlotStages
variable {N J : ℕ} {C K A E : Type*} {r : C → ℕ}
    {addr : Fin J → ℤ} {on : Fin (N+1) → Set A} {ω : Fin (N+1) → A}

private def perm {r : ℕ} (e : Fin r ↪ Fin r) : Fin r ≃ Fin r :=
  Equiv.ofBijective e ⟨e.injective,Finite.injective_iff_surjective.mp e.injective⟩

def slotIndex (slots : Option K ≃ Σ c, Fin (r c)) (f : ∀ c, Assignment J (r c)) :
    Fin J × Option K ↪ Choices C J r where
  toFun j := ⟨(slots j.2).1,j.1,(f _ j.1) (slots j.2).2⟩
  inj' := by
    let rev := fun z : Choices C J r => (z.2.1,slots.symm ⟨z.1,(perm (f z.1 z.2.1)).symm z.2.2⟩)
    apply Function.LeftInverse.injective (g := rev)
    rintro ⟨a,s⟩
    change (a,slots.symm ⟨(slots s).1,
      (perm (f _ a)).symm (perm (f _ a) (slots s).2)⟩) = _
    rw [Equiv.symm_apply_apply]; simp

/-- For the N12 input each vertex in a block has one address, line slot and
side. A fixed slot may have a different physical candidate at each address. -/
def entries (F : Family E addr on ω) (clean : Clean addr on ω)
    (pick : Choices C J r ↪ E) (slots : Option K ≃ Σ c, Fin (r c))
    (f : ∀ c, Assignment J (r c)) : Entry K J ↪ Fin (N+1) where
  toFun z := F.pt (pick (slotIndex slots f (z.1,z.2.1))) z.2.2
  inj' := by
    rintro ⟨a,s,u⟩ ⟨b,t,v⟩ h
    have he := different_sites F clean (a₁ := (pick (slotIndex slots f (a,s)),u))
      (a₂ := (pick (slotIndex slots f (b,t)),v)) h
    have hpair := (slotIndex slots f).injective (pick.injective (congrArg Prod.fst he))
    have hside : u=v := congrArg (Prod.snd (α := E)) he
    cases hpair
    rw [hside]

theorem entries_sum (F : Family E addr on ω) (clean : Clean addr on ω)
    (pick : Choices C J r ↪ E) (target : ∀ c a j, F.target (pick ⟨c,a,j⟩) = a)
    (slots : Option K ≃ Σ c, Fin (r c)) (f : ∀ c, Assignment J (r c)) (a : Fin J) (s : Option K) :
    let P := entries F clean pick slots f
    ((P (a,s,false)).val:ℤ) + (P (a,s,true)).val = addr a := by
  intro P
  rw [add_comm ((P (a,s,false)).val:ℤ)]
  exact (F.sum_eq _).trans (congrArg addr (target _ _ _))

theorem entries_cross (F : Family E addr on ω) (clean : Clean addr on ω)
    (pick : Choices C J r ↪ E) (slots : Option K ≃ Σ c, Fin (r c))
    (x : Outcome N) (f : ∀ c, Assignment J (r c))
    (ok : ∀ c, Consistent (rowOf F (classPick pick c)) J (f c) x)
    (a b : Fin J) (hne : a ≠ b) (s : Option K) (u v : Bool) :
    let P := entries F clean pick slots f
    let j : Address N := ⟨(P (a,s,u)).val + (P (b,s,v)).val,by
      have := (P (a,s,u)).isLt; have := (P (b,s,v)).isLt; omega⟩
    x j = true := by
  rcases lt_or_gt_of_ne hne with hab|hba
  · exact ok (slots s).1 a b hab b.isLt (slots s).2 u v
  · let P := entries F clean pick slots f
    have he := ok (slots s).1 b a hba a.isLt (slots s).2 v u
    convert he using 2
    exact Fin.ext (Nat.add_comm ..)

#print axioms entries
#print axioms entries_sum
#print axioms entries_cross
end ROCore.Registered
