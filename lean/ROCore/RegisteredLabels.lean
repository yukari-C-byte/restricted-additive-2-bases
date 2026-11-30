import ROCore.CandidateRows
import ROCore.Matching

noncomputable section
namespace ROCore.Registered
open RO0001 Matching SlotStages

variable {N : ℕ} {D K : Type*} (len : D → ℕ)

abbrev Entry (K : Type*) (J : ℕ) := Fin J × Option K × Bool

private def lookup {I V : Type*} (p : I ↪ V) (v : V) : Option I := by
  classical
  exact if h : ∃ i, p i = v then some h.choose else none

private theorem lookup_at {I V : Type*} (p : I ↪ V) (i : I) : lookup p (p i) = some i := by
  have h : ∃ j, p j=p i := ⟨i,rfl⟩
  simp [lookup,h,p.injective h.choose_spec]

private theorem lookup_resolve {I V : Type*} (p : I ↪ V) {v : V} {i : I}
    (h : lookup p v = some i) : p i = v := by
  classical
  unfold lookup at h
  split at h
  next H => exact Option.some.inj h ▸ H.choose_spec
  next => contradiction

variable (pt : ∀ d, Entry K (len d) ↪ Fin (N+1))

def labels : Slots K D (Fin (N+1)) where
  group d v := match lookup (pt d) v with
    | some (_,s,_) => .inl s
    | none => .inr v
  high d v := match lookup (pt d) v with
    | some (_,_,b) => b
    | none => false

private theorem agree {d : D} {x y : Fin (N+1)} (hne : x ≠ y)
    (he : (labels len pt).group d x = (labels len pt).group d y) :
    ∃ i j s u v, pt d (i,s,u) = x ∧ pt d (j,s,v) = y := by
  cases hx : lookup (pt d) x with
  | none =>
    cases hy : lookup (pt d) y with
    | none => exact (hne (Sum.inr.inj (by simpa [labels,hx,hy] using he :
          Sum.inr x = (Sum.inr y : Option K ⊕ Fin (N+1))))).elim
    | some t => rcases t with ⟨j,s,v⟩; simp [labels,hx,hy] at he
  | some t =>
    rcases t with ⟨i,s,u⟩
    cases hy : lookup (pt d) y with
    | none => simp [labels,hx,hy] at he
    | some t =>
      rcases t with ⟨j,s',v⟩
      have hh : s = s' := by simpa [labels,hx,hy] using he
      subst s'
      exact ⟨i,j,s,u,v,lookup_resolve _ hx,lookup_resolve _ hy⟩

/-- All occurrences of the same slot in a block share a group. Comparing a
registered physical edge against any other block either repeats its target or
produces one of the cross-sums already placed in the global deletion set. -/
theorem labels_eligible (addr : ∀ d, Fin (len d) → ℕ) (X : Set ℕ)
    (separate : ∀ d e, d ≠ e → ∀ i j, addr d i ≠ addr e j)
    (keep : ∀ d i, addr d i ∉ X)
    (sums : ∀ d i s, (pt d (i,s,false)).val + (pt d (i,s,true)).val = addr d i)
    (cross : ∀ d (i j : Fin (len d)), i ≠ j → ∀ s u v,
      (pt d (i,s,u)).val + (pt d (j,s,v)).val ∈ X)
    (d : D) (i : Fin (len d)) (s : Option K) :
    Eligible (labels len pt) d s (pt d (i,s,false)) (pt d (i,s,true)) := by
  refine ⟨by simp [labels,lookup_at],by simp [labels,lookup_at],by simp [labels,lookup_at],
    by simp [labels,lookup_at],?_⟩
  intro e hed he
  have hne : pt d (i,s,false) ≠ pt d (i,s,true) := by
    intro hh
    have := (pt d).injective hh
    simp at this
  obtain ⟨a,b,t,u,v,hl,hr⟩ := agree len pt hne he
  have hs := sums d i s
  rw [←hl,←hr] at hs
  by_cases hab : a=b
  · subst b
    have huv : u ≠ v := by rintro rfl; exact hne (hl.symm.trans hr)
    apply separate d e hed.symm i a
    rw [←hs,←sums e a t]
    cases u <;> cases v <;> simp_all [Nat.add_comm]
  · exact keep d i (hs ▸ cross e a b hab t u v)

#print axioms labels_eligible
end ROCore.Registered
