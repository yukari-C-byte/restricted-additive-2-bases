import ROCore.Specialization
import Mathlib.Data.Fintype.EquivFin

namespace RO0001.MatchingSlopes
open Polynomial RO0001.Specialization

/-- A finite field admits a strictly larger finite extension. We exclude
all nonzero elements of the base by linear factors and exclude zero through
the specialization certificate itself. -/
private theorem larger (K : Type u) [Field K] [Finite K] :
    ∃ (L : Type u) (_ : Field L) (_ : Finite L) (_ : K →+* L),
      Nat.card K < Nat.card L := by
  classical
  letI := Fintype.ofFinite K
  let ks := (Finset.univ : Finset K).erase 0
  let ps := ks.toList.map (fun k => X - C k)
  obtain ⟨L,_,_,ι,t,ht,avoid⟩ := finite_parameter ps (by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    have h : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_toList.mp hk)).1
    simpa using h)
  letI := Fintype.ofFinite L
  refine ⟨L,inferInstance,inferInstance,ι,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_of_not_mem ι ι.injective (b := t)
  rintro ⟨k,rfl⟩
  by_cases hk : k = 0
  · simp [hk] at ht
  · have hp : X - C k ∈ ps := List.mem_map.mpr ⟨k,by simp [ks,hk],rfl⟩
    simpa [eval₂_sub] using avoid _ hp

private theorem room (K : Type u) [Field K] [Finite K] (n : ℕ) :
    ∃ (L : Type u) (_ : Field L) (_ : Finite L) (_ : K →+* L), Nat.card K+n ≤ Nat.card L := by
  induction n with
  | zero => exact ⟨K,inferInstance,inferInstance,RingHom.id K,by simp⟩
  | succ n ih =>
    obtain ⟨L,_,_,ι,hL⟩ := ih
    obtain ⟨E,_,_,κ,hE⟩ := larger L
    exact ⟨E,inferInstance,inferInstance,κ.comp ι,by omega⟩

def w {K L : Type*} [Field K] [Field L] (ι : K →+* L) (θ : L) : Option K → L
  | none => 1
  | some k => θ + ι k

def z {K L : Type*} [Field L] : Option K → L
  | none => 0
  | some _ => 1

/-- The projective slots and all unpaired vertex groups have distinct
slopes in a finite coefficient field. The two vectors (θ,1),(1,0) generate
the plane of the slots, in the order used by Discount.lineVector. -/
theorem slope_field (K : Type u) [Field K] [Finite K] (V : Type*) [Finite V] :
    ∃ (L : Type u) (_ : Field L) (_ : Finite L) (ι : K →+* L) (θ : L)
      (s : Option K ⊕ V → L), Function.Injective s ∧
      (∀ k, w ι θ k ≠ 0) ∧ ∀ k, s (.inl k) * w ι θ k = z k := by
  classical
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite V
  obtain ⟨L,_,_,ι,hcard⟩ := room K (Fintype.card V+1)
  letI := Fintype.ofFinite L
  simp only [Nat.card_eq_fintype_card] at hcard
  obtain ⟨θ,hθ⟩ : ∃ θ : L, θ ∉ Set.range ι := by
    by_contra! h
    have hs : Function.Surjective ι := h
    have := Fintype.card_le_of_surjective ι hs
    omega
  have good (k : Option K) : w ι θ k ≠ 0 := by
    cases k with
    | none => exact one_ne_zero
    | some k =>
      intro hk
      apply hθ
      exact ⟨-k,by rw [map_neg]; apply (eq_neg_of_add_eq_zero_left (a := θ) (b := ι k) hk).symm⟩
  let slope := fun k => z k / w ι θ k
  have inj : Function.Injective slope := by
    rintro ( _ | x ) ( _ | y ) h
    · rfl
    · exact False.elim (good (some y) (by simpa [slope,z,w] using h.symm))
    · exact False.elim (good (some x) (by simpa [slope,z,w] using h))
    · simp only [slope,z,w,one_div,inv_inj,add_right_inj] at h
      exact congrArg some (ι.injective h)
  let S := Set.range slope
  letI := Fintype.ofFinite S
  letI := Fintype.ofFinite (↥Sᶜ : Type _)
  have hrem : Fintype.card V ≤ Fintype.card (↥Sᶜ : Type _) := by
    rw [Fintype.card_compl_set,Set.card_range_of_injective inj,Fintype.card_option]
    omega
  obtain ⟨extra⟩ := Function.Embedding.nonempty_of_card_le hrem
  let all := Sum.elim slope (fun v => (extra v).val)
  refine ⟨L,inferInstance,inferInstance,ι,θ,all,?_,good,fun k => ?_⟩
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (inj h)
    · exact False.elim ((extra y).property ⟨x,h⟩)
    · exact False.elim ((extra x).property ⟨y,h.symm⟩)
    · exact congrArg Sum.inr (extra.injective (Subtype.ext h))
  · exact div_mul_cancel₀ _ (good k)

end RO0001.MatchingSlopes
#print axioms RO0001.MatchingSlopes.slope_field

