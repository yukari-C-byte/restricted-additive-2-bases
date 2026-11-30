import ROCore.Matching
import Mathlib.FieldTheory.Finite.GaloisField

namespace RO0001.Matching
open Function

private noncomputable def lookup {I V : Type*} (e : I ↪ V) (v : V) : Option I := by
  classical
  exact if h : ∃ i, e i = v then some h.choose else none

private theorem lookup_image {I V : Type*} (e : I ↪ V) (i : I) : lookup e (e i) = some i := by
  classical
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  simp [lookup,dif_pos h,e.injective h.choose_spec]

private theorem lookup_spec {I V : Type*} {e : I ↪ V} {v : V} {i : I}
    (h : lookup e v = some i) : e i = v := by
  classical
  unfold lookup at h
  split at h
  next hp => exact Option.some.inj h ▸ hp.choose_spec
  next => contradiction

private noncomputable def groupAt {I V : Type*} (e : I × Bool ↪ V) (v : V) : I ⊕ V :=
  match lookup e v with
  | some (k,_) => Sum.inl k
  | none => Sum.inr v

private noncomputable def modeAt {I V : Type*} (e : I × Bool ↪ V) (v : V) : Bool :=
  match lookup e v with
  | some (_,b) => b
  | none => false

private theorem group_image {I V : Type*} (e : I × Bool ↪ V) (i : I) (b : Bool) :
    groupAt e (e (i,b)) = .inl i := by simp [groupAt,lookup_image]

private theorem mode_image {I V : Type*} (e : I × Bool ↪ V) (i : I) (b : Bool) :
    modeAt e (e (i,b)) = b := by simp [modeAt,lookup_image]

private theorem same_group {I V : Type*} (e : I × Bool ↪ V) {x y : V}
    (ne : x ≠ y) (same : groupAt e x = groupAt e y) :
    ∃ i b, e (i,b) = x ∧ e (i,!b) = y := by
  cases hx : lookup e x with
  | none =>
    cases hy : lookup e y with
    | none => exact False.elim (ne (Sum.inr.inj (by simpa [groupAt,hx,hy] using same : Sum.inr x = (Sum.inr y : I ⊕ V))))
    | some j => rcases j with ⟨j,b⟩; simp [groupAt,hx,hy] at same
  | some i =>
    rcases i with ⟨i,b⟩
    cases hy : lookup e y with
    | none => simp [groupAt,hx,hy] at same
    | some j =>
      rcases j with ⟨j,c⟩
      have hij : i = j := by simpa [groupAt,hx,hy] using same
      subst j
      have hb := lookup_spec hx
      have hc := lookup_spec hy
      have hbc : c ≠ b := fun h => ne (hb.symm.trans (h ▸ hc))
      exact ⟨i,b,hb,by cases b <;> cases c <;> simp_all⟩

/-- An unordered edge can belong to at most one matching. An embedding
from slots × Bool says exactly that the endpoints within a matching are
all distinct. Vertices can occur in arbitrarily many distinct matchings. -/
def EdgeUnique {I D V : Type*} (edge : D → I × Bool ↪ V) : Prop :=
  ∀ d e i j b, edge d (i,false) = edge e (j,b) →
    edge d (i,true) = edge e (j,!b) → d = e

theorem matched_family {K D V : Type u} [Field K] [Finite K] [Finite D] [Finite V]
    (q : ℕ) (hq : Nat.card K = q^2) (edge : D → Option K × Bool ↪ V) (unique : EdgeUnique edge) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Finite A) (P : V → AddSubgroup A),
      (∀ v, (q * Nat.card (P v))^2 = Nat.card A) ∧
      ∀ d (ψ : A), ∃ s, ∃ p ∈ P (edge d (s,false)), ∃ y ∈ P (edge d (s,true)), p+y=ψ := by
  let S : Slots K D V := ⟨fun d => groupAt (edge d),fun d => modeAt (edge d)⟩
  obtain ⟨A,_,_,P,price,cover⟩ := compatible_slots q hq S
  refine ⟨A,inferInstance,inferInstance,P,price,fun d => cover d _ _ (fun i => ?_)⟩
  refine ⟨group_image _ _ _,group_image _ _ _,mode_image _ _ _,mode_image _ _ _,?_⟩
  intro e hed same
  have ne : edge d (i,false) ≠ edge d (i,true) := by
    intro h
    have := (edge d).injective h
    simp at this
  obtain ⟨j,b,h₁,h₂⟩ := same_group (edge e) ne same
  exact hed (unique d e i j b h₁.symm h₂.symm).symm

/-- MC16.5 for every prime power q=p^k. Edges are indexed by Fin(q²+1)
in each matching. The exact square cardinality statement is equivalent to
the stated square-root discount, since q and the group orders are positive. -/
theorem mc16_5 {D V : Type} [Finite D] [Finite V] (p k : ℕ)
    [Fact (Nat.Prime p)] (hk : k ≠ 0)
    (edge : D → Fin ((p^k)^2+1) × Bool ↪ V) (unique : EdgeUnique edge) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A) (P : V → AddSubgroup A),
      (∀ v, ((p^k) * Nat.card (P v))^2 = Nat.card A) ∧
      ∀ d (ψ : A), ∃ i, ∃ x ∈ P (edge d (i,false)), ∃ y ∈ P (edge d (i,true)), x+y=ψ := by
  classical
  let K := GaloisField p (k*2)
  have hK : Nat.card K = (p^k)^2 := by
    rw [GaloisField.card p (k*2) (Nat.mul_ne_zero hk (by decide)),pow_mul]
  letI : Finite K := (Nat.card_pos_iff.mp (by rw [hK]; exact pow_pos (pow_pos (Fact.out : p.Prime).pos _) _)).2
  letI := Fintype.ofFinite K
  let perm : Option K ≃ Fin ((p^k)^2+1) := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,Fintype.card_option,← Nat.card_eq_fintype_card,hK])
  let edge' := fun d => (perm.prodCongr (Equiv.refl Bool)).toEmbedding.trans (edge d)
  have hu : EdgeUnique edge' := fun d e i j b h₁ h₂ => unique d e (perm i) (perm j) b h₁ h₂
  obtain ⟨A,_,_,P,price,cover⟩ := matched_family (p^k) hK edge' hu
  refine ⟨A,inferInstance,inferInstance,P,price,fun d ψ => ?_⟩
  obtain ⟨s,x,hx,y,hy,h⟩ := cover d ψ
  exact ⟨perm s,x,hx,y,hy,h⟩

end RO0001.Matching
#print axioms RO0001.Matching.matched_family
#print axioms RO0001.Matching.mc16_5

