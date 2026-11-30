import ROCore.Matching
import ROCore.Recovery
import Mathlib.Algebra.Field.ZMod

noncomputable section
namespace ROCore.PrivateCoordinates
open RO0001 RO0001.Matching RO0001.Discount

abbrev Labels (p n f : ℕ) := Fin n → Fin f → ZMod p

/-- Each private K-plane occupies two disjoint blocks of prime-field digits.
Fix only those digits to select the slot. Every eligible pair in that slot
then realizes every completion of the other digits, with one subgroup per vertex. -/
theorem coordinate_slots {K D V : Type} [Field K] [Finite K] [Finite D] [Finite V]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (q : ℕ) (hq : Nat.card K = q^2) (S : Slots K D V) :
    ∃ n f : ℕ, ∃ loc : D ⊕ D ↪ Fin n, ∃ H : V → AddSubgroup (Labels p n f),
      (∀ v, (q*Nat.card (H v))^2 = p^(f*n)) ∧
      ∀ d (a b : Fin f → ZMod p), ∃ slot : Option K,
        ∀ l r, Eligible S d slot l r → ∀ ψ : Labels p n f,
          ψ (loc (.inl d)) = a → ψ (loc (.inr d)) = b →
          ∃ x ∈ H l, ∃ y ∈ H r, x+y=ψ := by
  classical
  obtain ⟨W,_,_,_,P,A,B,price,indep,covers⟩ := private_slots q hq S
  letI : Finite W := Module.finite_of_finite K
  let vec := Sum.elim A B
  have hi : LinearIndepOn K id (Set.range vec) := indep.linearIndepOn_id
  let I := hi.extend (Set.subset_univ _)
  letI := Fintype.ofFinite I
  let perm := Fintype.equivFin I
  let pick (d : D ⊕ D) : I := ⟨vec d,hi.subset_extend _ (Set.mem_range_self d)⟩
  let loc : D ⊕ D ↪ Fin (Fintype.card I) :=
    ⟨fun i => perm (pick i),fun i j h => indep.injective (congrArg Subtype.val (perm.injective h))⟩
  let base := (Basis.extend hi).reindex perm
  have atLoc (i : D ⊕ D) : base (loc i) = vec i := by
    change (Basis.extend hi).reindex perm (perm (pick i)) = _
    rw [Basis.reindex_apply,Equiv.symm_apply_apply,Basis.extend_apply_self]
  letI : Module.Finite (ZMod p) K := Module.Finite.of_finite
  let digits := (Module.finBasis (ZMod p) K).equivFun
  let n := Fintype.card I
  let f := Module.finrank (ZMod p) K
  let e : Module.Dual K W ≃+ Labels p n f :=
    (base.constr (M' := K) K).symm.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => digits.toAddEquiv)
  have readAt (ψ : Module.Dual K W) (i : D ⊕ D) : e ψ (loc i) = digits (ψ (vec i)) := by
    change digits (ψ (base (loc i))) = _
    rw [atLoc]
  let H := fun v => (P v).toAddSubgroup.map e.toAddMonoidHom
  refine ⟨n,f,loc,H,?_,?_⟩
  · intro v
    have eqc := Nat.card_congr ((P v).toAddSubgroup.equivMapOfInjective e.toAddMonoidHom e.injective).toEquiv
    change Nat.card (P v) = Nat.card (H v) at eqc
    rw [←eqc,price,Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card]
    simp [Labels,Fintype.card_fun,pow_mul]
  · intro d a b
    obtain ⟨s,hs⟩ := Recovery.projective_cover (digits.symm a) (digits.symm b)
    refine ⟨s,fun l r he ψ hA hB => ?_⟩
    let φ := e.symm ψ
    have read (i) : φ (vec i) = digits.symm (ψ (loc i)) := by
      apply digits.injective
      rw [digits.apply_symm_apply,← readAt,e.apply_symm_apply]
    have ha : φ (A d) = digits.symm a := (read (.inl d)).trans (congrArg digits.symm hA)
    have hb : φ (B d) = digits.symm b := (read (.inr d)).trans (congrArg digits.symm hB)
    have kill : φ (lineVector (A d) (B d) s) = 0 := by
      cases s with
      | none => exact hb.trans hs
      | some t => simpa only [lineVector,map_add,map_smul,ha,hb,smul_eq_mul,mul_comm t] using hs
    obtain ⟨x,hx,y,hy,h⟩ := covers d s l r he φ kill
    exact ⟨e x,⟨x,hx,rfl⟩,e y,⟨y,hy,rfl⟩,(map_add e x y).symm.trans ((congrArg e h).trans (e.apply_symm_apply ψ))⟩

#print axioms coordinate_slots
end ROCore.PrivateCoordinates
