import Bridge.Registration
import SPEC

/-! Lemma 4.2. Keep the basis and the vertex family from one private_slots witness. -/
set_option autoImplicit false
noncomputable section
namespace Comparison
open RO0001

private def privateIndex (B : Type) : B ⊕ B ≃ B × Fin 2 where
  toFun := Sum.elim (fun d => (d,0)) (fun d => (d,1))
  invFun z := if z.2 = 0 then .inl z.1 else .inr z.1
  left_inv := by rintro (d|d) <;> simp
  right_inv := by rintro ⟨d,i⟩; fin_cases i <;> rfl

/-- Extend all private vectors *together*, reindexing only the remaining dimensions. -/
theorem commonBasis {B K W : Type} [Field K] [AddCommGroup W] [Module K W] [Finite W]
    (a b : B → W) (hi : LinearIndependent K (Sum.elim a b)) :
    ∃ (r : ℕ) (basis : Basis (Coord B r) K W),
      ∀ d, basis (.inl (d,0)) = a d ∧ basis (.inl (d,1)) = b d := by
  classical
  let R := Basis.sumExtendIndex hi
  letI := Fintype.ofFinite R
  let σ := Equiv.sumCongr (privateIndex B) (Fintype.equivFin R)
  let basis := (Basis.sumExtend hi).reindex σ
  have value (i : B ⊕ B) :
      basis (σ (.inl i)) = Sum.elim a b i := by
    unfold basis
    rw [Basis.reindex_apply,Equiv.symm_apply_apply]
    unfold Basis.sumExtend
    rw [Basis.reindex_apply,Basis.extend_apply_self]
    rfl
  exact ⟨_,basis,fun d => ⟨value (.inl d),value (.inr d)⟩⟩

/-- Transport the arbitrary-candidate statement over a given field of order q². -/
theorem privateOver {q : ℕ} {X B K : Type} [Finite X] [Finite B] [Field K] [Finite K]
    {G : SimpleGraph X} {A : Candidates q X B}
    (hK : Nat.card K = q^2) (h : Blocks.Valid A G) :
    ∃ L : Planes q X B, L.serves A := by
  classical
  letI := Fintype.ofFinite K
  let σ : B → (Slot q ≃ Option K) := fun _ => Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,Fintype.card_option,← Nat.card_eq_fintype_card,hK])
  obtain ⟨S, eligible⟩ := registration h σ
  obtain ⟨W,addW,moduleW,fd,P,a,b,price,hi,cover⟩ :=
    Matching.private_slots q hK S
  letI : Finite W := Module.finite_of_finite K
  letI : Finite (Module.Dual K W) := Module.finite_of_finite K
  obtain ⟨r,base,axes⟩ := commonBasis a b hi
  let L : Planes q X B :=
    { K := K, orderK := hK, W := W, rest := r, basis := base, slope := σ,
      P := P, prices := fun x => (price_iff_square _ _ _).mpr (price x) }
  have key (d : B) (s : Slot q) :
      L.generator d s = Discount.lineVector (a d) (b d) (σ d s) := by
    rw [← (axes d).1,← (axes d).2]
    change L.generator d s =
      Discount.lineVector (L.axis d 0) (L.axis d 1) (L.slope d s)
    unfold Planes.generator
    cases L.slope d s <;> rfl
  have each : ∀ d s, ∀ e ∈ A d s, ∀ φ : L.V, L.kills d s φ → L.realizes e φ := by
    intro d s e he φ hk
    apply cover d (σ d s) e.1 e.2 (eligible d s e he) φ
    rw [← key]
    exact hk
  refine ⟨L,each,L.pick,?_⟩
  intro d z φ hr
  have hk := L.pick_kills d z φ hr
  exact ⟨hk,fun e he => each d _ e he φ hk⟩

theorem planes42 : RO0001.Lemma42 := by
  intro q hq
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff q).mp hq
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let K := GaloisField p (k*2)
  have hc : Nat.card K = (p^k)^2 := by
    rw [GaloisField.card p (k*2) (Nat.mul_ne_zero hk.ne' (by decide)),pow_mul]
  letI : Finite K := (Nat.card_pos_iff.mp
    (by rw [hc]; exact pow_pos (pow_pos hp.pos _) _)).2
  intro X B _ _ G A h
  exact privateOver hc h

theorem filled42 : RO0001.Lemma42Filled := to_filled planes42

/-- Second route to the price and coverage theorem, through the frozen implication. -/
theorem matching41ViaPlanes : RO0001.Theorem41 := filled_to_41 filled42

end Comparison
