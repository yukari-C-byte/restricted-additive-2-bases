import Bridge.Registration

/-! Reverse input and output conversions for Theorem 4.1. -/

set_option autoImplicit false
namespace Comparison
open RO0001

/-- Full telescope and conclusion of RO0001.Matching.mc16_5. -/
def Historical41 : Prop :=
  ∀ {D V : Type} [Finite D] [Finite V] (p k : ℕ) [Fact (Nat.Prime p)], k ≠ 0 →
  ∀ edge : D → Fin ((p ^ k) ^ 2 + 1) × Bool ↪ V, Matching.EdgeUnique edge →
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A) (P : V → AddSubgroup A),
      (∀ v, ((p ^ k) * Nat.card (P v)) ^ 2 = Nat.card A) ∧
      ∀ d (ψ : A), ∃ i, ∃ x ∈ P (edge d (i, false)), ∃ y ∈ P (edge d (i, true)), x + y = ψ

theorem historical41 : Historical41 := @Matching.mc16_5

/-- Use each endpoint embedding as given. The complete graph permits every
distinct pair, and only the prescribed pairs enter the covering conclusion. -/
theorem reverse41 (h : RO0001.Theorem41) : Historical41 := by
  intro D V _ _ p k hp hk edge unique
  have hq : IsPrimePow (p ^ k) :=
    (isPrimePow_nat_iff _).mpr ⟨p, k, hp.out, Nat.pos_of_ne_zero hk, rfl⟩
  let E : D → Slot (p ^ k) → V × V :=
    fun d i => (edge d (i, false), edge d (i, true))
  have atEnd (d : D) (i : Slot (p ^ k)) (v : V) (hv : Edge.touches (E d i) v) :
      ∃ b : Bool, v = edge d (i, b) := by
    rcases hv with hv | hv
    · exact ⟨false, hv⟩
    · exact ⟨true, hv⟩
  have valid : Matchings (⊤ : SimpleGraph V) E := by
    constructor
    · intro d i
      apply (SimpleGraph.top_adj _ _).mpr
      intro he
      have hb : false = true := congrArg Prod.snd ((edge d).injective
        (show edge d (i, false) = edge d (i, true) from he))
      contradiction
    · intro d i j hij v hi hj
      obtain ⟨b, hb⟩ := atEnd d i v hi
      obtain ⟨c, hc⟩ := atEnd d j v hj
      exact hij (congrArg Prod.fst ((edge d).injective (hb.symm.trans hc)))
    · intro d d' hne i j he
      apply hne
      rcases he with he | he
      · exact unique d d' i j false (congrArg Prod.fst he) (congrArg Prod.snd he)
      · exact unique d d' i j true (congrArg Prod.fst he) (congrArg Prod.snd he)
  obtain ⟨A, addA, finA, P, pr, cover⟩ := h (p ^ k) hq V D ⊤ E valid
  refine ⟨A, addA, finA, P, fun v => (price_iff_square _ _ _).mp (pr v), ?_⟩
  intro d ψ
  obtain ⟨i, x, hx, y, hy, he⟩ := cover d ψ
  exact ⟨i, x, hx, y, hy, he⟩

end Comparison
