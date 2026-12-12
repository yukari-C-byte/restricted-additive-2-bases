import RO0001.Planes
import ROCore.MatchingFamily

/-! Conversions for §4. The input graph, its blocks, and the vertex set stay fixed. -/

set_option autoImplicit false
noncomputable section

namespace Comparison
open RO0001

variable {q : ℕ} {X B : Type} {G : SimpleGraph X}

section Family

variable {E : B → Slot q → X × X}

private def endpoint (e : X × X) (b : Bool) : X := if b then e.2 else e.1

private theorem touches_endpoint (e : X × X) (b : Bool) :
    Edge.touches e (endpoint e b) := by
  cases b
  · exact .inl rfl
  · exact .inr rfl

/-- Within a matching all endpoint occurrences are distinct. The two occurrences
in one slot are distinct by looplessness of the original graph. -/
def matchingEmbedding (h : Matchings G E) (d : B) : Slot q × Bool ↪ X where
  toFun i := endpoint (E d i.1) i.2
  inj' := by
    rintro ⟨i, b⟩ ⟨j, c⟩ he
    change endpoint (E d i) b = endpoint (E d j) c at he
    have hij : i = j := by
      by_contra hne
      have hc := touches_endpoint (E d j) c
      rw [← he] at hc
      exact h.disjoint d i j hne _ (touches_endpoint _ _) hc
    subst j
    have ne := (h.adjacent d i).ne
    cases b <;> cases c
    · rfl
    · exact (ne he).elim
    · exact (ne he.symm).elim
    · rfl

/-- Both possible orientations are excluded when comparing different blocks. -/
theorem matching_unique (h : Matchings G E) :
    Matching.EdgeUnique (matchingEmbedding h) := by
  intro d d' i j b hl hr
  by_contra hne
  apply h.noRepeat d d' hne i j
  cases b
  · exact .inl (Prod.ext hl hr)
  · exact .inr (Prod.ext hl hr)

/-- Direct application of the historical prime-power theorem. -/
theorem matching41 : RO0001.Theorem41 := by
  intro q hq
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  intro X B _ _ G E h
  obtain ⟨V, addV, finV, P, pr, cover⟩ :=
    Matching.mc16_5 p k hk.ne' (matchingEmbedding h) (matching_unique h)
  refine ⟨V, addV, finV, P, fun x => (price_iff_square _ _ _).mpr (pr x), ?_⟩
  intro d z
  obtain ⟨s, a, ha, b, hb, hab⟩ := cover d z
  exact ⟨s, a, ha, b, hb, hab⟩

end Family

section Alternatives

variable {K : Type} {A : Candidates q X B}

/-- Two candidate incidences at the same vertex of one block must be the
very same record, including the slot index. -/
private theorem record_unique (h : Blocks.Valid A G) {d : B} {s t : Slot q}
    {e f : X × X} {x : X} (he : e ∈ A d s) (hf : f ∈ A d t)
    (hx : Edge.touches e x) (hy : Edge.touches f x) : (s, e) = (t, f) := by
  by_contra hne
  exact h.disjoint d s t e he f hf hne x hx hy

private def label (A : Candidates q X B) (σ : B → (Slot q ≃ Option K))
    (d : B) (x : X) : Option K ⊕ X := by
  classical
  exact if hx : ∃ s, Blocks.incident A d s x then .inl (σ d hx.choose) else .inr x

private theorem label_of_incident (h : Blocks.Valid A G) (σ : B → (Slot q ≃ Option K))
    {d : B} {s : Slot q} {x : X} (hx : Blocks.incident A d s x) :
    label A σ d x = .inl (σ d s) := by
  classical
  have hex : ∃ t, Blocks.incident A d t x := ⟨s, hx⟩
  unfold label
  rw [dif_pos hex]
  obtain ⟨e, he, hxe⟩ := hex.choose_spec
  obtain ⟨f, hf, hxf⟩ := hx
  have hs : hex.choose = s := congrArg Prod.fst (record_unique h he hf hxe hxf)
  rw [hs]

private theorem label_eq_iff (h : Blocks.Valid A G) (σ : B → (Slot q ≃ Option K))
    (d : B) (x y : X) : label A σ d x = label A σ d y ↔ Blocks.sameGroup A d x y := by
  constructor
  · intro heq
    unfold label at heq
    split at heq
    next hx =>
      split at heq
      next hy =>
        have hs : hx.choose = hy.choose := (σ d).injective (Sum.inl.inj heq)
        exact .inr ⟨hx.choose, hx.choose_spec, hs.symm ▸ hy.choose_spec⟩
      next => contradiction
    next =>
      split at heq
      next => contradiction
      next => exact .inl (Sum.inr.inj heq)
  · rintro (rfl | ⟨s, hx, hy⟩)
    · rfl
    · exact (label_of_incident h σ hx).trans (label_of_incident h σ hy).symm

private def isSecond (A : Candidates q X B) (d : B) (x : X) : Prop :=
  ∃ s, ∃ e ∈ A d s, x = e.2

/-- Slot membership induces exactly the historical equality of groups.
All alternatives are eligible at once, including in the presence of empty slots. -/
theorem registration_exact (h : Blocks.Valid A G) (σ : B → (Slot q ≃ Option K)) :
    ∃ S : Matching.Slots K B X,
      (∀ d x y, S.group d x = S.group d y ↔ Blocks.sameGroup A d x y) ∧
      ∀ d s, ∀ e ∈ A d s, Matching.Eligible S d (σ d s) e.1 e.2 := by
  classical
  let S : Matching.Slots K B X := ⟨label A σ, fun d x => decide (isSecond A d x)⟩
  refine ⟨S, label_eq_iff h σ, ?_⟩
  intro d s e he
  have hl : ¬ isSecond A d e.1 := by
    rintro ⟨t, f, hf, hx⟩
    have hef : e = f := congrArg Prod.snd
      (record_unique h he hf (x := e.1) (.inl rfl) (.inr hx))
    exact (h.adjacent d s e he).ne (hx.trans (congrArg Prod.snd hef.symm))
  have hr : isSecond A d e.2 := ⟨s, e, he, rfl⟩
  refine ⟨label_of_incident h σ ⟨e, he, .inl rfl⟩,
    label_of_incident h σ ⟨e, he, .inr rfl⟩, decide_eq_false hl, decide_eq_true hr, ?_⟩
  intro d' hd' heq
  exact h.separate d s e he d' hd' ((label_eq_iff h σ d' e.1 e.2).mp heq)

/-- Input for Matching.private_slots, retaining a single table for all blocks. -/
theorem registration (h : Blocks.Valid A G) (σ : B → (Slot q ≃ Option K)) :
    ∃ S : Matching.Slots K B X,
      ∀ d s, ∀ e ∈ A d s, Matching.Eligible S d (σ d s) e.1 e.2 := by
  obtain ⟨S, _, hel⟩ := registration_exact h σ
  exact ⟨S, hel⟩

end Alternatives
end Comparison
