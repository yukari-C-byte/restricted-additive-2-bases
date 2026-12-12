import RO0001.Planes

/-! Checks on the relation between the statements in Section 4.
These implications do not supply the mathematical construction. -/
set_option autoImplicit false
namespace RO0001

/-- Application with all slots occupied, as used on pp. 12–13. -/
def Lemma42Filled : Prop :=
  ∀ q : ℕ, IsPrimePow q →
  ∀ (X B : Type) [Finite X] [Finite B] (G : SimpleGraph X)
    (A : Candidates q X B), Blocks.Valid A G → Blocks.filled A →
    ∃ L : Planes q X B, L.serves A ∧
      ∀ d (z : Fin 2 → L.K), ∃ s, (A d s).Nonempty ∧
        ∀ φ : L.V, L.reads d φ = z →
          L.kills d s φ ∧ ∀ e ∈ A d s, L.realizes e φ

theorem to_filled (h : Lemma42) : Lemma42Filled := by
  intro q hq X B _ _ G A ha hf
  obtain ⟨L, hl⟩ := h q hq X B G A ha
  exact ⟨L, hl, L.usable hl hf⟩

namespace Matchings

variable {q : ℕ} {X B : Type} {G : SimpleGraph X} (E : B → Slot q → X × X)

/-- A matching is registered by putting exactly one candidate in each slot. -/
def singles : Candidates q X B := fun d s => {E d s}

theorem singles_filled : Blocks.filled (singles E) :=
  fun d s => ⟨E d s, Finset.mem_singleton_self _⟩

private theorem same_of_touches (e f : X × X) (hne : e.1 ≠ e.2)
    (hu : Edge.touches f e.1) (hv : Edge.touches f e.2) : Edge.same e f := by
  rcases hu with h | h <;> rcases hv with k | k
  · exact False.elim (hne (h.trans k.symm))
  · exact .inl (Prod.ext h k)
  · exact .inr (Prod.ext h k)
  · exact False.elim (hne (h.trans k.symm))

theorem singles_valid (h : Matchings G E) : Blocks.Valid (singles E) G := by
  constructor
  · intro d s e he
    rw [Finset.mem_singleton.mp he]
    exact h.adjacent d s
  · intro d s t e he f hf hne
    obtain rfl := Finset.mem_singleton.mp he
    obtain rfl := Finset.mem_singleton.mp hf
    exact h.disjoint d s t (by intro hst; subst t; exact hne rfl)
  · intro d s e he d' hd hg
    obtain rfl := Finset.mem_singleton.mp he
    have hne := (h.adjacent d s).ne
    rcases hg with heq | ⟨t, ⟨f, hf, hu⟩, ⟨g, hg, hv⟩⟩
    · exact hne heq
    · obtain rfl := Finset.mem_singleton.mp hf
      obtain rfl := Finset.mem_singleton.mp hg
      exact h.noRepeat d d' (Ne.symm hd) s t (same_of_touches _ _ hne hu hv)

end Matchings

/-- Recover both 4.1 conclusions with the same dual space and the same labels. -/
theorem filled_to_41 (h : Lemma42Filled) : Theorem41 := by
  intro q hq X B _ _ G E he
  obtain ⟨L, _, useSlot⟩ := h q hq X B G (Matchings.singles E)
    (Matchings.singles_valid E he) (Matchings.singles_filled E)
  refine ⟨L.V, inferInstance, inferInstance, fun x => (L.P x).toAddSubgroup, L.prices, ?_⟩
  intro d φ
  obtain ⟨s, _, hs⟩ := useSlot d (L.reads d φ)
  exact ⟨s, (hs φ rfl).2 (E d s) (Finset.mem_singleton_self _)⟩

end RO0001
