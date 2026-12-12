import Bridge.Geometry

/-! Recover the proof-level equality in Lemma 4.2 from coverage and the exact prices. -/
set_option autoImplicit false
namespace Comparison
open RO0001 Module

variable {q : ℕ} {X B : Type}

theorem exactEdge (L : Planes q X B) {A : Candidates q X B} (h : L.serves A)
    (d : B) (s : Slot q) (e : X × X) (he : e ∈ A d s) :
    L.P e.1 ⊔ L.P e.2 = (L.line d s).dualAnnihilator := by
  have incl : (L.line d s).dualAnnihilator ≤ L.P e.1 ⊔ L.P e.2 := by
    intro φ hφ
    exact Submodule.mem_sup.mpr (h.1 d s e he φ ((L.kills_iff d s φ).mpr hφ))
  apply (Submodule.eq_of_le_of_finrank_le incl _).symm
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (L.P e.1) (L.P e.2)
  have hcod := Subspace.finrank_add_finrank_dualAnnihilator_eq (L.line d s)
  have ha := priceDims L e.1
  have hb := priceDims L e.2
  have hd : finrank L.K L.V = finrank L.K L.W := Subspace.dual_finrank_eq
  have hline := (lineDim L d s).1
  omega

/-- Given any priced vertex, the dimensions and simultaneous annihilators are forced. -/
theorem exact_nonempty (L : Planes q X B) {A : Candidates q X B} (hl : L.serves A)
    (x : X) : L.exactConstruction A := by
  let U := fun y => (L.P y).dualCoannihilator
  have hd : finrank L.K L.V = finrank L.K L.W := Subspace.dual_finrank_eq
  have hx := priceDims L x
  refine ⟨finrank L.K (L.P x), U, hd.symm.trans hx, hx, ?_, planeDim L, lineDim L, ?_⟩
  · intro y
    have h := priceDims L y
    have hy := Subspace.finrank_add_finrank_dualCoannihilator_eq (L.P y)
    unfold U
    exact ⟨by omega, by omega, Subspace.dualCoannihilator_dualAnnihilator_eq.symm⟩
  · intro d s e he
    have edge := exactEdge L hl d s e he
    constructor
    · unfold U
      rw [← Submodule.dualCoannihilator_sup_eq,edge,
        Subspace.dualAnnihilator_dualCoannihilator_eq]
    · intro φ
      rw [L.kills_iff,← edge,Submodule.mem_sup]
      rfl

/-- If X is empty use the single isolated vertex case to choose the space,
then forget its label. No nonemptiness restriction is imposed on X or B. -/
theorem to_exact42 (h : Lemma42) : Lemma42Exact := by
  intro q hq X B _ _ G A ha
  cases isEmpty_or_nonempty X with
  | inr hx =>
    obtain ⟨L,hl⟩ := h q hq X B G A ha
    exact ⟨L, exact_nonempty L hl hx.some⟩
  | inl hx =>
    let E : Candidates q Unit B := fun _ _ => ∅
    have hv : Blocks.Valid E ⊥ := by constructor <;> simp [E]
    obtain ⟨M, hm⟩ := h q hq Unit B ⊥ E hv
    obtain ⟨n,_,h1,h2,_,_,_,_⟩ := exact_nonempty M hm ()
    let L : Planes q X B :=
      { K := M.K, orderK := M.orderK, W := M.W, rest := M.rest, basis := M.basis,
        slope := M.slope, P := fun _ => M.P (), prices := fun _ => M.prices () }
    exact ⟨L,n,fun _ => ⊥,h1,h2,fun x => isEmptyElim x,planeDim L,lineDim L,
      fun _ _ e => isEmptyElim e.1⟩

theorem exact42 : Lemma42Exact := to_exact42 planes42

theorem exact_iff_42 : Lemma42Exact ↔ Lemma42 := ⟨exact_to_42, to_exact42⟩

end Comparison
