import Bridge.Planes

/-! The dimensions forced by the coordinate basis and exact vertex prices. -/
set_option autoImplicit false
noncomputable section

namespace Comparison
open RO0001

variable {q : ℕ} {X B : Type} (L : Planes q X B)

theorem planeDim (d : B) : Module.finrank L.K ↥(L.plane d) = 2 := by
  have h : LinearIndependent L.K (L.axis d) := by
    let f : Fin 2 → Coord B L.rest := fun i => .inl (d, i)
    exact L.basis.linearIndependent.comp f (by intro i j e; simpa [f] using e)
  rw [Planes.plane, finrank_span_eq_card h, Fintype.card_fin]

theorem lineDim (d : B) (s : Slot q) :
    Module.finrank L.K ↥(L.line d s) = 1 ∧ L.line d s ≤ L.plane d := by
  classical
  have ha (i : Fin 2) : L.axis d i ∈ L.plane d :=
    Submodule.subset_span (Set.mem_range_self i)
  have hg : L.generator d s ≠ 0 ∧ L.generator d s ∈ L.plane d := by
    unfold Planes.generator
    cases L.slope d s with
    | none => exact ⟨L.basis.ne_zero _, ha 1⟩
    | some m =>
      refine ⟨?_, (L.plane d).add_mem (ha 0) ((L.plane d).smul_mem m (ha 1))⟩
      intro h
      have h0 := congrArg (fun w => L.basis.repr w (.inl (d, 0))) h
      simp [Planes.axis, Finsupp.single_apply] at h0
  exact ⟨finrank_span_singleton hg.1,
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg.2)⟩

/-- For every labelled vertex, the price equation forces the same dimension.
The field is nontrivial, so equality of finite cardinal powers reflects exponents. -/
theorem priceDims (x : X) :
    Module.finrank L.K L.V = 2 * Module.finrank L.K ↥(L.P x) + 1 := by
  have hK : 1 < Nat.card L.K := by
    letI := Fintype.ofFinite L.K
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hp := (price_iff_square _ _ _).mp (L.prices x)
  rw [Module.natCard_eq_pow_finrank (K := L.K) (V := L.P x),
      Module.natCard_eq_pow_finrank (K := L.K) (V := L.V), mul_pow, ← L.orderK] at hp
  apply (pow_right_inj₀ (lt_trans Nat.zero_lt_one hK) hK.ne').mp
  rw [pow_succ, Nat.mul_comm 2 _, pow_mul, mul_comm]
  exact hp.symm

end Comparison
