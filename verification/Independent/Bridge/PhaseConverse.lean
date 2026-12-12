import Bridge.Phase

/-! Recover the rational phase theorem from real probability laws, allowing
arbitrarily small slack. The graph, modulus and all short sets stay fixed
during each approximation. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace Comparison
open ROCore.PhaseTable
open RO0001

def Historical31 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (M : ℕ) (_ : NeZero M) (law : CyclicLaw M), ∀ t, 1 - ε ≤ (law.ordered t : ℝ)

theorem historical31 : Historical31 := ROCore.PhaseTable.universal_phase

variable {M : ℕ} [NeZero M]

/-- Choose positive rational masses above the scaled real masses, with total
at most one. Normalizing them can only increase each mass. -/
theorem rationalWeights (L : PhaseLaw M) (δ : ℝ) (hδ : 0 < δ) (h1 : δ < 1) :
    ∃ w : ZMod M → ℚ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 1 ∧
      ∀ x, (1 - δ) * L.weight x ≤ (w x : ℝ) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have room := div_pos hδ hM
  choose r lower upper using fun x : ZMod M =>
    exists_rat_btwn (lt_add_of_pos_right ((1 - δ) * L.weight x) room)
  have pos (x) : 0 < r x := by
    have hr : (0 : ℝ) < r x :=
      lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr h1.le) (L.nonneg x)) (lower x)
    exact_mod_cast hr
  let S := ∑ x, r x
  have hS : 0 < S := Finset.sum_pos (fun x _ => pos x) Finset.univ_nonempty
  have ht : (S : ℝ) ≤ 1 := by
    unfold S
    rw [Rat.cast_sum]
    calc
      _ ≤ ∑ x, ((1 - δ) * L.weight x + δ / M) :=
        Finset.sum_le_sum fun x _ => (upper x).le
      _ = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, L.normalized, Finset.sum_const,
            Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_div_cancel₀ _ hM.ne']
        ring
  refine ⟨fun x => r x / S, fun x => (div_pos (pos x) hS).le, ?_, ?_⟩
  · simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hS.ne'
  · intro x
    rw [Rat.cast_div]
    apply (le_div_iff₀ (show (0 : ℝ) < S by exact_mod_cast hS)).mpr
    exact (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr h1.le) (L.nonneg x)) ht).trans
      (lower x).le

/-- The pointwise weight bound gives a squared bound for every event
on the two independent draws. -/
theorem scaledDensity (L R : PhaseLaw M) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ x, a * L.weight x ≤ R.weight x) (E : ZMod M → ZMod M → Prop) :
    a ^ 2 * L.density E ≤ R.density E := by
  unfold PhaseLaw.density
  rw [mul_left_comm, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases he : E x y
  · rw [if_pos he, if_pos he, sq, mul_mul_mul_comm]
    exact mul_le_mul (h x) (h y) (mul_nonneg ha (L.nonneg y)) (R.nonneg x)
  · simp [he]

/-- One rational law works simultaneously for all targets of the real law. -/
theorem rationalApprox (L : PhaseLaw M) (δ : ℝ) (hδ : 0 < δ) (h1 : δ < 1) :
    ∃ A : CyclicLaw M, A.edge = L.graph.Adj ∧ A.select = L.short ∧
      (∀ x, (1 - δ) * L.weight x ≤ (A.weight x : ℝ)) ∧
      ∀ t, (1 - δ)^2 * L.density (L.hit t) ≤ (A.ordered t : ℝ) := by
  obtain ⟨w, hn, hs, hw⟩ := rationalWeights L δ hδ h1
  let A : CyclicLaw M := {
    weight := w
    nonnegative := hn
    normalized := hs
    edge := L.graph.Adj
    symmetric := fun _ _ h => h.symm
    irreflexive := L.graph.loopless
    select := L.short
    independent := L.independent
  }
  refine ⟨A, rfl, rfl, hw, fun t => ?_⟩
  rw [← density_ordered A t]
  exact scaledDensity L (phaseLaw A) (1 - δ) (sub_nonneg.mpr h1.le) hw (L.hit t)

/-- Use only the supplied real existence principle at the smaller error δ. -/
theorem reverse31 (h : RO0001.Theorem31) : Historical31 := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := exists_between (lt_min (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) < ε / 4 by positivity))
  obtain ⟨h1, hsmall⟩ := lt_min_iff.mp hd
  obtain ⟨M, hM, L, hL⟩ := h δ hδ
  obtain ⟨A, _, _, _, hA⟩ := rationalApprox L δ hδ h1
  refine ⟨M, hM, A, fun t => ?_⟩
  calc
    1 - ε ≤ (1 - δ)^2 * (1 - δ) := by
      have hr := mul_nonneg (sq_nonneg δ) (show 0 ≤ 3 - δ by linarith)
      nlinarith only [hr, hsmall, hδ]
    _ ≤ (1 - δ)^2 * L.density (L.hit t) :=
      mul_le_mul_of_nonneg_left (hL t).1 (sq_nonneg _)
    _ ≤ (A.ordered t : ℝ) := hA t

/-- A proof of the forward direction parameterized by the historical statement. -/
theorem forward31 (h : Historical31) : RO0001.Theorem31 := by
  intro ε hε
  obtain ⟨M, hM, A, hA⟩ := h ε hε
  refine ⟨M, hM, phaseLaw A, fun t => ?_⟩
  have ht := hA t
  rw [← density_ordered A t] at ht
  refine ⟨ht, ?_⟩
  rw [PhaseLaw.density_hit] at ht
  linarith

theorem iff31 : Historical31 ↔ RO0001.Theorem31 := ⟨forward31, reverse31⟩

end Comparison
