import ROCore.SlotHall
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ConditionalProbability

/-! Product-law exposure of the four physical cross-sums for every old edge.
The old matching may be fixed after a finite history of discard bits. -/
noncomputable section
namespace RO0001.SlotExposure
open MeasureTheory Set

variable {A E : Type*} [Fintype A]

def hit (t : Finset A) : Set (A → Bool) := {x | ∀ j ∈ t, x j = true}

private abbrev box (b : A → Set Bool) := Set.univ.pi b

private theorem real_box (μ : A → Measure Bool) [∀ j, IsProbabilityMeasure (μ j)]
    (b : A → Set Bool) :
    (Measure.pi μ).real (box b) = ∏ j, (μ j).real (b j) := by
  simp only [box, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]

/-- Joint probability of an exposed history and any finite rectangle of missing
edges. Coordinate restrictions in the past can be arbitrary, as long as every
bit tested by these edges is fresh. This identity also covers a null history. -/
theorem missing_joint (μ : A → Measure Bool) [∀ j, IsProbabilityMeasure (μ j)]
    (tests : E → Finset A)
    (disj : ∀ i k, i ≠ k → Disjoint (tests i) (tests k))
    (s : Finset E) (b : A → Set Bool)
    (fresh : ∀ i ∈ s, ∀ j ∈ tests i, b j = univ) :
    (Measure.pi μ).real (Set.univ.pi b ∩ ⋂ i ∈ s, (hit (tests i))ᶜ) =
    (Measure.pi μ).real (Set.univ.pi b) *
      ∏ i ∈ s, (1 - ∏ j ∈ tests i, (μ j).real {true}) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert i s hi ih =>
    let t := tests i
    let b' := fun j => if j ∈ t then ({true} : Set Bool) else b j
    have fresh' (k) (hk : k ∈ s) (j) (hj : j ∈ tests k) : b' j = univ := by
      have hne : k ≠ i := fun he => hi (he ▸ hk)
      have hn := Finset.disjoint_left.mp (disj k i hne) hj
      simp [b', t, hn, fresh k (Finset.mem_insert_of_mem hk) j hj]
    have old := ih b (fun k hk => fresh k (Finset.mem_insert_of_mem hk))
    have new := ih b' fresh'
    have hb : (Measure.pi μ).real (box b') =
        (Measure.pi μ).real (box b) * ∏ j ∈ t, (μ j).real {true} := by
      rw [real_box, real_box, ← Fintype.prod_ite_mem t, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j ∈ t
      · simp only [b', if_pos h, fresh i (Finset.mem_insert_self _ _) j h,
          measureReal_univ_eq_one, one_mul]
      · simp [b', h]
    have he : box b ∩ hit t = box b' := by
      ext x
      change ((∀ j ∈ (univ : Set A), x j ∈ b j) ∧ ∀ j ∈ t, x j = true) ↔
        ∀ j ∈ (univ : Set A), x j ∈ b' j
      simp only [mem_univ, forall_const]
      constructor
      · rintro ⟨hx,ht⟩ j
        by_cases hj : j ∈ t <;> simp [b', hj, hx, ht]
      · intro hx
        constructor
        · intro j
          by_cases hj : j ∈ t
          · simp [fresh i (Finset.mem_insert_self _ _) j hj]
          · simpa [b',hj] using hx j
        · intro j hj
          simpa [b',hj] using hx j
    let D := ⋂ k ∈ s, (hit (tests k))ᶜ
    have split := measureReal_diff_add_inter (μ := Measure.pi μ) (s := box b ∩ D)
      (Set.toFinite (hit t)).measurableSet
    have he₁ : (box b ∩ D) \ hit t = box b ∩ ⋂ k ∈ insert i s, (hit (tests k))ᶜ := by
      ext x
      simp [D, t, and_assoc, and_left_comm, and_comm]
    have he₂ : (box b ∩ D) ∩ hit t = box b' ∩ D := by
      rw [← he, inter_right_comm]
    rw [he₁,he₂] at split
    change _ + (Measure.pi μ).real (box b' ∩ D) = (Measure.pi μ).real (box b ∩ D) at split
    rw [new, old, hb] at split
    rw [Finset.prod_insert hi]
    dsimp [t] at split
    linarith only [split]

/-- Every old edge contributes its two endpoints crossed with the two endpoints
of the new edge. Sums are computed in the integer aperture, without wraparound. -/
def coordinates {N r d : ℕ} (old : Fin r → Fin d → Bool → Fin (N+1))
    (next : Fin r → Bool → Fin (N+1)) (edge : Fin r × Fin r) : Finset (Fin (2*N+1)) :=
  Finset.univ.image (fun z : Fin d × Bool × Bool =>
    ⟨(old edge.1 z.1 z.2.1).val + (next edge.2 z.2.2).val, by
      have h := (old edge.1 z.1 z.2.1).isLt
      have k := (next edge.2 z.2.2).isLt
      omega⟩)

theorem card_coordinates {N r d : ℕ} (old : Fin r → Fin d → Bool → Fin (N+1))
    (next : Fin r → Bool → Fin (N+1)) (e : Fin r × Fin r) :
    (coordinates old next e).card ≤ 4*d := by
  exact Finset.card_image_le.trans (by simp [Fintype.card_prod]; omega)

/-- Conditional Hall bound for one color class at the next address. All
tests use the same sampled global discard set, evaluated on physical sums.
The hypotheses are precisely the freshness and disjointness needed at this step. -/
theorem conditional_failure_le {N r d : ℕ} (old : Fin r → Fin d → Bool → Fin (N+1))
    (next : Fin r → Bool → Fin (N+1)) (coin : Measure Bool) [IsProbabilityMeasure coin]
    (past : Fin (2*N+1) → Set Bool)
    (hpos : (Measure.pi fun _ : Fin (2*N+1) => coin) (univ.pi past) ≠ 0)
    (fresh : ∀ e j, j ∈ coordinates old next e → past j = univ)
    (disj : ∀ e k, e ≠ k → Disjoint (coordinates old next e) (coordinates old next k)) :
    (ProbabilityTheory.cond (Measure.pi fun _ : Fin (2*N+1) => coin) (univ.pi past)).real
      (SlotHall.failure (fun e => (hit (coordinates old next e))ᶜ)) ≤
      SlotHall.bound (1 - coin.real {true} ^ (4*d)) r := by
  let P := Measure.pi fun _ : Fin (2*N+1) => coin
  let B := univ.pi past
  let Q := ProbabilityTheory.cond P B
  let missing := fun e => (hit (coordinates old next e))ᶜ
  let w := coin.real {true}
  haveI : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hpos
  have hB : P.real B ≠ 0 := (measureReal_eq_zero_iff (measure_ne_top P B)).not.mpr hpos
  have h (s : Finset (Fin r × Fin r)) :
      Q.real (⋂ e ∈ s, missing e) = ∏ e ∈ s, (1 - w^(coordinates old next e).card) := by
    have law := missing_joint (fun _ : Fin (2*N+1) => coin) _ disj s past
      (fun e _ => fresh e)
    simp only [Finset.prod_const] at law
    rw [measureReal_def, ProbabilityTheory.cond_apply (Set.toFinite B).measurableSet,
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    change (P.real B)⁻¹ * P.real (B ∩ ⋂ e ∈ s, missing e) = _
    rw [law, ← mul_assoc, inv_mul_cancel₀ hB, one_mul]
  have single (i) : Q.real (missing i) = 1 - w^(coordinates old next i).card := by
    simpa using h {i}
  apply SlotHall.failure_le Q missing
  · intro s
    simp_rw [single]
    exact h s
  · intro i
    rw [single]
    apply sub_le_sub_left
    have hw : w ≤ 1 := (measureReal_mono (μ := coin) (subset_univ _)).trans
      measureReal_univ_eq_one.le
    exact pow_le_pow_of_le_one measureReal_nonneg hw (card_coordinates old next i)

#print axioms missing_joint
#print axioms card_coordinates
#print axioms conditional_failure_le
end RO0001.SlotExposure
