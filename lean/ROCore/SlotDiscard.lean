import ROCore.SlotStages

noncomputable section
namespace RO0001.SlotStages
open MeasureTheory Set Classical

def removed {N} (x : Outcome N) : Finset (Address N) := Finset.univ.filter fun j => x j

def lost {N} (targets : Finset (Address N)) {n} (S : Fin n → Stage N) : Set (Outcome N) :=
  (⋃ j ∈ targets, {x | x j = true}) ∪ ⋃ i, (S i).bad

private theorem point_mass {N} (coin : Measure Bool) [IsProbabilityMeasure coin] (j : Address N) :
    (Measure.pi fun _ : Address N => coin).real {x : Outcome N | x j = true} =
    coin.real {true} := by
  change (Measure.pi fun _ : Address N => coin).real (Function.eval j ⁻¹' {true}) = _
  rw [measureReal_def, ← univ_pi_update_univ, Measure.pi_pi, Finset.prod_eq_single j]
  · simp only [Function.update_self, measureReal_def]
  · intro k _ hk
    rw [Function.update_of_ne hk, measure_univ]
  · simp

private theorem lost_le {N n} (coin : Measure Bool) [IsProbabilityMeasure coin]
    (targets : Finset (Address N)) (S : Fin n → Stage N) :
    (Measure.pi fun _ : Address N => coin).real (lost targets S) ≤
    targets.card * coin.real {true} + ∑ i, (S i).loss coin := by
  apply (measureReal_union_le _ _).trans
  apply add_le_add _ (block_bad_le S coin)
  apply (measureReal_biUnion_finset_le targets _).trans
  simp_rw [point_mass]
  simp

private theorem weighted_average {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    (events : I → Set Ω) (weight : I → ℝ) :
    ∃ x, (∑ i, if x ∈ events i then weight i else 0) ≤ ∑ i, weight i * P.real (events i) := by
  classical
  let f := fun x : Ω => ∑ i, if x ∈ events i then weight i else 0
  obtain ⟨x,_,hm⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨x,?_⟩
  have mass : ∑ y : Ω, P.real {y} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, measureReal_univ_eq_one]
  calc
    f x = ∑ y, f x * P.real {y} := by rw [← Finset.mul_sum,mass,mul_one]
    _ ≤ ∑ y, f y * P.real {y} := Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_right (hm y hy) measureReal_nonneg
    _ = _ := by
      simp only [f, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, ← Finset.mul_sum, sum_measureReal_singleton]
      congr 2
      ext y
      simp

/-- The same discard assignment is charged for every discarded address and
for the number of targets in each block hit by deletion or failed matching.
Overlapping supplied blocks are charged separately. -/
theorem sparse_discard_and_lost_targets {N} {K : Type*} [Fintype K]
    (targets : K → Finset (Address N)) (steps : K → ℕ) (S : ∀ k, Fin (steps k) → Stage N)
    (coin : Measure Bool) [IsProbabilityMeasure coin] (c : ℝ) (hc : 0 ≤ c) :
    ∃ x : Outcome N, c * (removed x).card +
        (∑ k, if x ∈ lost (targets k) (S k) then ((targets k).card : ℝ) else 0) ≤
      c * ((2*N+1 : ℕ) * coin.real {true}) +
        ∑ k, ((targets k).card : ℝ) * ((targets k).card * coin.real {true} + ∑ i, (S k i).loss coin) := by
  classical
  let P := Measure.pi fun _ : Address N => coin
  let events : Address N ⊕ K → Set (Outcome N) := Sum.elim (fun j => {x | x j = true})
    (fun k => lost (targets k) (S k))
  let w : Address N ⊕ K → ℝ := Sum.elim (fun _ => c) (fun k => ((targets k).card : ℝ))
  obtain ⟨x,h⟩ := weighted_average P events w
  simp only [Fintype.sum_sum_type,events,w,Sum.elim_inl,Sum.elim_inr,mem_setOf_eq] at h
  have hd : (∑ j : Address N, if x j = true then c else 0) = c * (removed x).card := by
    rw [← Finset.sum_filter]
    simp [removed,mul_comm]
  rw [hd] at h
  refine ⟨x,h.trans (add_le_add ?_ ?_)⟩
  · simp [P,point_mass,Address]
    ring_nf <;> exact le_rfl
  · exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (lost_le coin (targets k) (S k)) (Nat.cast_nonneg _)

#print axioms sparse_discard_and_lost_targets
end RO0001.SlotStages
