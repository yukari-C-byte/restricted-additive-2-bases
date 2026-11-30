import ROCore.SlotExposure

noncomputable section
namespace RO0001.SlotStages
open Set MeasureTheory SlotExposure Classical

abbrev Address (N : ℕ) := Fin (2*N+1)
abbrev Outcome (N : ℕ) := Address N → Bool

/-- The old matching and the proposed next edges at one address/color step are
functions of the observed history only. Histories form a partition into cylinders. -/
structure Stage (N : ℕ) where
  r : ℕ
  d : ℕ
  histories : ℕ
  past : Fin histories → Address N → Set Bool
  old : Fin histories → Fin r → Fin d → Bool → Fin (N+1)
  next : Fin histories → Fin r → Bool → Fin (N+1)
  cover : (⋃ h, univ.pi (past h)) = univ
  separate : Pairwise (fun h k => Disjoint (univ.pi (past h)) (univ.pi (past k)))
  fresh : ∀ h e j, j ∈ coordinates (old h) (next h) e → past h j = univ
  unique_tests : ∀ h e k, e ≠ k →
    Disjoint (coordinates (old h) (next h) e) (coordinates (old h) (next h) k)

def Stage.bad {N} (S : Stage N) : Set (Outcome N) :=
  ⋃ h, univ.pi (S.past h) ∩
    SlotHall.failure (fun e => (hit (coordinates (S.old h) (S.next h) e))ᶜ)

def Stage.loss {N} (S : Stage N) (coin : Measure Bool) : ℝ :=
  SlotHall.bound (1 - coin.real {true} ^ (4*S.d)) S.r

theorem stage_bad_le {N} (S : Stage N) (coin : Measure Bool) [IsProbabilityMeasure coin] :
    (Measure.pi fun _ : Address N => coin).real S.bad ≤ S.loss coin := by
  let P := Measure.pi fun _ : Address N => coin
  let B := fun h => univ.pi (S.past h)
  let F := fun h => SlotHall.failure (fun e => (hit (coordinates (S.old h) (S.next h) e))ᶜ)
  have hm (h) : MeasurableSet (B h) := (Set.toFinite _).measurableSet
  have hsum : ∑ h, P.real (B h) = 1 := by
    rw [← measureReal_iUnion_fintype S.separate hm, S.cover, measureReal_univ_eq_one]
  apply (measureReal_iUnion_fintype_le (μ := P) (fun h => B h ∩ F h)).trans
  calc
    _ ≤ ∑ h, S.loss coin * P.real (B h) := by
      apply Finset.sum_le_sum
      intro h _
      have he := congrArg ENNReal.toReal (ProbabilityTheory.cond_mul_eq_inter (hm h) (F h) P)
      rw [ENNReal.toReal_mul] at he
      change (ProbabilityTheory.cond P (B h)).real (F h) * P.real (B h) =
        P.real (B h ∩ F h) at he
      rw [← he]
      by_cases hp : P (B h) = 0
      · simp [measureReal_def,hp]
      · exact mul_le_mul_of_nonneg_right
          (conditional_failure_le (S.old h) (S.next h) coin _ hp (S.fresh h) (S.unique_tests h))
          measureReal_nonneg
    _ = _ := by rw [← Finset.mul_sum,hsum,mul_one]

/-- All steps and colors may share the same discard bits. Each `Stage` may
use different history partitions and different numbers of slots and old edges. -/
theorem block_bad_le {N} {I : Type*} [Fintype I] (S : I → Stage N)
    (coin : Measure Bool) [IsProbabilityMeasure coin] :
    (Measure.pi fun _ : Address N => coin).real (⋃ i, (S i).bad) ≤ ∑ i, (S i).loss coin :=
  (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => stage_bad_le _ _)

/-- One global discard set for the whole family has at most the sum of the
per-block bounds many blocks with a failed slot-matching step. -/
theorem exists_few_bad_blocks {N} {K : Type*} [Fintype K] (steps : K → ℕ)
    (S : ∀ k, Fin (steps k) → Stage N) (coin : Measure Bool) [IsProbabilityMeasure coin] :
    ∃ x : Outcome N,
      ((Finset.univ.filter (fun k => x ∈ ⋃ i, (S k i).bad)).card : ℝ) ≤
        ∑ k, ∑ i, (S k i).loss coin := by
  classical
  let P := Measure.pi fun _ : Address N => coin
  let B := fun k => ⋃ i, (S k i).bad
  let count := fun x : Outcome N => ((Finset.univ.filter (fun k => x ∈ B k)).card : ℝ)
  obtain ⟨x,_,hmin⟩ := Finset.exists_min_image Finset.univ count Finset.univ_nonempty
  refine ⟨x,?_⟩
  have mass : ∑ y : Outcome N, P.real {y} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, measureReal_univ_eq_one]
  have hk (k) : (∑ y : Outcome N, if y ∈ B k then P.real {y} else 0) = P.real (B k) := by
    rw [← Finset.sum_filter, sum_measureReal_singleton]
    congr 1
    ext y
    simp
  calc
    count x = ∑ y : Outcome N, count x * P.real {y} := by rw [← Finset.mul_sum,mass,mul_one]
    _ ≤ ∑ y : Outcome N, count y * P.real {y} :=
      Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hmin y hy) measureReal_nonneg
    _ = ∑ k, P.real (B k) := by
      have hc (y : Outcome N) : count y * P.real {y} =
          ∑ k, if y ∈ B k then P.real {y} else 0 := by
        rw [← Finset.sum_filter]
        simp [count]
      simp_rw [hc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun k _ => hk k)
    _ ≤ _ := Finset.sum_le_sum (fun k _ => block_bad_le (S k) coin)

#print axioms stage_bad_le
#print axioms block_bad_le
#print axioms exists_few_bad_blocks
end RO0001.SlotStages
