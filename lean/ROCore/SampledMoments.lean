import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Finite product sampling. Disjoint lists of required bits give a
second moment bound for the actual cardinality of the realized tests. -/
noncomputable section
namespace ROCore.Sampled
open MeasureTheory Finset Set
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω A E : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype A] [Fintype E]

def coin (p : ℝ≥0∞) : Measure Bool := p • Measure.dirac true + (1-p) • Measure.dirac false

theorem coin_prob (p : ℝ≥0∞) (hp : p ≤ 1) : IsProbabilityMeasure (coin p) := by
  constructor
  simp [coin,Measure.add_apply,Measure.smul_apply,smul_eq_mul,add_tsub_cancel_of_le hp]

theorem coin_true (p : ℝ≥0∞) : coin p {true} = p := by
  simp [coin, Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply]

def avg (P : Measure Ω) (f : Ω → ℝ) := ∑ x, P.real {x} * f x

private theorem avg_sum (P : Measure Ω) (f : E → Ω → ℝ) :
    avg P (fun x => ∑ i, f i x) = ∑ i, avg P (f i) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem avg_const (P : Measure Ω) [IsProbabilityMeasure P] (a : ℝ) :
    avg P (fun _ => a) = a := by
  simp [avg, ← Finset.sum_mul]

def mark (s : Set Ω) (x : Ω) : ℝ := if x ∈ s then 1 else 0

theorem avg_mark (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) :
    avg P (mark s) = P.real s := by
  classical
  simp only [avg,mark,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  rw [sum_measureReal_singleton]
  congr 1
  ext x
  simp

def hits (s : Finset A) : Set (A → Bool) := {x | ∀ j ∈ s, x j = true}

theorem hit_prob (μ : A → Measure Bool) [∀ a, IsProbabilityMeasure (μ a)] (s : Finset A) :
    (Measure.pi μ).real (hits s) = ∏ j ∈ s, (μ j).real {true} := by
  classical
  have he : hits s = Set.univ.pi (fun j => if j ∈ s then {true} else Set.univ) := by
    ext x
    simp only [hits,Set.mem_setOf_eq,Set.mem_univ_pi]
    constructor
    · intro h j
      by_cases hj : j ∈ s <;> simp [hj,h]
    · intro h j hj
      simpa [hj] using h j
  rw [he,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,← Fintype.prod_ite_mem s]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp only [if_pos hi,measureReal_def]
  · simp only [if_neg hi,measure_univ,ENNReal.toReal_one]

theorem disjoint_joint (μ : A → Measure Bool) [∀ a, IsProbabilityMeasure (μ a)] {s t : Finset A}
    (hd : Disjoint s t) :
    (Measure.pi μ).real (hits s ∩ hits t) =
      (Measure.pi μ).real (hits s) * (Measure.pi μ).real (hits t) := by
  classical
  have he : hits s ∩ hits t = hits (s ∪ t) := by ext x; simp [hits,or_imp,forall_and]
  rw [he,hit_prob,hit_prob,hit_prob,Finset.prod_union hd]

def realized (T : E → Finset A) (ω : A → Bool) : Finset E :=
  Finset.univ.filter fun e => ω ∈ hits (T e)

theorem count_eq (T : E → Finset A) (ω : A → Bool) :
    ((realized T ω).card:ℝ) = ∑ e, mark (hits (T e)) ω := by
  simp [realized, mark, Finset.sum_boole]

theorem count_mean (μ : A → Measure Bool) [∀ a, IsProbabilityMeasure (μ a)] (T : E → Finset A) :
    avg (Measure.pi μ) (fun ω => ((realized T ω).card:ℝ)) =
      ∑ e, ∏ j ∈ T e, (μ j).real {true} := by
  simp_rw [count_eq]
  rw [avg_sum]
  simp only [avg_mark,hit_prob]

private theorem centered (P : Measure Ω) [IsProbabilityMeasure P] (s t : Set Ω) :
    avg P (fun ω => (mark s ω-P.real s)*(mark t ω-P.real t)) =
      P.real (s ∩ t) - P.real s * P.real t := by
  have he (x : Ω) : mark s x * mark t x = mark (s ∩ t) x := by
    by_cases hs : x∈s <;> by_cases ht : x∈t <;> simp [mark,hs,ht]
  have ee (ω : Ω) : P.real {ω}*((mark s ω-P.real s)*(mark t ω-P.real t)) =
      P.real {ω}*mark (s ∩ t) ω - (P.real {ω}*mark s ω)*P.real t -
      (P.real {ω}*mark t ω)*P.real s + P.real {ω}*(P.real s*P.real t) := by rw [←he]; ring
  unfold avg
  simp_rw [ee]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,
    ←Finset.sum_mul]
  change avg P _ - avg P _ * _ - avg P _ * _ + avg P _ = _
  rw [avg_mark,avg_mark,avg_mark,avg_const]
  ring

/-- Count variance at most its mean; finite product law, real sampled edges. -/
theorem count_variance (μ : A → Measure Bool) [∀ a, IsProbabilityMeasure (μ a)]
    (T : E → Finset A) (hd : ∀ i j, i ≠ j → Disjoint (T i) (T j)) :
    let P := Measure.pi μ
    let b := ∑ i, P.real (hits (T i))
    avg P (fun ω => (((realized T ω).card:ℝ)-b)^2) ≤ b := by
  classical
  let P := Measure.pi μ
  let p := fun e => P.real (hits (T e))
  let f := fun e ω => mark (hits (T e)) ω - p e
  have split (ω) : (((realized T ω).card:ℝ)-∑ i, p i)^2 = ∑ i, ∑ j, f i ω * f j ω := by
    rw [count_eq,←Finset.sum_sub_distrib,pow_two,Finset.sum_mul]
    simp only [f,Finset.mul_sum]
  change avg P (fun ω => (((realized T ω).card:ℝ)-∑ i, p i)^2) ≤ ∑ i, p i
  simp_rw [split]
  rw [avg_sum]
  simp_rw [avg_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [show avg P (fun x => f i x * f i x) = _ from centered P _ _, Set.inter_self]
    exact sub_le_self _ (mul_self_nonneg _)
  · intro j _ hj
    rw [show avg P (fun x => f i x * f j x) = _ from centered P _ _,
      disjoint_joint μ (hd i j hj.symm), sub_self]
  · simp

/-- A finite lower-tail Chebyshev bound, including zero-mean tests. -/
theorem count_shortfall (μ : A → Measure Bool) [∀ a, IsProbabilityMeasure (μ a)]
    (T : E → Finset A) (hd : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (δ : ℝ) (hδ : 0 < δ) :
    let P := Measure.pi μ
    let b := ∑ i, P.real (hits (T i))
    P.real {ω | ((realized T ω).card:ℝ) ≤ b-δ} ≤ b/δ^2 := by
  let P := Measure.pi μ
  let b := ∑ i, P.real (hits (T i))
  let S := {ω | ((realized T ω).card:ℝ) ≤ b-δ}
  change P.real S ≤ b/δ^2
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).2
  rw [←avg_mark P S,avg,Finset.sum_mul]
  apply le_trans _ (count_variance μ T hd)
  apply Finset.sum_le_sum
  intro ω _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  by_cases h : ω ∈ S
  · change ((realized T ω).card:ℝ) ≤ b-δ at h
    rw [mark,if_pos (show ω ∈ S from h),one_mul]
    have he : δ ≤ b-((realized T ω).card:ℝ) := by linarith
    change δ^2 ≤ (((realized T ω).card:ℝ)-b)^2
    nlinarith only [sq_le_sq' (by linarith : - (b-((realized T ω).card:ℝ)) ≤ δ) he]
  · simp [mark,h,sq_nonneg]

#print axioms coin_prob
#print axioms coin_true
#print axioms count_mean
#print axioms count_variance
#print axioms count_shortfall
end ROCore.Sampled
