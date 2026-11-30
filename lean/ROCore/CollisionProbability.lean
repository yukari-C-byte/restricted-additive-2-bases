import ROCore.CrossCollisions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ROCore.CrossCollisions
open Finset MeasureTheory Set

/-- The physical aperture points occupied by the k prescribed-sum pairs. -/
def sites {k n : ℕ} (s : Fin k → ℤ) (x : Positions k n) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun a => ∃ i, coords x i = (a.val:ℤ) ∨ s i - coords x i = (a.val:ℤ)

/-- Any occurrence requires all actual sites to be sampled. Requiring d sites
retains exactly the appropriate multiplicity of distinct physical points. -/
def occurrence {k n : ℕ} {A : Type*} (on : Fin (n+1) → Set A)
    (s : Fin k → ℤ) (P : Positions k n → Prop) (d : ℕ) : Set (Fin (n+1) → A) :=
  {ω | ∃ x, P x ∧ (sites s x).card = d ∧ ∀ a ∈ sites s x, ω a ∈ on a}

/-- Independent site choices may have arbitrary mutually exclusive marks,
and their occupation probabilities may vary across the aperture. -/
theorem occurrence_le {k n : ℕ} {A : Type*} [MeasurableSpace A]
    (μ : Fin (n+1) → Measure A) [∀ a, IsProbabilityMeasure (μ a)] (on : Fin (n+1) → Set A)
    (s : Fin k → ℤ) (P : Positions k n → Prop) [DecidablePred P] (d : ℕ)
    (p : ℝ) (hp : 0 ≤ p) (hsite : ∀ a, (μ a).real (on a) ≤ p) :
    (Measure.pi μ).real (occurrence on s P d) ≤ (Finset.univ.filter P).card * p^d := by
  classical
  let good := (Finset.univ.filter P).filter fun x => (sites s x).card = d
  let box := fun x : Positions k n =>
    Set.univ.pi (fun a => if a ∈ sites s x then on a else Set.univ)
  have hsub : occurrence on s P d ⊆ ⋃ x ∈ good, box x := by
    rintro ω ⟨x,hx,hd,hω⟩
    apply Set.mem_iUnion₂.mpr
    refine ⟨x,by simp [good,hx,hd],?_⟩
    intro a _
    by_cases ha : a ∈ sites s x <;> simp [ha,hω] 
  have hb (x) (hx : x ∈ good) : (Measure.pi μ).real (box x) ≤ p^d := by
    have hd := (Finset.mem_filter.mp hx).2
    have he : (Measure.pi μ).real (box x) = ∏ a ∈ sites s x, (μ a).real (on a) := by
      simp only [box,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
      rw [← Fintype.prod_ite_mem (sites s x)]
      apply Finset.prod_congr rfl
      intro a _
      by_cases ha : a ∈ sites s x <;> simp [ha]
    rw [he,←hd,←Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => measureReal_nonneg)
    exact fun a _ => hsite a
  calc
    _ ≤ _ := (measureReal_mono (μ := Measure.pi μ) hsub).trans (measureReal_biUnion_finset_le ..)
    _ ≤ ∑ _x ∈ good, p^d := Finset.sum_le_sum hb
    _ = good.card * p^d := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ (Finset.univ.filter P)))
      (pow_nonneg hp _)

/-- The exact uniform rate for a pattern on k disjoint pairs at square-root
site intensity. This applies to both kinds of collision relations. -/
theorem disjoint_rate {k n : ℕ} {A : Type*} [MeasurableSpace A]
    (μ : Fin (n+1) → Measure A) [∀ a, IsProbabilityMeasure (μ a)] (on : Fin (n+1) → Set A)
    (s : Fin k → ℤ) (P : Positions k n → Prop) [DecidablePred P] (hk : 0<k)
    (hc : (Finset.univ.filter P).card ≤ (n+1)^(k-1)) (K : ℝ) (hK : 0 ≤ K)
    (hsite : ∀ a, (μ a).real (on a) ≤ K / Real.sqrt (n+1)) :
    (Measure.pi μ).real (occurrence on s P (2*k)) ≤ K^(2*k)/(n+1) := by
  have hd : (0:ℝ) < n+1 := by positivity
  have hrt := Real.sqrt_pos.mpr hd
  calc
    _ ≤ _ := occurrence_le μ on s P (2*k) _ (by positivity) hsite
    _ ≤ ((n:ℝ)+1)^(k-1)*(K/Real.sqrt (n+1))^(2*k) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by
      rw [div_pow,pow_mul (Real.sqrt _) 2 k,Real.sq_sqrt hd.le]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp only [Nat.add_one_sub_one]
      rw [pow_succ ((n:ℝ)+1) j]
      field_simp
      ring1

theorem cross_collision_probability {k n : ℕ} {A : Type*} [MeasurableSpace A]
    (μ : Fin (n+1) → Measure A) [∀ a, IsProbabilityMeasure (μ a)] (on : Fin (n+1) → Set A)
    (s : Fin k → ℤ) (p q : Cross k) (hpq : p ≠ q) (K : ℝ) (hK : 0 ≤ K)
    (hsite : ∀ a, (μ a).real (on a) ≤ K / Real.sqrt (n+1)) :
    (Measure.pi μ).real (occurrence on s
      (fun x => p.value s (coords x) = q.value s (coords x)) (2*k)) ≤ K^(2*k)/(n+1) :=
  disjoint_rate μ on s _ (Nat.zero_lt_of_lt p.i.isLt) (cross_collision_count p q hpq s) K hK hsite

theorem fixed_collision_probability {k n : ℕ} {A : Type*} [MeasurableSpace A]
    (μ : Fin (n+1) → Measure A) [∀ a, IsProbabilityMeasure (μ a)] (on : Fin (n+1) → Set A)
    (s : Fin k → ℤ) (p : Cross k) (t : ℤ) (K : ℝ) (hK : 0 ≤ K)
    (hsite : ∀ a, (μ a).real (on a) ≤ K / Real.sqrt (n+1)) :
    (Measure.pi μ).real (occurrence on s
      (fun x => p.value s (coords x) = t) (2*k)) ≤ K^(2*k)/(n+1) :=
  disjoint_rate μ on s _ (Nat.zero_lt_of_lt p.i.isLt) (fixed_collision_count p s t) K hK hsite

/-- Two distinct nondegenerate edges sharing one physical site require
three occupied sites. Their per-pattern penalty is of square-root order. -/
theorem shared_endpoint_probability {n : ℕ} {A : Type*} [MeasurableSpace A]
    (μ : Fin (n+1) → Measure A) [∀ a, IsProbabilityMeasure (μ a)] (on : Fin (n+1) → Set A)
    (s : Fin 2 → ℤ) (p : Cross 2) (K : ℝ) (hK : 0 ≤ K)
    (hsite : ∀ a, (μ a).real (on a) ≤ K / Real.sqrt (n+1)) :
    (Measure.pi μ).real (occurrence on s (fun x =>
      endpoint p.first (s p.i) (coords x p.i) =
      endpoint p.second (s p.j) (coords x p.j)) 3) ≤ K^3/Real.sqrt (n+1) := by
  let P := fun x : Positions 2 n =>
    endpoint p.first (s p.i) (coords x p.i) = endpoint p.second (s p.j) (coords x p.j)
  have hc : (Finset.univ.filter P).card ≤ n+1 := by
    simpa [P] using shared_endpoint_count (n := n) p s
  have hd : (0:ℝ) < n+1 := by positivity
  have hrt := Real.sqrt_pos.mpr hd
  calc
    _ ≤ _ := occurrence_le μ on s P 3 _ (by positivity) hsite
    _ ≤ ((n:ℝ)+1)*(K/Real.sqrt (n+1))^3 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = (Real.sqrt (n+1))^2*(K/Real.sqrt (n+1))^3 := by rw [Real.sq_sqrt hd.le]
    _ = _ := by
      have cancel (z : ℝ) (hz : z ≠ 0) : z^2*(K/z)^3 = K^3/z := by field_simp; ring1
      exact cancel _ hrt.ne'

#print axioms cross_collision_probability
#print axioms fixed_collision_probability
#print axioms shared_endpoint_probability
end ROCore.CrossCollisions
