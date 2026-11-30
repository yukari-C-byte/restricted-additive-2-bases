import ROCore.CollisionProbability

noncomputable section
namespace ROCore.CrossCollisions
open Finset MeasureTheory Set
attribute [local instance] Classical.propDecidable

private noncomputable instance (k : ℕ) : Fintype (Cross k) := by
  let f := fun p : Cross k => ((p.i,p.j),(p.first,p.second))
  have hi : Function.Injective f := by
    intro p q he
    have hh : (p.i=q.i ∧ p.j=q.j) ∧ (p.first=q.first ∧ p.second=q.second) := by
      simpa [f] using he
    exact Cross.ext hh.1.1 hh.1.2 hh.2.1 hh.2.2
  exact Fintype.ofInjective f hi

/-- A block contains two-edge overlaps and all fixed/cross equality patterns
on two to four disjoint edges. Each edge draws its sum from the same block. -/
abbrev Pattern (J : ℕ) :=
  ((Fin 2 → Fin J) × Cross 2) ⊕
  (Σ b : Fin 3, (Fin (b.val+2) → Fin J) × Cross (b.val+2) × (Fin J ⊕ Cross (b.val+2)))

def patternEvent {J n : ℕ} {A : Type*} (on : Fin (n+1) → Set A)
    (addr : Fin J → ℤ) : Pattern J → Set (Fin (n+1) → A)
  | .inl (v,p) => occurrence on (addr ∘ v) (fun x =>
      endpoint p.first (addr (v p.i)) (coords x p.i) =
      endpoint p.second (addr (v p.j)) (coords x p.j)) 3
  | .inr ⟨b,v,p,.inl t⟩ => occurrence on (addr ∘ v) (fun x =>
      p.value (addr ∘ v) (coords x) = addr t) (2*(b.val+2))
  | .inr ⟨b,v,p,.inr q⟩ => if p=q then ∅ else occurrence on (addr ∘ v) (fun x =>
      p.value (addr ∘ v) (coords x) = q.value (addr ∘ v) (coords x)) (2*(b.val+2))

private def numerator {J : ℕ} (K : ℝ) : Pattern J → ℝ
  | .inl _ => K^3
  | .inr ⟨b,_⟩ => K^(2*(b.val+2))

def blockConstant (J : ℕ) (K : ℝ) : ℝ := ∑ e : Pattern J, numerator K e

/-- Uniform over the location and spacing of the block. The constant depends
only on J and the upper bound K for the rescaled sampling intensities. -/
theorem block_collision_probability {J n : ℕ} {A : Type*} [MeasurableSpace A]
    (μ : Fin (n+1) → Measure A) [∀ a, IsProbabilityMeasure (μ a)] (on : Fin (n+1) → Set A)
    (addr : Fin J → ℤ) (K : ℝ) (hK : 0 ≤ K)
    (hsite : ∀ a, (μ a).real (on a) ≤ K / Real.sqrt (n+1)) :
    (Measure.pi μ).real (⋃ e : Pattern J, patternEvent on addr e) ≤
      blockConstant J K / Real.sqrt (n+1) := by
  classical
  have hn : (1:ℝ) ≤ n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr : 0 < Real.sqrt ((n:ℝ)+1) := by positivity
  have hle : Real.sqrt ((n:ℝ)+1) ≤ n+1 :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  have pat (e : Pattern J) : (Measure.pi μ).real (patternEvent on addr e) ≤
      numerator K e / Real.sqrt (n+1) := by
    rcases e with ⟨v,p⟩ | ⟨b,v,p,t|q⟩
    · exact shared_endpoint_probability μ on (addr ∘ v) p K hK hsite
    · apply (fixed_collision_probability μ on (addr ∘ v) p (addr t) K hK hsite).trans
      exact div_le_div_of_nonneg_left (pow_nonneg hK _) hr hle
    · by_cases h : p=q
      · simp [patternEvent,h,numerator,div_nonneg (pow_nonneg hK _) hr.le]
      · simp only [patternEvent,if_neg h,numerator]
        apply (cross_collision_probability μ on (addr ∘ v) p q h K hK hsite).trans
        exact div_le_div_of_nonneg_left (pow_nonneg hK _) hr hle
  calc
    _ ≤ ∑ e : Pattern J, (Measure.pi μ).real (patternEvent on addr e) := by
      simpa using measureReal_biUnion_finset_le (μ := Measure.pi μ) Finset.univ (patternEvent on addr)
    _ ≤ ∑ e : Pattern J, numerator K e / Real.sqrt (n+1) := Finset.sum_le_sum fun e _ => pat e
    _ = _ := by simp only [blockConstant,div_eq_mul_inv,Finset.sum_mul]

#print axioms block_collision_probability
end ROCore.CrossCollisions
