import Mathlib.Combinatorics.Hall.Finite
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds

namespace RO0001.SlotHall
open Finset Filter MeasureTheory
open scoped Topology

/-- k counts the size of the chosen right superset. The deficient left
set has k+1 vertices and every one of its (k+1)(n-k) cross edges is absent. -/
noncomputable def bound (a : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (n.choose (k+1) : ℝ) * n.choose k * a^((k+1)*(n-k))

def failure {Ω : Type*} {n : ℕ} (missing : Fin n × Fin n → Set Ω) : Set Ω :=
  {ω | ¬ ∃ f : Fin n ↪ Fin n, ∀ i, ω ∉ missing (i,f i)}

def rectangle {Ω : Type*} {n : ℕ} (missing : Fin n × Fin n → Set Ω)
    (A B : Finset (Fin n)) : Set Ω := ⋂ ij ∈ A ×ˢ B, missing ij

private theorem failure_subset {Ω : Type*} {n : ℕ} (missing : Fin n × Fin n → Set Ω) :
    failure missing ⊆ ⋃ k ∈ range n, ⋃ A ∈ univ.powersetCard (k+1),
      ⋃ B ∈ univ.powersetCard k, rectangle missing A Bᶜ := by
  classical
  intro ω hω
  let N := fun i => univ.filter (fun j => ω ∉ missing (i,j))
  have hH : ¬ ∀ A : Finset (Fin n), A.card ≤ (A.biUnion N).card := by
    intro h
    obtain ⟨f,hf,he⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp h
    exact hω ⟨⟨f,hf⟩,fun i => (mem_filter.mp (he i)).2⟩
  push_neg at hH
  obtain ⟨A,hA⟩ := hH
  have hn : A.card ≤ n := by simpa using A.card_le_univ
  obtain ⟨k,hk⟩ : ∃ k, A.card = k+1 := ⟨A.card-1,by omega⟩
  obtain ⟨B,sub,_,hB⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (A.biUnion N)) (show (A.biUnion N).card ≤ k by omega)
      (show k ≤ (univ : Finset (Fin n)).card by simpa using (show k ≤ n by omega))
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨k,mem_range.mpr (by omega),A,mem_powersetCard.mpr ⟨subset_univ _,hk⟩,
    B,mem_powersetCard.mpr ⟨subset_univ _,hB⟩,?_⟩
  simp only [rectangle,Set.mem_iInter]
  intro ij hij
  by_contra hmiss
  have hp := mem_product.mp hij
  have hN : ij.2 ∈ N ij.1 := by simpa [N] using hmiss
  exact (mem_compl.mp hp.2) (sub (mem_biUnion.mpr ⟨_,hp.1,hN⟩))

/-- A finite Hall union bound under the finite-intersection product identity
for distinct missing-edge events. No independence between other blocks is
assumed. μ can be the conditional law of the current matching step. -/
theorem failure_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (missing : Fin n × Fin n → Set Ω) {a : ℝ}
    (product_law : ∀ s : Finset (Fin n × Fin n),
      μ.real (⋂ i ∈ s, missing i) = ∏ i ∈ s, μ.real (missing i))
    (single : ∀ i, μ.real (missing i) ≤ a) :
    μ.real (failure missing) ≤ bound a n := by
  classical

  have hr (A B : Finset (Fin n)) :
      μ.real (rectangle missing A Bᶜ) ≤ a^(A.card * (n-B.card)) := by
    rw [rectangle,product_law]
    calc
      _ ≤ ∏ _i ∈ A ×ˢ Bᶜ, a := Finset.prod_le_prod (by intros; exact measureReal_nonneg) (by intros; apply single)
      _ = _ := by simp [Finset.card_compl]
  apply (measureReal_mono (μ := μ) (failure_subset missing)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _A ∈ (univ : Finset (Fin n)).powersetCard (k+1),
          (n.choose k : ℝ) * a^((k+1)*(n-k)) := by
      apply Finset.sum_le_sum
      intro A hA
      apply (measureReal_biUnion_finset_le _ _).trans
      calc
        _ ≤ ∑ _B ∈ (univ : Finset (Fin n)).powersetCard k, a^((k+1)*(n-k)) := by
          apply Finset.sum_le_sum
          intro B hB
          simpa only [(mem_powersetCard.mp hA).2,(mem_powersetCard.mp hB).2] using hr A B
        _ = _ := by simp
    _ = _ := by simp [mul_assoc]

private theorem term_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) {n k : ℕ} (hk : k < n) :
    (n.choose (k+1) : ℝ) * n.choose k * a^((k+1)*(n-k)) ≤
    ((n : ℝ)^2 * a^(n/2))^(min (k+1) (n-k)) := by
  let m := min (k+1) (n-k)
  have hn : 1 ≤ n := by omega
  have C (j : ℕ) (hj : j ≤ n) (h : j ≤ m ∨ n-j ≤ m) : n.choose j ≤ n^m := by
    rcases h with h | h
    · exact (Nat.choose_le_pow n j).trans (pow_le_pow_right₀ hn h)
    · rw [← Nat.choose_symm hj]
      exact (Nat.choose_le_pow n _).trans (pow_le_pow_right₀ hn h)
  have h₁ := C (k+1) (by omega) (by dsimp [m]; omega)
  have h₂ := C k (by omega) (by dsimp [m]; omega)
  have hexp : (n/2)*m ≤ (k+1)*(n-k) := by
    by_cases hc : k+1 ≤ n-k
    · rw [show m=k+1 from min_eq_left hc,Nat.mul_comm (n/2)]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [show m=n-k from min_eq_right (by omega)]
      exact Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ (n : ℝ)^m * (n:ℝ)^m * a^((n/2)*m) := by
      apply mul_le_mul
      · apply mul_le_mul (by exact_mod_cast h₁) (by exact_mod_cast h₂) <;> positivity
      · exact pow_le_pow_of_le_one ha₀ ha₁ hexp
      · positivity
      · positivity
    _ = _ := by change _ = _^m; rw [mul_pow,pow_right_comm (n:ℝ) 2 m,pow_mul]; ring

private theorem half_decay {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a < 1) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^k * a^(n/2)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  have h := ((tendsto_pow_const_mul_const_pow_of_lt_one k h₀ h₁).comp hdiv).const_mul (3^k : ℝ)
  rw [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall (by intro n; positivity)) _ h
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (n : ℝ) ≤ 3 * (↑(n/2) : ℝ) := by exact_mod_cast (show n ≤ 3*(n/2) by omega)
  change _ ≤ 3^k * ((↑(n/2) : ℝ)^k * a^(n/2))
  rw [← mul_assoc,← mul_pow]
  gcongr

/-- The bound tends to zero for every fixed positive success probability
1-a, as the number of slots of this color class grows. -/
theorem tendsto_bound {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    Tendsto (bound a) atTop (𝓝 0) := by
  have hsmall := (half_decay ha₀ ha₁ 2).eventually_lt_const (by norm_num : (0:ℝ) < 1)
  apply squeeze_zero' (Eventually.of_forall (fun n => by
    apply Finset.sum_nonneg; intro k _; positivity)) _ (half_decay ha₀ ha₁ 3)
  filter_upwards [hsmall] with n hn
  calc
    bound a n ≤ ∑ _k ∈ range n, (n:ℝ)^2 * a^(n/2) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn := mem_range.mp hk
      apply (term_le ha₀ ha₁.le hkn).trans
      apply pow_le_of_le_one (by positivity) hn.le
      omega
    _ = _ := by simp; ring

end RO0001.SlotHall
#print axioms RO0001.SlotHall.failure_le
#print axioms RO0001.SlotHall.tendsto_bound

