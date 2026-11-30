import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! One integer quota vector per target phase. The vector is chosen before
reading any sampled candidate lists, and all its nonzero classes grow. -/
noncomputable section
namespace ROCore.Sampled
open Finset
open scoped BigOperators

theorem round_quotas {I : Type*} [Fintype I] (w : I → ℝ)
    (hn : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1) (K : ℕ) :
    ∃ slot : I → ℕ, ∑ i, slot i = K ∧
      (∀ i, w i = 0 → slot i = 0) ∧ ∀ i,
      (K:ℝ)*w i - 1 < slot i ∧ (slot i:ℝ) ≤ K*w i + Fintype.card I := by
  classical
  obtain ⟨j,hj⟩ : ∃ i, 0 < w i := by
    by_contra! h
    have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    linarith
  let f := fun i => ⌊(K:ℝ)*w i⌋₊
  let F := ∑ i, f i
  have floor_le (i : I) : (f i : ℝ) ≤ K*w i :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hn i))
  have low (i : I) : (K:ℝ)*w i < f i+1 := Nat.lt_floor_add_one _
  have sum_le : F ≤ K := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => floor_le i)
    rw [← Finset.mul_sum,norm,mul_one] at h
    exact_mod_cast h
  have extra : K-F ≤ Fintype.card I := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (low i).le)
    rw [←Finset.mul_sum,norm,mul_one,Finset.sum_add_distrib] at h
    simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,mul_one] at h
    have hh : K ≤ F+Fintype.card I := by exact_mod_cast h
    omega
  let slot := fun i => f i + if i=j then K-F else 0
  refine ⟨slot,?_,?_,?_⟩
  · simp only [slot,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    change F + (K-F) = K
    omega
  · intro i hi
    have hne : i ≠ j := fun e => (ne_of_gt hj) (e ▸ hi)
    simp [slot,f,hi,hne]
  · intro i
    have lo : f i ≤ slot i := Nat.le_add_right _ _
    have ub : slot i ≤ f i + Fintype.card I := by
      dsimp [slot]
      split <;> omega
    have lo' : (f i : ℝ) ≤ slot i := by exact_mod_cast lo
    have ub' : (slot i:ℝ) ≤ (f i:ℝ) + Fintype.card I := by exact_mod_cast ub
    exact ⟨by linarith only [lo',low i],by linarith only [ub',floor_le i]⟩

/-- For every positive class in a fixed finite phase table, all the slots
have reached a common prescribed threshold at all sufficiently large q. -/
theorem large_quotas {I : Type*} [Fintype I] (w : I → ℝ) (hn : ∀ i, 0 ≤ w i)
    (norm : ∑ i, w i = 1) (r₀ : ℕ) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∃ slot : I → ℕ, ∑ i, slot i = q^2+1 ∧
      (∀ i, w i = 0 → slot i = 0) ∧
      (∀ i, 0 < w i → r₀ ≤ slot i) ∧
      ∀ i, (slot i:ℝ) ≤ (q^2+1:ℕ)*w i + Fintype.card I := by
  classical
  choose bound hbound using (fun i : I => exists_nat_gt (((r₀:ℝ)+1)/w i))
  refine ⟨∑ i, bound i, fun q hq => ?_⟩
  obtain ⟨s,hs,zero,approx⟩ := round_quotas w hn norm (q^2+1)
  refine ⟨s,hs,zero,?_,fun i => (approx i).2⟩
  intro i hi
  have hq' : bound i ≤ q := (Finset.single_le_sum (fun j _ => Nat.zero_le (bound j))
    (Finset.mem_univ i)).trans hq
  have hq₂ : q ≤ q^2+1 := by nlinarith [Nat.zero_le ((q-1)^2)]
  have b : ((r₀:ℝ)+1)/w i ≤ (q^2+1:ℕ) := (hbound i).le.trans (by exact_mod_cast hq'.trans hq₂)
  have e := (div_le_iff₀ hi).mp b
  have g := (approx i).1
  exact_mod_cast (show (r₀:ℝ) ≤ s i by linarith only [e,g])

#print axioms round_quotas
#print axioms large_quotas
end ROCore.Sampled
