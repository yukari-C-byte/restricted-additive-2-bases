import ROCore.RegisteredCoordinates
import ROCore.SampledMoments
import ROCore.MatchingFamily

noncomputable section
namespace ROCore.Registered
open Classical MeasureTheory RO0001 SlotStages Filter
open scoped Topology

/-- Fix the common deletion law before growing the nonempty color classes.
The bound holds for every quota vector with those lower bounds, including
empty classes and empty blocks. -/
theorem hall_parameters (C : Type) [Fintype C] (J : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ coin : Measure Bool, IsProbabilityMeasure coin ∧ 0 < coin.real {true} ∧
      coin.real {true} ≤ ε ∧ ∃ R : ℕ, ∀ (quota : C → ℕ),
      (∀ c, quota c = 0 ∨ R ≤ quota c) → ∀ T : ℕ, T ≤ J →
      (T:ℝ)*coin.real {true} + (∑ i : Fin (Fintype.card (C × Fin J)),
        let ch := (Fintype.equivFin (C × Fin J)).symm i
        SlotHall.bound (1-coin.real {true}^(4*ch.2.val)) (quota ch.1)) ≤ ε := by
  let τ := min (1/2 : ℝ) (ε/(2*(J+1)))
  have ht : 0 < τ := lt_min (by norm_num) (by positivity)
  have ht1 : τ ≤ 1 := (min_le_left ..).trans (by norm_num)
  have hJ : τ*(2*((J:ℝ)+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let μ := Sampled.coin (ENNReal.ofReal τ)
  have hμ : μ.real {true} = τ := by
    simp [μ,measureReal_def,Sampled.coin_true,ENNReal.toReal_ofReal ht.le]
  let n := Fintype.card (C × Fin J)
  let δ := ε/(2*((n:ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have small (j : Fin J) : ∃ R : ℕ, ∀ r ≥ R, SlotHall.bound (1-τ^(4*j.val)) r ≤ δ := by
    have H := SlotHall.tendsto_bound (a := 1-τ^(4*j.val))
      (sub_nonneg.mpr (pow_le_one₀ ht.le ht1)) (sub_lt_self _ (pow_pos ht _))
    obtain ⟨R,hR⟩ := eventually_atTop.mp (H.eventually_lt_const hδ)
    exact ⟨R,fun r hr => (hR r hr).le⟩
  choose step hstep using small
  let R := ∑ j, step j
  have htε : τ ≤ ε := by nlinarith [mul_nonneg ht.le (Nat.cast_nonneg J)]
  refine ⟨μ,Sampled.coin_prob _ (by simpa using ht1),hμ ▸ ht,hμ ▸ htε,R,?_⟩
  intro quota hq T hT
  rw [hμ]
  have each (i : Fin n) :
      let ch := (Fintype.equivFin (C × Fin J)).symm i
      SlotHall.bound (1-τ^(4*ch.2.val)) (quota ch.1) ≤ δ := by
    intro ch
    rcases hq ch.1 with zero|enough
    · simpa [zero,SlotHall.bound] using hδ.le
    · exact hstep ch.2 _ ((Finset.single_le_sum (fun t _ => Nat.zero_le (step t))
        (Finset.mem_univ ch.2)).trans enough)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hδ' : δ*(2*((n:ℝ)+1)) = ε := (div_mul_cancel₀ _ (by positivity))
  have hT' : (T:ℝ)*τ ≤ J*τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) ht.le
  change _ + (∑ i : Fin n, _) ≤ _
  linarith

/-- The same prime supplies an arbitrarily large q and a quadratic field
over the prime field, coprime to the already fixed phase modulus. -/
theorem prime_quadratic (M Q : ℕ) (hM : 0<M) :
    ∃ (p : ℕ) (_ : Fact p.Prime), Q ≤ p ∧ p.Coprime M ∧
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod p) K),
        Nat.card K = p^2 := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max Q (M+1))
  letI : Fact p.Prime := ⟨prime⟩
  let K := GaloisField p 2
  have card : Nat.card K = p^2 := GaloisField.card p 2 (by decide)
  letI : Finite K := (Nat.card_pos_iff.mp (by rw [card]; exact pow_pos prime.pos _)).2
  refine ⟨p,inferInstance,(le_max_left ..).trans hp,prime.coprime_iff_not_dvd.mpr ?_,
    K,inferInstance,Fintype.ofFinite K,inferInstance,card⟩
  intro hd
  have := Nat.le_of_dvd hM hd
  omega

#print axioms hall_parameters
#print axioms prime_quadratic
end ROCore.Registered
