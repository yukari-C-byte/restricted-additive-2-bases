import ROCore.SampledQuota
import ROCore.SampledBlocks

noncomputable section
namespace ROCore.Sampled
open PhaseTable PhaseSampling Finset
open scoped BigOperators NNReal ENNReal

/-- Round a lower intensity profile with total at least one. Every active
class has many slots, a multiplicative margin, and a prescribed tail bound. -/
theorem quotas_with_slack {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : 1 ≤ ∑ i, w i) (σ e τ : ℝ) (hσ : 0 < σ) (he : 0 < e)
    (margin : 1 < (1-e)*σ) (hτ : 0 < τ) (r₀ : ℕ) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∃ k : I → ℕ, ∑ i, k i = q^2+1 ∧
      (∀ i, k i ≠ 0 → 0 < w i) ∧ (∀ i, 0 < w i → r₀ ≤ k i) ∧
      ∀ i, k i ≠ 0 → let b := σ*(q:ℝ)^2*w i
        0 < b ∧ (k i:ℝ) ≤ (1-e)*b ∧ 1/(e^2*b) ≤ τ := by
  classical
  let W := ∑ i, w i
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one ht
  let p := fun i => w i / W
  have hp i : 0 ≤ p i := div_nonneg (hw _) hW.le
  have hn : ∑ i, p i = 1 := by simp only [p,←sum_div]; exact div_self hW.ne'
  obtain ⟨q₀,hq₀⟩ := large_quotas p hp hn r₀
  let d := (1-e)*σ-1
  have hd : 0 < d := sub_pos.mpr margin
  choose n bound using fun i => exists_nat_gt (max
    ((w i + Fintype.card I)/(d*w i)) (1/(τ*e^2*σ*w i)))
  refine ⟨q₀ + (∑ i, n i) + 1, fun q hq => ?_⟩
  have hsum : (∑ i, n i) ≤ q := by omega
  have hqpos : 0 < q := by omega
  have hsquare : q ≤ q^2 := by nlinarith
  obtain ⟨k,tot,zero,many,leq⟩ := hq₀ q (by omega)
  have pos i (hi : k i ≠ 0) : 0 < w i := by
    apply lt_of_le_of_ne (hw i)
    rintro hh
    exact hi (zero i (by simp [p,←hh]))
  refine ⟨k,tot,pos,fun i hi => many i (div_pos hi hW),?_⟩
  intro i hi
  have hwi := pos i hi
  have hni : n i ≤ q^2 := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (hsum.trans hsquare)
  have hb := (bound i).le.trans (show (n i:ℝ) ≤ (q:ℝ)^2 by exact_mod_cast hni)
  have ha := (div_le_iff₀ (mul_pos hd hwi)).mp ((le_max_left ..).trans hb)
  have hb' := (div_le_iff₀ (show 0 < τ*e^2*σ*w i by positivity)).mp ((le_max_right ..).trans hb)
  have hpw : p i ≤ w i := div_le_self (hw i) ht
  have hupper := le_trans (leq i) (add_le_add_right
    (mul_le_mul_of_nonneg_left hpw (Nat.cast_nonneg (q^2+1))) _)
  push_cast at hupper
  have bpos : 0 < σ*(q:ℝ)^2*w i := by positivity
  refine ⟨bpos,?_,(div_le_iff₀ (mul_pos (sq_pos_of_pos he) bpos)).mpr ?_⟩
  · dsimp [d] at ha
    linarith only [hupper,ha]
  · linarith only [hb']

variable {M : ℕ} [NeZero M]
attribute [local instance] Classical.propDecidable

/-- Coefficients of the common per-residue mean lower bounds after factoring
out L² U / M. The outer layer uses only its unique admissible orientation. -/
def coefficient (law : CyclicLaw M) (c : ℝ≥0) (tag : Bool) (t r : ZMod M) : ℝ≥0 :=
  if tag then c^2 * weightNN law r
  else if allowed law t r then 2*M*c^2*weightNN law r*weightNN law (t-r) else 0

theorem coefficient_total (law : CyclicLaw M) (c : ℝ≥0) (hc : 1 ≤ c)
    (amp : ∀ t, 1 ≤ c^2*law.orientedNN t*2) (tag : Bool) (t : ZMod M) :
    1 ≤ ∑ r, coefficient law c tag t r := by
  classical
  cases tag
  · apply (amp t).trans_eq
    unfold CyclicLaw.orientedNN
    simp only [coefficient, Bool.false_eq_true,if_false,allowed]
    rw [mul_right_comm,←mul_assoc,mul_sum]
    apply sum_congr rfl
    intro r _
    by_cases ok : law.edge r (t-r) ∧ law.select t r ∧ ¬law.select t (t-r)
    · simp only [if_pos ok]
      ring
    · simp only [if_neg ok,mul_zero]
  · simp only [coefficient,if_true,←mul_sum,weightNN_sum,mul_one]
    exact one_le_pow₀ hc

/-- A single q threshold works for both layers and every phase, before sampling. -/
theorem phase_quotas (law : CyclicLaw M) (c : ℝ≥0) (hc : 1 ≤ c)
    (amp : ∀ t, 1 ≤ c^2*law.orientedNN t*2)
    (σ e τ : ℝ) (hσ : 0 < σ) (he : 0 < e) (margin : 1 < (1-e)*σ)
    (hτ : 0 < τ) (r₀ : ℕ) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∃ k : Bool × ZMod M → ZMod M → ℕ,
      ∀ z, (∑ r, k z r) = q^2+1 ∧
        (∀ r, k z r ≠ 0 → 0 < coefficient law c z.1 z.2 r) ∧
        (∀ r, 0 < coefficient law c z.1 z.2 r → r₀ ≤ k z r) ∧
        ∀ r, k z r ≠ 0 → let b := σ*(q:ℝ)^2*(coefficient law c z.1 z.2 r:ℝ)
          0 < b ∧ (k z r:ℝ) ≤ (1-e)*b ∧ 1/(e^2*b) ≤ τ := by
  classical
  choose threshold spec using fun z : Bool × ZMod M =>
    quotas_with_slack (fun r => (coefficient law c z.1 z.2 r:ℝ)) (fun _ => NNReal.coe_nonneg _)
      (by simpa only [←NNReal.coe_sum,←NNReal.coe_one,NNReal.coe_le_coe] using
            (coefficient_total law c hc amp z.1 z.2)) σ e τ hσ he margin hτ r₀
  refine ⟨∑ z, threshold z,fun q hq => ?_⟩
  choose k hk using fun z => spec z q
    (le_trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ z)) hq)
  exact ⟨k,hk⟩

#print axioms quotas_with_slack
#print axioms coefficient_total
#print axioms phase_quotas
end ROCore.Sampled
