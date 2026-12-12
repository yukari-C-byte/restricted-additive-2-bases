import Bridge.Carry

/-!
Recover the optional period and support data of Lemma 5.3.
The parameter choice and price estimate below are adapted from GPT Astra,
Discovery Lab, ROCore/Buffers.lean (Apache-2.0, e8da321f8ee2505bd352d2613b3c4c3cf797f0ca).
This version uses the public scheduled system directly to retain the modulus
and square witnesses hidden by the existential conclusion of exists_buffers.
-/

set_option autoImplicit false
namespace Comparison
open RO0001.DigitFamily ROCore.Buffers ROCore.BufferResponse

namespace CarryShape
open Filter Topology

/-- Reprove the elementary asymptotic estimate since price_threshold is private. -/
private theorem cost_bound (C a : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ((n : ℝ) + C) ^ a ≤ (1 + ξ) * (n : ℝ) ^ a := by
  have limit : Tendsto (fun n : ℕ => (1 + (C : ℝ) / n) ^ a) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat C)).pow a
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    (limit.eventually_lt_const (show (1 : ℝ) < 1 + ξ by linarith))
  refine ⟨n₀, fun n hn hnpos => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have bound := mul_le_mul_of_nonneg_right (hn₀ n hn).le (pow_nonneg hnR.le a)
  rwa [← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ hnR.ne'] at bound

/-- Retain the period's arithmetic properties on the very same system. -/
theorem scheduled_shape (K M H : ℕ) (hk : 0 < K) (hM : 0 < M)
    {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) :
    ∃ P : ℕ, H < P ∧ P.Coprime M ∧ Nat.ModEq M P 1 ∧ (∃ r : ℕ, P = r ^ 2) ∧
      ∃ W : ROCore.Buffers.System K P,
        (∀ i, ((W.outer i).card : ℝ) ≤ (1 + ξ) * Real.sqrt P) ∧
        (W.middle.card : ℝ) ≤ (1 + ξ) * Real.sqrt P ∧
        ∀ i j, j < i → ((W.bad i j).card : ℝ) ≤ η * P := by
  obtain ⟨s₀, hs₀⟩ := ROCore.DigitWords.enough_positions hη
  let s := s₀ + 1
  have hs : (31 / 32 : ℝ) ^ s ≤ η :=
    (pow_le_pow_of_le_one (by norm_num : 0 ≤ (31 / 32 : ℝ))
      (by norm_num) (Nat.le_succ s₀)).trans hs₀.le
  let a := ROCore.Buffers.length K s
  have ha : 0 < a := Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hk hk)
  obtain ⟨n₀, hn₀⟩ := cost_bound (K.factorial + 1) a hξ
  let L := n₀ + H + 4
  let h := L * M
  have hL : n₀ + H + 4 ≤ h := Nat.le_mul_of_pos_right L hM
  have hp : h ≤ p K h := (Nat.le_mul_of_pos_left h K.factorial_pos).trans
    (Nat.le_add_left _ _)
  have h3 : 3 ≤ p K h := by omega
  have h8 : 8 ≤ modulus K h := (by decide : 8 ≤ 3 * 3).trans (Nat.mul_le_mul h3 h3)
  let P := (modulus K h) ^ a
  have hpP : p K h ≤ P := by
    have hbase : p K h ≤ modulus K h := Nat.le_mul_of_pos_right _ (by omega)
    have hg := pow_le_pow_right₀ (show 1 ≤ modulus K h by omega) (show 1 ≤ a from ha)
    exact hbase.trans (by simpa only [pow_one] using hg)
  have hmod : Nat.ModEq M (p K h) 1 := by
    change (1 + K.factorial * (L * M)) % M = 1 % M
    rw [← Nat.mul_assoc, Nat.add_mod, Nat.mul_mod]
    simp
  have hco : (p K h).Coprime M := by
    change (1 + K.factorial * (L * M)).Coprime M
    rw [← Nat.mul_assoc, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hcop : P.Coprime M := (Nat.coprime_pow_left_iff ha _ _).mpr
    (Nat.coprime_mul_iff_left.mpr ⟨hco, hco⟩)
  have hres : Nat.ModEq M P 1 := by
    simpa only [one_mul, one_pow] using (hmod.mul hmod).pow a
  have hsq : P = (p K h) ^ a * (p K h) ^ a := mul_pow _ _ _
  obtain ⟨W, houter, hmiddle, hpairs⟩ := scheduled K h s (by omega) h8
  refine ⟨P, by omega, hcop, hres, ⟨(p K h) ^ a, by rw [sq, hsq]⟩, W, ?_⟩
  have cost : (((p K h + K.factorial + 1) ^ a : ℕ) : ℝ) ≤ (1 + ξ) * Real.sqrt P := by
    rw [hsq, Nat.cast_mul, Real.sqrt_mul_self (by positivity)]
    simpa only [Nat.cast_pow, Nat.add_assoc, Nat.cast_add] using
      hn₀ (p K h) (by omega) (by omega)
  refine ⟨fun i => (Nat.cast_le.mpr (houter i)).trans cost,
    (Nat.cast_le.mpr hmiddle).trans cost, ?_⟩
  intro i j hij
  have bound : (32 : ℝ) ^ s * (W.bad i j).card ≤ 31 ^ s * (P : ℝ) := by
    exact_mod_cast hpairs i j hij
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg P))
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact bound

end CarryShape

/-- The optional construction specification, including mixed coverage at bad digits. -/
theorem carryShape53 : RO0001.Lemma53Construction := by
  intro k M hM ξ hξ N
  let K := k + 1
  have hk : 0 < K := Nat.succ_pos k
  have hkR : (0 : ℝ) < K := by exact_mod_cast hk
  let η := (ξ / 2) / (K : ℝ) ^ 2
  have hη : 0 < η := div_pos (by positivity) (by positivity)
  obtain ⟨H, hH⟩ := exists_nat_gt (2 / ξ)
  obtain ⟨P, hP, hcop, hres, hsq, W, ho, hm, hpairs⟩ :=
    CarryShape.scheduled_shape K M (max N H) hk hM hξ hη
  have hHP : H < P := (le_max_right N H).trans_lt hP
  have hlarge : 2 < (P : ℝ) * ξ :=
    (div_lt_iff₀ hξ).mp (hH.trans (by exact_mod_cast hHP : (H : ℝ) < P))
  have hb := bad_size W η hη.le hpairs
  have coeff : (K : ℝ) ^ 2 * η = ξ / 2 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by positivity)
  rw [coeff] at hb
  have hbad : ((bad W).card : ℝ) ≤ ξ * P := by linarith only [hb, hlarge]
  refine ⟨P, (le_max_left N H).trans_lt hP, hcop, hres, hsq, _, _,
    Carry.transport (k := k) W ho hm hbad, ?_, ?_⟩
  · let t : Fin P := ⟨0, by omega⟩
    have hz : t ∈ bad W := Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    exact Finset.mem_image.mpr ⟨t, hz, rfl⟩
  · intro i v hv
    obtain ⟨hlo, hhi⟩ := RO0001.Digits.mem_window.mp hv
    obtain ⟨x, hx, y, hy, hxy⟩ := W.mixed i.castSucc v.toNat (by omega)
    exact ⟨x, hx, y, hy, hxy.trans (Int.toNat_of_nonneg hlo)⟩

end Comparison
