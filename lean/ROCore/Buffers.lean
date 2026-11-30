import ROCore.BuffersSchedule
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace ROCore.Buffers
open RO0001.DigitFamily Filter Topology

private theorem price_threshold (C a : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ((n+C:ℕ):ℝ)^a ≤ (1+ε)*(n:ℝ)^a := by
  have lim : Tendsto (fun n : ℕ => (1 + (C:ℝ)/n)^a) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat C)).pow a
  obtain ⟨N,hn⟩ := eventually_atTop.mp (lim.eventually_lt_const (by linarith : 1 < 1+ε))
  refine ⟨N,fun n hN hn₀ => ?_⟩
  have hp : (0:ℝ) < n := by exact_mod_cast hn₀
  have q := mul_le_mul_of_nonneg_right (hn n hN).le (pow_nonneg hp.le a)
  rw [← mul_pow,add_mul,one_mul,div_mul_cancel₀ _ hp.ne'] at q
  simpa using q

/-- For arbitrary error, cost tolerance, requested lower bound and positive modulus,
one fixed family of integer buffers serves every color pair. -/
theorem exists_buffers (k M H : ℕ) (hk : 0 < k) (hM : 0 < M)
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ P : ℕ, H < P ∧ P.Coprime M ∧ ∃ W : System k P,
      (∀ i, ((W.outer i).card : ℝ) ≤ (1+ε)*Real.sqrt P) ∧
      (W.middle.card : ℝ) ≤ (1+ε)*Real.sqrt P ∧
      ∀ i j, j < i → ((W.bad i j).card : ℝ) < η*P := by
  obtain ⟨s₀,hs₀⟩ := DigitWords.enough_positions hη
  let s := s₀+1
  have hs : (31/32 : ℝ)^s < η := (pow_le_pow_of_le_one (by norm_num : 0 ≤ (31/32:ℝ)) (by norm_num)
    (show s₀ ≤ s by omega)).trans_lt hs₀
  let a := length k s
  have ha : 0 < a := Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hk hk)
  obtain ⟨n₀,hn⟩ := price_threshold (k.factorial+1) a ε hε
  let L := n₀+H+4
  let h := L*M
  have hL : L ≤ h := Nat.le_mul_of_pos_right _ hM
  have hlarge : h ≤ p k h := by
    have hfact := Nat.mul_le_mul_right h (show 1 ≤ k.factorial from k.factorial_pos)
    dsimp [p]
    simp only [Nat.one_mul] at hfact
    omega
  have hp : 3 ≤ p k h := by dsimp [L] at hL; omega
  have h8 : 8 ≤ modulus k h := (by decide : 8 ≤ 3*3).trans (Nat.mul_le_mul hp hp)
  let P := (modulus k h)^a
  have hPP : p k h ≤ P := by
    have hb : p k h ≤ modulus k h := Nat.le_mul_of_pos_right _ (by omega)
    have ht := pow_le_pow_right₀ (show 1 ≤ modulus k h by omega) (show 1 ≤ a by omega)
    exact hb.trans (by simpa only [pow_one] using ht)
  have hco : (p k h).Coprime M := by
    change (1 + k.factorial*(L*M)).Coprime M
    rw [← Nat.mul_assoc,Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hP : 0 < P := by omega
  obtain ⟨W,hr,hm,hb⟩ := scheduled k h s (by dsimp [L] at hL; omega) h8
  have cop : P.Coprime M := (Nat.coprime_pow_left_iff ha _ _).mpr
    (Nat.coprime_mul_iff_left.mpr ⟨hco,hco⟩)
  refine ⟨P,by dsimp [L] at hL; omega,cop,W,?_⟩
  have rt : Real.sqrt P = (p k h : ℝ)^a := by
    simp only [P,modulus,Nat.cast_pow,Nat.cast_mul,mul_pow]
    exact Real.sqrt_mul_self (by positivity)
  have cost : (((p k h+k.factorial+1)^a:ℕ):ℝ) ≤ (1+ε)*Real.sqrt P := by
    rw [rt]
    simpa only [Nat.cast_pow, Nat.add_assoc] using hn (p k h) (by dsimp [L] at hL; omega) (by omega)
  refine ⟨fun i => (show ((W.outer i).card:ℝ) ≤ _ by exact_mod_cast hr i).trans cost,
    (show (W.middle.card:ℝ) ≤ _ by exact_mod_cast hm).trans cost,?_⟩
  intro i j hij
  have cc : (32:ℝ)^s * (W.bad i j).card ≤ 31^s * (P:ℝ) := by exact_mod_cast hb i j hij
  have estimate : ((W.bad i j).card:ℝ) ≤ (31/32:ℝ)^s * P := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [cc]
  exact estimate.trans_lt (mul_lt_mul_of_pos_right hs (by exact_mod_cast hP))

#print axioms exists_buffers
end ROCore.Buffers
