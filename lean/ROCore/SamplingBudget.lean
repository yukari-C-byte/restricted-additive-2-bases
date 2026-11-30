import ROCore.SampledBlocks

noncomputable section
namespace ROCore.Sampled
open CrossCollisions
open scoped BigOperators NNReal

variable {M J : ℕ} [NeZero M]

/-- The concentration budget for any family of length-J blocks is eventually
strictly below one. R scales with the number of boards, even for an empty
family. The two row allowances grow linearly in n, as do their means. -/
theorem sampling_budget (A c : ℝ≥0) (μ ν : FM) (β ρ τ e K : ℝ)
    (hβ : 0 < β) (hρ : 0 < ρ) (hτ : 0 ≤ τ) (share : (J:ℝ)*M*τ ≤ ρ/4) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ V : ℕ, n^2 ≤ V+1 →
    ∀ (I : Type) [Fintype I] (boards : I → BlockQuota M J),
      (∀ i r, (boards i).slots r ≠ 0 → 1/(e^2*(boards i).floorMean r) ≤ τ) →
      let L := A*n
      let d := β*n
      let R := ρ*(Fintype.card I+1)
      (↑(L*c):ℝ)*μ.mass/d^2 + (↑(L*c):ℝ)*ν.mass/d^2 +
        (∑ i, (boards i).error e K V)/R < 1 := by
  let C := blockConstant J K
  let mass : ℝ := (A:ℝ)*c*((μ.mass:ℝ)+ν.mass)
  obtain ⟨a,ha⟩ := exists_nat_gt (C/(ρ/4))
  obtain ⟨b,hb⟩ := exists_nat_gt (mass/(β^2/4))
  refine ⟨a+b+1, fun n hn V hv I _ boards active => ?_⟩
  have hn' : 0 < n := by omega
  have nr : (0:ℝ) < n := by exact_mod_cast hn'
  have root : (n:ℝ) ≤ Real.sqrt (V+1) := Real.le_sqrt_of_sq_le (by exact_mod_cast hv)
  have hroot := nr.trans_le root
  have hc : C / Real.sqrt (V+1) ≤ ρ/4 := by
    apply (div_le_iff₀ hroot).mpr
    have h := (div_le_iff₀ (by positivity : 0 < ρ/4)).mp
      (ha.le.trans (show (a:ℝ) ≤ n by exact_mod_cast (show a ≤ n by omega)))
    exact h.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right root (by positivity : 0 ≤ ρ/4))
  have herr (i : I) : (boards i).error e K V ≤ ρ/2 := by
    have bound : (∑ _ : Fin J, ∑ r : ZMod M, if (boards i).slots r = 0 then 0
        else 1/(e^2*(boards i).floorMean r)) ≤ ∑ _ : Fin J, ∑ _ : ZMod M, τ := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro r _
      split_ifs with h
      · exact hτ
      · exact active i r h
    simp only [Finset.sum_const,Finset.card_univ,ZMod.card,Fintype.card_fin,nsmul_eq_mul] at bound
    unfold BlockQuota.error
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [C] at hc
    linarith only [bound,share,hc]
  have budget := Finset.sum_le_sum (s := Finset.univ) fun i _ => herr i
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at budget
  have hr : 0 < ρ*((Fintype.card I:ℝ)+1) := by positivity
  have hbadd : (∑ i, (boards i).error e K V)/(ρ*((Fintype.card I:ℝ)+1)) ≤ 1/2 := by
    apply (div_le_iff₀ hr).mpr
    linarith only [budget,hρ]
  have hm := (div_le_iff₀ (by positivity : 0 < β^2/4)).mp
    (hb.le.trans (show (b:ℝ) ≤ n by exact_mod_cast (show b ≤ n by omega)))
  have hrows : mass/(β^2*n) ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hm]
  have eq : (↑((A*n)*c):ℝ)*μ.mass/(β*n)^2 + (↑((A*n)*c):ℝ)*ν.mass/(β*n)^2 =
      mass/(β^2*n) := by
    simp only [NNReal.coe_mul,NNReal.coe_natCast,mass]
    field_simp [nr.ne',hβ.ne']
    ring
  dsimp only
  rw [eq]
  linarith only [hrows,hbadd]

#print axioms sampling_budget
end ROCore.Sampled
