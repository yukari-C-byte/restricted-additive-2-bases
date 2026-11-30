import ROCore.SampledBlocks

noncomputable section
namespace ROCore.Sampled
open Set MeasureTheory PhaseSampling
open scoped ENNReal NNReal BigOperators

variable {M : ℕ} [NeZero M]

/-- A finite constant for both physical rows, fixed before choosing the aperture. -/
def rowBound (B D : ZMod M → FM) : ℝ≥0 := ∑ r, ((B r).mass + (D r).mass)

private theorem rowBound_ge (B D : ZMod M → FM) (b : Bool) (r : ZMod M) :
    ((if b then D else B) r).mass ≤ rowBound B D := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun r => (B r).mass + (D r).mass)
    (fun _ _ => zero_le _) (Finset.mem_univ r)
  cases b
  · exact (le_add_of_nonneg_right (zero_le _)).trans h
  · exact (le_add_of_nonneg_left (zero_le _)).trans h

/-- With k=n², the amplitude A*n gives a uniform A*C/n cap. The constant
is fixed before n and works for any value of the histogram scale m. -/
theorem square_cap (m n : ℕ) (hn : 0 < n) (A : ℝ≥0) (B D : ZMod M → FM)
    (j : Site M (m+n^2)) :
    prob (m := m) (k := n^2) (A*n) B D j ≤ (↑(A*rowBound B D/n) : ℝ≥0∞) := by
  let R := if j.1 then D else B
  have h := intensity_cap m (pow_pos hn 2) (A*n) R j.2.1 j.2.2
  unfold prob
  apply h.trans
  rw [← FiniteMeasure.ennreal_mass]
  have hn' : (n:ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have id : (A*n)*((n:ℝ≥0)^2)⁻¹*(R j.2.1).mass = A*(R j.2.1).mass/n := by
    field_simp <;> ring
  have inv : ((n^2:ℕ):ℝ≥0∞)⁻¹ = (↑(((n:ℝ≥0)^2)⁻¹) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (pow_ne_zero _ hn'), ENNReal.coe_pow, ENNReal.coe_natCast, Nat.cast_pow]
  rw [inv, ← ENNReal.coe_mul, ← ENNReal.coe_mul]
  apply ENNReal.coe_le_coe.mpr
  rw [← mul_assoc]
  exact id.le.trans (div_le_div_of_nonneg_right
    (mul_le_mul_left' (rowBound_ge B D j.1 j.2.1) A) (zero_le (n:ℝ≥0)))

/-- For m=h*n², k=n² the interleaved aperture has V+1=2*M*(m+k)
sites. Its collision constant is independent of n. -/
theorem square_sampling (h : ℕ) (A : ℝ≥0) (B D : ZMod M → FM) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ V : ℕ,
    V+1 = 2*M*(h*n^2+n^2) →
    ∀ j : Site M (h*n^2+n^2),
      prob (m := h*n^2) (k := n^2) (A*n) B D j ≤ 1 ∧
      (prob (m := h*n^2) (k := n^2) (A*n) B D j).toReal ≤ K / Real.sqrt (V+1) := by
  let S := A*rowBound B D
  let H : ℝ := 2*(M:ℝ)*(h+1)
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (S:ℝ)
  refine ⟨S * Real.sqrt H, by positivity, n₀+1, ?_⟩
  intro n hn V hV j
  have hn' : 0 < n := by omega
  have hp : (0:ℝ) < n := by exact_mod_cast hn'
  have hS : S ≤ n := by
    exact_mod_cast hn₀.le.trans (show (n₀:ℝ) ≤ n by exact_mod_cast (show n₀ ≤ n by omega))
  have hc := square_cap (h*n^2) n hn' A B D j
  have hfin : (↑(S/n) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hH : 0 < H := by dsimp [H]; have := NeZero.pos M; positivity
  have eq : (V:ℝ)+1 = H*(n:ℝ)^2 := by
    have hh : V+1 = (2*M*(h+1))*n^2 := by rw [hV]; ring
    dsimp [H]
    exact_mod_cast hh
  constructor
  · exact hc.trans (by exact_mod_cast (div_le_one (by exact_mod_cast hn' : (0:ℝ≥0)<n)).mpr hS)
  · apply (ENNReal.toReal_mono hfin hc).trans
    rw [eq,Real.sqrt_mul hH.le,Real.sqrt_sq hp.le,ENNReal.coe_toReal,NNReal.coe_div,NNReal.coe_natCast]
    exact le_of_eq (by field_simp [(Real.sqrt_pos.2 hH).ne',hp.ne'] <;> ring)

#print axioms square_cap
#print axioms square_sampling
end ROCore.Sampled
