import ROCore.PhaseSupply

noncomputable section
namespace ROCore.Sampled
open PhaseSampling PhaseTable Set MeasureTheory
open scoped NNReal ENNReal BigOperators
variable {M : ℕ} [NeZero M]

def amplitude (α : ℝ≥0) (q h M : ℕ) : ℝ≥0 := α*q*NNReal.sqrt (h*M)

def meanFloor (law : CyclicLaw M) (c : ℝ≥0) (σ : ℝ) (q : ℕ)
    (tag : Bool) (t r : ZMod M) : ℝ := σ*(q:ℝ)^2*(coefficient law c tag t r : ℝ)

/-- Choose q before the histogram width. Both layers share the amplitude,
color quotas, and all site probabilities on the same finite aperture.
The tail tolerance is per positive color and actual target. -/
theorem sampling_plan {μ ν : FM} (hf : Feasible μ ν) (law : CyclicLaw M)
    (c α : ℝ≥0) (hc : 1 ≤ c) (ha : 1 < α)
    (amp : ∀ t, 1 ≤ c^2*law.orientedNN t*2) (B D : ZMod M → FM)
    (splitRow : ∀ r, B r = scaleFM (c*weightNN law r) μ ∧ D r = scaleFM (c/M) ν)
    (hB : ∀ r, Supported (B r).toMeasure) (hD : ∀ r, Supported (D r).toMeasure)
    (h : ℕ) (hh : 0 < h) (τ : ℝ) (hτ : 0 < τ) (r₀ : ℕ) :
    ∃ σ e : ℝ, 0 < e ∧ ∃ Q : ℕ, ∀ q ≥ Q,
    ∃ slots : Bool × ZMod M → ZMod M → ℕ,
      (∀ z, ∑ r, slots z r = q^2+1) ∧
      (∀ z r, slots z r ≠ 0 → r₀ ≤ slots z r ∧
        (z.1 = false → allowed law z.2 r) ∧
        0 < meanFloor law c σ q z.1 z.2 r ∧
        (slots z r:ℝ) ≤ (1-e)*meanFloor law c σ q z.1 z.2 r ∧
        1/(e^2*meanFloor law c σ q z.1 z.2 r) ≤ τ) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let m := h*n^2
        let k := n^2
        let L := amplitude α q h M*n
        (∀ j : Site M (m+k), prob L B D j ≤ 1) ∧
        (∀ V : ℕ, V+1=2*M*(m+k) → ∀ j : Site M (m+k),
          (prob L B D j).toReal ≤ K / Real.sqrt (V+1)) ∧
        ∀ (z : Bool × ZMod M) r a, 2*(k:ℤ)-2 ≤ a → a ≤ 2*(m:ℤ)-1 →
          meanFloor law c σ q z.1 z.2 r ≤
            (load m k L B (if z.1 then D else B) z.2 r a).toReal := by
  classical
  let σ := (1+(α:ℝ)^2)/2
  let e := (σ-1)/(2*σ)
  have ha' : (1:ℝ) < α := by exact_mod_cast ha
  have hs : 1 < σ := by dsimp [σ]; nlinarith
  have hσ : 0 < σ := by linarith
  have he : 0 < e := div_pos (sub_pos.mpr hs) (by positivity)
  have margin : 1 < (1-e)*σ := by
    have eq : (1-e)*σ = (σ+1)/2 := by dsimp [e]; field_simp [hσ.ne']; ring
    rw [eq]
    linarith
  obtain ⟨Q,hhQ⟩ := phase_quotas law c hc amp σ e τ hσ he margin hτ r₀
  refine ⟨σ,e,he,Q+1,fun q hq => ?_⟩
  obtain ⟨s,hs'⟩ := hhQ q (by omega)
  refine ⟨s,fun z => (hs' z).1,?_,?_⟩
  · intro z r hr
    have hp := (hs' z).2.1 r hr
    refine ⟨(hs' z).2.2.1 r hp,?_,(hs' z).2.2.2 r hr⟩
    intro tag
    by_contra neg
    simp [coefficient,tag,neg] at hp
  · let A := amplitude α q h M
    obtain ⟨K,hK,n₁,cap⟩ := square_sampling h A B D
    have hm : 0 < M := NeZero.pos M
    have hq' : 0 < q := by omega
    have slack : (σ*(q:ℝ)^2)*h*M < (A:ℝ)^2 := by
      have id : (A:ℝ)^2 = (α:ℝ)^2*((q:ℝ)^2*h*M) := by
        simp only [A,amplitude,NNReal.coe_mul,Real.coe_sqrt,NNReal.coe_natCast,mul_pow,
          Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        ring
      rw [id]
      calc
        _ = σ*((q:ℝ)^2*h*M) := by ring
        _ < _ := mul_lt_mul_of_pos_right (by dsimp [σ]; nlinarith : σ < (α:ℝ)^2) (by positivity)
    obtain ⟨n₂,supply⟩ := square_load_scale (M := M) h hh A _ slack
    refine ⟨K,hK,n₁+n₂+1,fun n hn => ?_⟩
    let W := h*n^2+n^2
    have hn' : 0 < n := by omega
    have vpos : 0 < 2*M*W := Nat.mul_pos (by positivity) (Nat.add_pos_right _ (pow_pos hn' _))
    have valid (j : Site M W) := (cap n (by omega) (2*M*W-1) (Nat.sub_add_cancel vpos) j).1
    refine ⟨valid,fun V eq j => (cap n (by omega) V eq j).2,?_⟩
    intro z r a lo hi
    have scaled := supply n (by omega)
    have hhload := coefficient_load hf law c (A*n) B D splitRow (Nat.mul_pos hh (pow_pos hn' _))
      (pow_pos hn' _) valid hB hD z.1 z.2 r a lo hi
    apply le_trans _ hhload
    apply mul_le_mul_of_nonneg_right _ (NNReal.coe_nonneg _)
    simpa only [NNReal.coe_mul,NNReal.coe_natCast] using scaled

#print axioms sampling_plan
end ROCore.Sampled
