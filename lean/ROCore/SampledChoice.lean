import ROCore.SampledSeed

noncomputable section
namespace ROCore.Sampled
open MeasureTheory Set PhaseSampling PhaseTable
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

def badCount {Ω I : Type*} [Fintype I] (bad : I → Set Ω) (ω : Ω) : ℕ :=
  (Finset.univ.filter (fun i => ω ∈ bad i)).card

/-- All blocks and both costs are evaluated on the same sample. Arbitrary
dependence among blocks is permitted. -/
theorem choose_shared {Ω I : Type*} [Fintype Ω] [Fintype I] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω) (bad : I → Set Ω) (R : ℝ) (hR : 0 < R) (pa pb : ℝ) (err : I → ℝ)
    (hA : P.real A ≤ pa) (hB : P.real B ≤ pb) (hbad : ∀ i, P.real (bad i) ≤ err i)
    (budget : pa+pb+(∑ i, err i)/R < 1) :
    ∃ ω, ω ∉ A ∧ ω ∉ B ∧ (badCount bad ω : ℝ) < R := by
  classical
  let F := {ω | R ≤ (badCount bad ω : ℝ)}
  have mean : avg P (fun ω => (badCount bad ω : ℝ)) = ∑ i, P.real (bad i) := by
    have he (ω : Ω) : (badCount bad ω : ℝ) = ∑ i, mark (bad i) ω := by
      simp [badCount, mark, Finset.sum_boole]
    simp_rw [he]
    simp only [avg,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => avg_mark P _)
  have fail : P.real F ≤ (∑ i, err i)/R := by
    apply (le_div_iff₀ hR).2
    rw [←avg_mark P F,avg,Finset.sum_mul]
    apply le_trans _ (Finset.sum_le_sum (fun i _ => hbad i))
    rw [←mean]
    apply Finset.sum_le_sum
    intro ω _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    by_cases h : ω ∈ F
    · simpa only [mark,if_pos h,one_mul] using (show R ≤ (badCount bad ω : ℝ) from h)
    · simp [mark,h]
  by_contra! none
  have cover : (univ : Set Ω) ⊆ A ∪ B ∪ F := by
    intro x _
    by_cases ha : x ∈ A
    · exact Or.inl (Or.inl ha)
    by_cases hb : x ∈ B
    · exact Or.inl (Or.inr hb)
    exact Or.inr (none x ha hb)
  have m := (measureReal_mono (μ := P) cover).trans (measureReal_union_le _ _)
  rw [measureReal_univ_eq_one] at m
  linarith only [m,measureReal_union_le (μ := P) A B,hA,hB,fail,budget]

/-- Realized outer and middle point counts, together with the number of
failed blocks of any prescribed family, in one concrete Bernoulli sample. -/
theorem two_row_seed {M m k : ℕ} [NeZero M] {I : Type*} [Fintype I]
    (hk : 0 < k) (L c : ℝ≥0) (B D : ZMod M → FM) (μ ν : FM)
    (valid : ∀ j, prob (m := m) (k := k) L B D j ≤ 1)
    (suppB : ∀ r, Supported (B r).toMeasure) (suppD : ∀ r, Supported (D r).toMeasure)
    (massB : (∑ r, (B r).toMeasure) = c • μ.toMeasure)
    (massD : (∑ r, (D r).toMeasure) = c • ν.toMeasure)
    (d e R : ℝ) (hd : 0 < d) (he : 0 < e) (hR : 0 < R)
    (bad : I → Set (Site M (m+k) → Bool)) (err : I → ℝ)
    (hbad : ∀ i, (Measure.pi (siteLaw (m := m) (k := k) L B D)).real (bad i) ≤ err i)
    (budget : (↑(L*c):ℝ)*μ.mass/d^2 + (↑(L*c):ℝ)*ν.mass/e^2 + (∑ i, err i)/R < 1) :
    ∃ ω : Site M (m+k) → Bool,
      ((realized (rowTest false) ω).card : ℝ) < (↑(L*c):ℝ)*μ.mass+d ∧
      ((realized (rowTest true) ω).card : ℝ) < (↑(L*c):ℝ)*ν.mass+e ∧
      (badCount bad ω : ℝ) < R := by
  let μj := siteLaw (m := m) (k := k) L B D
  haveI (j) : IsProbabilityMeasure (μj j) := coin_prob _ (valid j)
  have c₀ := (row_cost hk L c B D valid false μ suppB massB d hd).2
  have c₁ := (row_cost hk L c B D valid true ν suppD massD e he).2
  obtain ⟨ω, h₀, h₁, h⟩ := choose_shared (Measure.pi μj) _ _ bad R hR _ _ err c₀ c₁ hbad budget
  exact ⟨ω,lt_of_not_ge h₀,lt_of_not_ge h₁,h⟩

#print axioms choose_shared
#print axioms two_row_seed
end ROCore.Sampled
