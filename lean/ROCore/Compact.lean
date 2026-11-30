import ROCore.Continuous
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Compactness on a compact carrier via ultrafilter limits of integrals
and the Riesz representation theorem in the pinned library. -/
noncomputable section
namespace ROCore
open MeasureTheory Filter Set Topology
open scoped CompactlySupported NNReal ENNReal BoundedContinuousFunction

private theorem real_mass {X : Type*} [MeasurableSpace X] (μ : FiniteMeasure X) :
    μ.toMeasure.real univ = (μ.mass:ℝ) := by
  rw [measureReal_def, ← FiniteMeasure.ennreal_mass]
  rfl

theorem compact_mass {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (C : ℝ≥0) :
    IsCompact {μ : FiniteMeasure X | μ.mass ≤ C} := by
  apply isCompact_iff_ultrafilter_le_nhds'.2
  intro l hl
  let test := fun (g : C_c(X,ℝ)) (μ : FiniteMeasure X) => ∫ x, g x ∂μ.toMeasure
  have lim (g : C_c(X,ℝ)) : ∃ a : ℝ, Tendsto (test g) l (𝓝 a) := by
    let b := BoundedContinuousFunction.mkOfCompact g.toContinuousMap
    let R := ‖b‖*(C:ℝ)
    have hmem : Icc (-R) R ∈ l.map (test g) := by
      change {μ | test g μ ∈ Icc (-R) R} ∈ l
      filter_upwards [hl] with μ hμ
      have B := norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
        (f := fun x => g x) (C := ‖b‖) (Eventually.of_forall fun x => b.norm_coe_le_norm x)
      rw [real_mass] at B
      exact abs_le.mp (B.trans (mul_le_mul_of_nonneg_left
        (show (μ.mass:ℝ) ≤ C by exact_mod_cast hμ) (norm_nonneg _)))
    obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
    exact ⟨a,by simpa only [Tendsto,Ultrafilter.coe_map] using ha⟩
  choose L hL using lim
  let A : C_c(X,ℝ) →ₗ[ℝ] ℝ := {
    toFun := L
    map_add' := by
      intro g k
      apply tendsto_nhds_unique (hL (g+k))
      convert (hL g).add (hL k) using 1
      funext μ
      exact integral_add (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
        (k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport)
    map_smul' := by
      intro c g
      apply tendsto_nhds_unique (hL (c • g))
      convert (hL g).const_smul c using 1
      funext μ
      exact integral_smul c _
  }
  have pos : ∀ g, 0 ≤ g → 0 ≤ A g := fun g hg =>
    ge_of_tendsto' (hL g) (fun μ => integral_nonneg (fun x => hg x))
  let ρ := RealRMK.rieszMeasure pos
  let oneTest : C_c(X,ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
  have h1 : A oneTest ≤ C := by
    apply le_of_tendsto (hL oneTest)
    filter_upwards [hl] with μ hμ
    simpa [test,oneTest,real_mass] using (show (μ.mass:ℝ) ≤ C by exact_mod_cast hμ)
  have hm : ρ univ ≤ (C:ℝ≥0∞) := by
    apply (RealRMK.rieszMeasure_le_of_eq_one pos (f := oneTest) (fun _ => zero_le_one)
      isCompact_univ (fun _ _ => rfl)).trans
    simpa using ENNReal.ofReal_le_ofReal h1
  let ν : FiniteMeasure X := ⟨ρ, ⟨hm.trans_lt ENNReal.coe_lt_top⟩⟩
  refine ⟨ν, ?_, ?_⟩
  · change ν.mass ≤ C
    exact_mod_cast (FiniteMeasure.ennreal_mass (μ := ν)).le.trans hm
  · change Tendsto id l (𝓝 ν)
    apply FiniteMeasure.tendsto_of_forall_integral_tendsto
    intro g
    let f : C_c(X,ℝ) := ⟨g.toContinuousMap,HasCompactSupport.of_compactSpace _⟩
    have E : ∫ x, f x ∂ν.toMeasure = L f := RealRMK.integral_rieszMeasure pos f
    exact E ▸ hL f

/-- Weak domination by a fixed finite measure is closed on the real line. -/
theorem weak_dominates {ι : Type*} {l : Filter ι} [l.NeBot] {μ : FM} {m : ι → FM}
    (lim : Tendsto m l (𝓝 μ)) (σ : FM) (good : ∀ᶠ i in l, σ.toMeasure ≤ (m i).toMeasure) :
    σ.toMeasure ≤ μ.toMeasure := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [hs.measure_eq_iSup_isCompact σ.toMeasure]
  refine iSup_le fun k => iSup_le fun hks => iSup_le fun hk => ?_
  have H := FiniteMeasure.limsup_measure_closed_le_of_tendsto lim hk.isClosed
  have h : (σ.toMeasure k) ≤ l.limsup (fun i => (m i).toMeasure k) := by
    simpa only [limsup_const] using Filter.limsup_le_limsup (good.mono fun i hi => hi k)
  exact h.trans (H.trans (measure_mono hks))

#print axioms compact_mass
#print axioms weak_dominates
end ROCore
