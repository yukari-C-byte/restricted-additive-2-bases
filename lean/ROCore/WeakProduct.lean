import ROCore.Compact
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace ROCore
open MeasureTheory Topology Filter Set
open scoped NNReal BoundedContinuousFunction

private def evalInt {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : FiniteMeasure X)
    (g : C(X,ℝ)) : ℝ := ∫ x, g x ∂μ.toMeasure

private theorem continuous_evalInt {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [CompactSpace X] [BorelSpace X] :
    Continuous fun p : FiniteMeasure X × C(X,ℝ) => evalInt p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  let fixed := fun q : FiniteMeasure X × C(X,ℝ) => evalInt q.1 p.2
  have hfixed : Continuous fixed :=
    (FiniteMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact p.2)).comp continuous_fst
  have bounds (q : FiniteMeasure X × C(X,ℝ)) :
      ‖evalInt q.1 q.2 - fixed q‖ ≤ ‖q.2-p.2‖ * (q.1.mass:ℝ) := by
    let B := fun g : C(X,ℝ) => BoundedContinuousFunction.mkOfCompact g
    change ‖(∫ x, q.2 x ∂q.1.toMeasure) - ∫ x, p.2 x ∂q.1.toMeasure‖ ≤ _
    have hq : Integrable (fun x => q.2 x) q.1.toMeasure := (B q.2).integrable _
    have hp : Integrable (fun x => p.2 x) q.1.toMeasure := (B p.2).integrable _
    rw [← integral_sub hq hp]
    have h := norm_integral_le_of_norm_le_const (μ := q.1.toMeasure)
      (Eventually.of_forall (fun x => (q.2 - p.2).norm_coe_le_norm x))
    simpa only [measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using h
  have hzero : Tendsto (fun q => evalInt q.1 q.2 - fixed q) (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) bounds
    have c : Continuous (fun q : FiniteMeasure X × C(X,ℝ) => ‖q.2-p.2‖ * (q.1.mass:ℝ)) :=
      (continuous_snd.sub continuous_const).norm.mul
        (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_fst))
    simpa using c.tendsto p
  simpa [ContinuousAt, fixed] using hzero.add (hfixed.tendsto p)

theorem continuous_prod_compact {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [CompactSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [CompactSpace Y] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] :
    Continuous fun p : FiniteMeasure X × FiniteMeasure Y => p.1.prod p.2 := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro g
  let G := g.toContinuousMap.curry
  let inner : C(FiniteMeasure Y × X,ℝ) :=
    ⟨fun r => evalInt r.1 (G r.2), continuous_evalInt.comp
      (continuous_fst.prodMk (G.continuous.comp continuous_snd))⟩
  have h : Continuous (fun q : FiniteMeasure X × FiniteMeasure Y =>
      evalInt q.1 (inner.curry q.2)) :=
    continuous_evalInt.comp (continuous_fst.prodMk (inner.curry.continuous.comp continuous_snd))
  have E (q : FiniteMeasure X × FiniteMeasure Y) :
      (∫ z, g z ∂(q.1.prod q.2).toMeasure) = evalInt q.1 (inner.curry q.2) :=
    integral_prod _ (g.integrable _)
  simpa only [E] using h.tendsto p

#print axioms continuous_prod_compact
end ROCore
