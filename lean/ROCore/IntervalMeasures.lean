import ROCore.WeakProduct
import Mathlib.Topology.Order.ProjIcc

noncomputable section
namespace ROCore
open MeasureTheory Set Filter Topology

abbrev UnitI := Icc (0 : ℝ) 1
abbrev IFM := FiniteMeasure UnitI

def realRow (m : IFM) : FM := m.map Subtype.val

theorem realRow_mass (m : IFM) : (realRow m).mass = m.mass := by
  change m.map Subtype.val univ = m univ
  rw [FiniteMeasure.map_apply _ measurable_subtype_coe MeasurableSet.univ, preimage_univ]

theorem realRow_supported (m : IFM) : Supported (realRow m).toMeasure := by
  change m.toMeasure.map Subtype.val (Icc (0 : ℝ) 1)ᶜ = 0
  rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
  have e : (Subtype.val : UnitI → ℝ) ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ := by
    ext x
    simp [x.property]
  simp [e]

theorem realRow_surj (μ : FM) (h : Supported μ.toMeasure) :
    ∃ m : IFM, realRow m = μ := by
  let π := projIcc (0 : ℝ) 1 zero_le_one
  have hπ : Measurable π := continuous_projIcc.measurable
  refine ⟨μ.map π, Subtype.ext ?_⟩
  change (μ.toMeasure.map π).map Subtype.val = μ.toMeasure
  rw [Measure.map_map measurable_subtype_coe hπ]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  have hin : ∀ᵐ x ∂μ.toMeasure, x ∈ Icc (0 : ℝ) 1 := ae_iff.mpr h
  filter_upwards [hin] with x hx
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one hx)

private def intervalConv (p : IFM × IFM) : FM :=
  (p.1.prod p.2).map (fun z : UnitI × UnitI => (z.1 : ℝ) + z.2)

private theorem intervalConv_eq (p : IFM × IFM) :
    (intervalConv p).toMeasure = (realRow p.1).toMeasure.conv (realRow p.2).toMeasure := by
  simp only [realRow, intervalConv, FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_prod,
    Measure.conv, Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
    Measure.map_map measurable_add (measurable_subtype_coe.prodMap measurable_subtype_coe)]
  rfl

private theorem continuous_intervalConv : Continuous intervalConv :=
  (FiniteMeasure.continuous_map (show Continuous (fun z : UnitI × UnitI => (z.1 : ℝ) + z.2)
    from (continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd))).comp continuous_prod_compact

theorem isClosed_intervalFeasible :
    IsClosed {p : IFM × IFM | Feasible (realRow p.1) (realRow p.2)} := by
  haveI : IsFiniteMeasure Lambda :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  let σ : FM := ⟨Lambda, inferInstance⟩
  refine isClosed_iff_forall_filter.2 fun p l hl hs hp => ?_
  have hall : ∀ᶠ q : IFM × IFM in l, Feasible (realRow q.1) (realRow q.2) :=
    le_principal_iff.mp hs
  have hdiag : Continuous (fun q : IFM × IFM => intervalConv (q.1,q.1)) :=
    continuous_intervalConv.comp (continuous_fst.prodMk continuous_fst)
  refine ⟨realRow_supported _, realRow_supported _, ?_, ?_⟩
  · rw [← intervalConv_eq (p.1,p.1)]
    apply weak_dominates ((hdiag.tendsto p).mono_left hp) (σ + σ)
    filter_upwards [hall] with q hq
    rw [intervalConv_eq]
    exact hq.2.2.1
  · rw [← intervalConv_eq p]
    apply weak_dominates ((continuous_intervalConv.tendsto p).mono_left hp) σ
    filter_upwards [hall] with q hq
    rw [intervalConv_eq]
    exact hq.2.2.2

#print axioms realRow_mass
#print axioms realRow_supported
#print axioms realRow_surj
#print axioms isClosed_intervalFeasible
end ROCore
