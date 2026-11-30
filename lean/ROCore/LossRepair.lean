import ROCore.Continuous

noncomputable section
namespace ROCore
open MeasureTheory Set
open scoped ENNReal NNReal

/-- Scalar multiplication commutes with additive real convolution. -/
theorem smul_conv_left (a : ℝ≥0) (μ ν : Measure ℝ) [SFinite ν] :
    (a • μ).conv ν = a • μ.conv ν := by
  have hp : (a • μ).prod ν = a • μ.prod ν := by
    ext s hs
    simp only [Measure.prod_apply hs, Measure.smul_apply, MeasureTheory.lintegral_smul_measure,
      ENNReal.smul_def, smul_eq_mul]
  rw [Measure.conv, hp, Measure.map_smul]
  rfl

theorem shift_conv (t : ℝ) (μ : Measure ℝ) [SFinite μ] :
    (Measure.dirac t).conv μ = μ.map (t + ·) := by
  rw [Measure.conv, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Fold the two halves of a defect measure into the physical interval. -/
def foldLoss (σ : Measure ℝ) : Measure ℝ :=
  σ.restrict (Icc 0 1) + (σ.restrict (Icc 1 2)).map (fun x => x-1)

private instance (σ : Measure ℝ) [IsFiniteMeasure σ] : IsFiniteMeasure (foldLoss σ) := by
  unfold foldLoss
  infer_instance

private def anchors : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
private instance : IsFiniteMeasure anchors := by unfold anchors; infer_instance

theorem fold_supported (σ : Measure ℝ) : Supported (foldLoss σ) := by
  have disj : (fun x : ℝ => x-1) ⁻¹' (Icc 0 1)ᶜ ∩ Icc 1 2 = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro x h
    have hn : ¬(0 ≤ x-1 ∧ x-1 ≤ 1) := h.1
    exact hn ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
  simp only [Supported, foldLoss, Measure.add_apply, Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => x-1)) measurableSet_Icc.compl,
    Measure.restrict_apply measurableSet_Icc.compl, Measure.restrict_apply
      ((measurable_sub_const 1) measurableSet_Icc.compl), disj, compl_inter_self,
      measure_empty, add_zero, zero_add]
  rw [Measure.restrict_apply' measurableSet_Icc, disj, measure_empty]

theorem fold_mass_le (σ : Measure ℝ) : foldLoss σ univ ≤ σ univ + σ univ := by
  simp only [foldLoss, Measure.add_apply, Measure.map_apply (by fun_prop : Measurable
    (fun x : ℝ => x-1)) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  exact add_le_add (measure_mono (subset_univ _)) (measure_mono (subset_univ _))

private theorem fold_cover (σ : Measure ℝ) [IsFiniteMeasure σ] :
    σ.restrict (Icc 0 2) ≤ anchors.conv (foldLoss σ) := by
  let lo := σ.restrict (Icc 0 1)
  let hi := σ.restrict (Icc 1 2)
  let back := hi.map (fun x : ℝ => x-1)
  have inv : (Measure.dirac (1 : ℝ)).conv back = hi := by
    rw [shift_conv, show back = hi.map (fun x => x-1) from rfl,
      Measure.map_map (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using (Measure.map_id (μ := hi))
  have cover : Icc (0 : ℝ) 2 ⊆ Icc 0 1 ∪ Icc 1 2 := by
    rintro x ⟨hx,hx'⟩
    rcases le_total x 1 with h | h
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨h,hx'⟩
  have h₀ := (Measure.restrict_mono_set σ cover).trans (Measure.restrict_union_le _ _)
  refine h₀.trans ?_
  change lo + hi ≤ (Measure.dirac (0 : ℝ) + Measure.dirac 1).conv (lo + back)
  rw [Measure.add_conv, Measure.dirac_zero_conv, Measure.conv_add, inv]
  exact add_le_add (Measure.le_add_right le_rfl) (Measure.le_add_left le_rfl)

/-- A measure defect, even an atomic one, has a square-convolution repair.
The parameter a balances the two anchors against the mass folded back. -/
theorem repair_measure (σ : Measure ℝ) [IsFiniteMeasure σ] (a : ℝ≥0) (ha : a ≠ 0) :
    ∃ τ : FM, Supported τ.toMeasure ∧ σ.restrict (Icc 0 2) ≤ τ.toMeasure.conv τ.toMeasure ∧
      τ.toMeasure univ ≤ (a : ℝ≥0∞) * 2 + ((a⁻¹ : ℝ≥0) : ℝ≥0∞) * (σ univ + σ univ) := by
  let A := a • anchors
  let B := a⁻¹ • foldLoss σ
  have hscaled : A.conv B = anchors.conv (foldLoss σ) := by
    dsimp only [A,B]
    rw [smul_conv_left, Measure.conv_comm anchors, smul_conv_left,
      Measure.conv_comm (foldLoss σ), smul_smul, mul_inv_cancel₀ ha, one_smul]
  refine ⟨⟨A+B,inferInstance⟩,?_,?_,?_⟩
  · have hA : Supported anchors := by
      simp [Supported, anchors, Measure.dirac_apply' _ measurableSet_Icc.compl]
    change (A+B) _ = 0
    simp only [A,B,Measure.add_apply,Measure.smul_apply,show anchors _ = 0 from hA,
      show foldLoss σ _ = 0 from fold_supported σ,smul_zero,add_zero]
  · change _ ≤ (A+B).conv (A+B)
    rw [Measure.add_conv, Measure.conv_add A]
    exact (fold_cover σ).trans (hscaled ▸ Measure.le_add_right (Measure.le_add_left le_rfl))
  · change (A+B) univ ≤ _
    simp only [A,B,anchors,Measure.add_apply,Measure.smul_apply,measure_univ,
      ENNReal.smul_def,smul_eq_mul]
    norm_num only [one_add_one_eq_two]
    exact add_le_add_left (mul_le_mul_left' (fold_mass_le σ) _) _

private theorem restore_layer {α β σ τ target : Measure ℝ}
    [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure τ]
    (hrestrict : target.restrict (Icc 0 2) = target) (defect : target ≤ α.conv β + σ)
    (fixed : σ.restrict (Icc 0 2) ≤ τ.conv τ) :
    target ≤ (α+τ).conv (β+τ) := by
  have h := Measure.restrict_mono_measure defect (Icc 0 2)
  rw [hrestrict, Measure.restrict_add] at h
  rw [Measure.add_conv, Measure.conv_add, Measure.conv_add]
  exact h.trans (add_le_add
    (Measure.le_add_right Measure.restrict_le_self) (Measure.le_add_left fixed))

/-- Repair both layers with a common row addition of mass at most 4a
whenever their shared defect has mass at most a². -/
theorem repair_layers (μ ν σ : FM) (hm : Supported μ.toMeasure) (hn : Supported ν.toMeasure)
    (hs : Lambda + Lambda ≤ μ.toMeasure.conv μ.toMeasure + σ.toMeasure)
    (hc : Lambda ≤ μ.toMeasure.conv ν.toMeasure + σ.toMeasure)
    (a : ℝ≥0) (ha : a ≠ 0) (bound : σ.mass ≤ a * a) :
    ∃ u v : FM, Feasible u v ∧ u.mass ≤ μ.mass + 4*a ∧ v.mass ≤ ν.mass + 4*a := by
  obtain ⟨τ, ht, hfixed, hsize⟩ := repair_measure σ.toMeasure a ha
  have ht' : τ.mass ≤ 4*a := by
    rw [← FiniteMeasure.ennreal_mass, ← FiniteMeasure.ennreal_mass] at hsize
    have t : τ.mass ≤ a * 2 + a⁻¹ * (σ.mass + σ.mass) := by exact_mod_cast hsize
    calc
      _ ≤ _ := t
      _ ≤ a*2 + a⁻¹*(a*a + a*a) := by gcongr
      _ = _ := by rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]; ring
  let aug (p : FM) : FM := ⟨p.toMeasure + τ.toMeasure, inferInstance⟩
  have hmass (p : FM) : (aug p).mass = p.mass + τ.mass := by
    apply ENNReal.coe_injective
    simp only [ENNReal.coe_add, FiniteMeasure.ennreal_mass]
    rfl
  have hsup (p : FM) (hp : Supported p.toMeasure) : Supported (aug p).toMeasure := by
    change (p.toMeasure + τ.toMeasure) _ = 0
    rw [Measure.add_apply,hp,ht,add_zero]
  have hrestrict : Lambda.restrict (Icc 0 2) = Lambda := by simp [Lambda,Measure.restrict_restrict,measurableSet_Icc]
  refine ⟨aug μ,aug ν,⟨hsup μ hm,hsup ν hn,?_,restore_layer hrestrict hc hfixed⟩,?_,?_⟩
  · exact restore_layer (by rw [Measure.restrict_add,hrestrict]) hs hfixed
  · rw [hmass]; exact add_le_add_left ht' _
  · rw [hmass]; exact add_le_add_left ht' _

#print axioms repair_layers
#print axioms repair_measure
end ROCore






