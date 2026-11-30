import ROCore.IntervalMeasures
import ROCore.Targets

/-! Positive row weights bound each mass on a cost sublevel. Minimizing on the
compact feasible sublevel therefore attains the infimum over all real rows. -/
noncomputable section
namespace ROCore
open Set MeasureTheory
open scoped NNReal

theorem minimumAttained : MinimumAttained := by
  intro w v hw hv
  let f : IFM × IFM → ℝ := fun p => cost w v (realRow p.1) (realRow p.2)
  have formula (p : IFM × IFM) : f p = w * p.1.mass + v * p.2.mass := by
    simp only [f, cost, realRow_mass]
  have cf : Continuous f := by
    rw [show f = (fun p : IFM × IFM => w * p.1.mass + v * p.2.mass) from funext formula]
    exact (continuous_const.mul
      (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_fst))).add
      (continuous_const.mul
        (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_snd)))
  obtain ⟨μ₀, ν₀, h₀⟩ := feasible_nonempty
  obtain ⟨a, ha⟩ := realRow_surj μ₀ h₀.1
  obtain ⟨b, hb⟩ := realRow_surj ν₀ h₀.2.1
  let C := f (a,b)
  let S : Set (IFM × IFM) :=
    {p | Feasible (realRow p.1) (realRow p.2)} ∩ {p | f p ≤ C}
  have hS : IsClosed S := isClosed_intervalFeasible.inter (isClosed_le cf continuous_const)
  have hab : (a,b) ∈ S := by
    change Feasible (realRow a) (realRow b) ∧ f (a,b) ≤ f (a,b)
    exact ⟨by simpa only [ha, hb] using h₀, le_rfl⟩
  have hcompact : IsCompact S := by
    apply ((compact_mass (X := UnitI) (C/w).toNNReal).prod
      (compact_mass (X := UnitI) (C/v).toNNReal)).of_isClosed_subset hS
    intro p hp
    have h : w * (p.1.mass : ℝ) + v * (p.2.mass : ℝ) ≤ C := (formula p).symm.trans_le hp.2
    constructor
    · change p.1.mass ≤ (C/w).toNNReal
      apply NNReal.le_toNNReal_of_coe_le
      apply (le_div_iff₀ hw).2
      rw [mul_comm]
      exact (le_add_of_nonneg_right (mul_nonneg hv.le p.2.mass.coe_nonneg)).trans h
    · change p.2.mass ≤ (C/v).toNNReal
      apply NNReal.le_toNNReal_of_coe_le
      apply (le_div_iff₀ hv).2
      rw [mul_comm]
      exact (le_add_of_nonneg_left (mul_nonneg hw.le p.1.mass.coe_nonneg)).trans h
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn ⟨(a,b), hab⟩ cf.continuousOn
  refine ⟨realRow p.1, realRow p.2, hp.1, le_antisymm ?_ (T_le_cost hw.le hv.le hp.1)⟩
  apply le_csInf (costs_nonempty w v)
  rintro _ ⟨μ, ν, hμν, rfl⟩
  obtain ⟨x, rfl⟩ := realRow_surj μ hμν.1
  obtain ⟨y, rfl⟩ := realRow_surj ν hμν.2.1
  change f p ≤ f (x,y)
  by_cases h : f (x,y) ≤ C
  · exact isMinOn_iff.mp hmin (x,y) ⟨hμν,h⟩
  · exact hp.2.trans (le_of_not_ge h)

#print axioms minimumAttained
end ROCore
