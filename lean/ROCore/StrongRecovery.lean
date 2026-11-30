import ROCore.StockPrice

noncomputable section
namespace ROCore
open Filter Deployment Transfer

/-- The two row budgets must be met by the same seed, before assigning
positive objective weights. -/
def RowSeedApproximation : Prop := ∀ μ ν : FM, Feasible μ ν → ∀ δ : ℝ, 0 < δ →
  ∃ m l K : ℕ, 0 < l ∧ ∃ s : CoarseSeed m l K,
    seedPrice 1 0 s ≤ μ.mass+δ ∧ seedPrice 0 1 s ≤ ν.mass+δ

/-- M16-08, simultaneous point-count recovery in both original rows at
every sufficiently large integer half-width. -/
def FullWidthRowRecovery : Prop := ∀ μ ν : FM, Feasible μ ν → ∀ ε : ℝ, 0 < ε →
  ∃ N : ℕ, ∀ n ≥ N, ∃ B C, RO.PairOK n B C ∧
    (B.card:ℝ)/Real.sqrt n ≤ μ.mass+ε ∧ (C.card:ℝ)/Real.sqrt n ≤ ν.mass+ε

theorem rowRecovery_of_rowSeed (h : RowSeedApproximation) : FullWidthRowRecovery := by
  intro μ ν hf ε he
  have hε : 0 < ε/2 := by positivity
  obtain ⟨m,l,K,hl,s,hB,hC⟩ := h μ ν hf (ε/2) hε
  simp only [seedPrice,one_mul,zero_mul,add_zero,zero_add] at hB hC
  obtain ⟨N,hN⟩ := eventually_atTop.mp (normalized_seed hl s hε)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨B,C,ok,out,mid⟩ := hN n hn
  exact ⟨B,C,ok,by linarith only [hB,out],by linarith only [hC,mid]⟩

theorem seedApproximation_of_rowSeed (h : RowSeedApproximation) : SeedApproximation := by
  intro w v hw hv μ ν hf δ hδ
  let e := δ/(w+v)
  have ep : 0<e := div_pos hδ (add_pos hw hv)
  have eq : (w+v)*e=δ := mul_div_cancel₀ _ (add_pos hw hv).ne'
  obtain ⟨m,l,K,hl,s,hB,hC⟩ := h μ ν hf e ep
  refine ⟨m,l,K,hl,s,?_⟩
  simp only [seedPrice,one_mul,zero_mul,add_zero,zero_add] at hB hC
  dsimp only [cost]
  nlinarith only [mul_le_mul_of_nonneg_left hB hw.le,mul_le_mul_of_nonneg_left hC hv.le,eq]

theorem fullWidthRecovery_of_rowRecovery (h : FullWidthRowRecovery) : FullWidthRecovery := by
  intro w v hw hv μ ν hf ε he
  let e := ε/(w+v)
  have ep : 0<e := div_pos he (add_pos hw hv)
  have eq : (w+v)*e=ε := mul_div_cancel₀ _ (add_pos hw hv).ne'
  obtain ⟨N,hN⟩ := h μ ν hf e ep
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨B,C,ok,hB,hC⟩ := hN n hn
  refine ⟨B,C,ok,?_⟩
  rw [add_div,mul_div_assoc,mul_div_assoc]
  dsimp only [cost]
  nlinarith only [mul_le_mul_of_nonneg_left hB hw.le,mul_le_mul_of_nonneg_left hC hv.le,eq]

#print axioms rowRecovery_of_rowSeed
#print axioms seedApproximation_of_rowSeed
#print axioms fullWidthRecovery_of_rowRecovery
end ROCore
