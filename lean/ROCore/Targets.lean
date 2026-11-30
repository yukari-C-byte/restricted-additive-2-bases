import ROCore.Discrete
import ROCore.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace ROCore
open Filter Topology

/-- The three outstanding end-to-end assertions are propositions, with no proof constants. -/
def VariationalLimit : Prop := ∀ (w v : ℝ), 0 < w → 0 < v →
  Tendsto (fun n : ℕ => F w v n / Real.sqrt n) atTop (𝓝 (T w v))

def MinimumAttained : Prop := ∀ (w v : ℝ), 0 < w → 0 < v →
  ∃ μ ν : FM, Feasible μ ν ∧ cost w v μ ν = T w v

def HeightLimits : Prop :=
  Tendsto (fun n : ℕ => (K4 n : ℝ) / Real.sqrt n) atTop (𝓝 (T 2 1)) ∧
  Tendsto (fun n : ℕ => (K6 n : ℝ) / Real.sqrt n) atTop (𝓝 (T 2 2))

/-- The quantifiers in the recovery step of M16-08. -/
def FullWidthRecovery : Prop := ∀ (w v : ℝ), 0 < w → 0 < v →
  ∀ μ ν : FM, Feasible μ ν → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∃ b c, RO.PairOK n b c ∧
      (w * b.card + v * c.card) / Real.sqrt n ≤ cost w v μ ν + ε

theorem heightLimits_of_variationalLimit (h : VariationalLimit) : HeightLimits := by
  constructor
  · simpa only [height4_eq_F (R := ℝ)] using h 2 1 (by norm_num) (by norm_num)
  · simpa only [height6_eq_F (R := ℝ)] using h 2 2 (by norm_num) (by norm_num)

#print axioms heightLimits_of_variationalLimit
end ROCore
