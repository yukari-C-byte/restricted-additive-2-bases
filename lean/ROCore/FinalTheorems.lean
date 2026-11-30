import ROCore.TerminalSeed
import ROCore.StrongRecovery
import ROCore.Attainment
import ROCore.OriginalStatements

noncomputable section
namespace ROCore
open Filter Asymptotics

theorem rowSeedApproximation : RowSeedApproximation := finite_row_seed

theorem fullWidthRowRecovery : FullWidthRowRecovery :=
  rowRecovery_of_rowSeed rowSeedApproximation

theorem seedApproximation : SeedApproximation :=
  seedApproximation_of_rowSeed rowSeedApproximation

theorem fullWidthRecovery : FullWidthRecovery :=
  fullWidthRecovery_of_rowRecovery fullWidthRowRecovery

theorem variationalLimit : VariationalLimit :=
  variationalLimit_of_fullWidthRecovery fullWidthRecovery

theorem heightLimits : HeightLimits := heightLimits_of_variationalLimit variationalLimit

/-- Simultaneous full-width recovery, the positive-weight limit, and attainment. -/
theorem m16_08 : FullWidthRowRecovery ∧ VariationalLimit ∧ MinimumAttained :=
  ⟨fullWidthRowRecovery,variationalLimit,minimumAttained⟩

/-- The two physical rectangle heights, at every integer half-width tending to infinity. -/
theorem m16_09 :
    ((fun n : ℕ => (K4 n:ℝ)-T 2 1*Real.sqrt n) =o[atTop] (fun n : ℕ => Real.sqrt n)) ∧
    ((fun n : ℕ => (K6 n:ℝ)-T 2 2*Real.sqrt n) =o[atTop] (fun n : ℕ => Real.sqrt n)) :=
  height_remainders heightLimits

#print axioms rowSeedApproximation
#print axioms fullWidthRowRecovery
#print axioms seedApproximation
#print axioms fullWidthRecovery
#print axioms variationalLimit
#print axioms heightLimits
#print axioms m16_08
#print axioms m16_09
end ROCore
