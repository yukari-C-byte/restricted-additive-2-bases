import ROCore.FinalTheorems
import ROCore.MatchingFamily
import ROCore.UniversalLaw

open Filter Asymptotics

example : ROCore.FullWidthRowRecovery ∧ ROCore.VariationalLimit ∧ ROCore.MinimumAttained :=
  ROCore.m16_08

example :
    ((fun n : ℕ => (ROCore.K4 n : ℝ) - ROCore.T 2 1 * Real.sqrt n)
      =o[atTop] (fun n : ℕ => Real.sqrt n)) ∧
    ((fun n : ℕ => (ROCore.K6 n : ℝ) - ROCore.T 2 2 * Real.sqrt n)
      =o[atTop] (fun n : ℕ => Real.sqrt n)) := ROCore.m16_09

#check ROCore.m16_08
#check ROCore.m16_09
#check RO0001.Matching.mc16_5
#check ROCore.PhaseTable.universal_phase
#check ROCore.PhaseTable.universal_oriented_phase
#print axioms ROCore.m16_08
#print axioms ROCore.m16_09
#print axioms RO0001.Matching.mc16_5
#print axioms ROCore.PhaseTable.universal_phase
#print axioms ROCore.PhaseTable.universal_oriented_phase
