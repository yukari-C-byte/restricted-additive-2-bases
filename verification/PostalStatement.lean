import PiEight

open Filter

example :
    Real.pi / 8 ≤ liminf (fun k : ℕ => (Postage.range k : ℝ) / (k : ℝ) ^ 2) atTop :=
  Postage.pi_eight

#check Postage.range
#check Postage.ordinary_le_range
#check Postage.endpoint_feasible
#check Postage.profile_mass
#check Postage.endpoint_middle_mass
#check Postage.pi_eight
#print axioms Postage.pi_eight
