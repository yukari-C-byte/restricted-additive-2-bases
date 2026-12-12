import SPEC

/-! Inspect the elaborated interface and its logical dependencies. -/
set_option autoImplicit false
open RO0001

#check (Theorem31 : Prop)
#check (Theorem41 : Prop)
#check (Lemma42 : Prop)
#check (Lemma52 : Prop)
#check (Lemma53 : Prop)
#check (PhaseOne : Prop)
#check (Lemma42Exact : Prop)
#check (Lemma42Filled : Prop)
#check (Lemma52Construction : Prop)
#check (Lemma53Construction : Prop)

#print Theorem31
#print Theorem41
#print Lemma42
#print Lemma52
#print Lemma53
#print PhaseOne
#print Lemma42Exact
#print Lemma42Filled
#print Lemma52Construction
#print Lemma53Construction
#print PhaseLaw
#print PhaseLaw.density
#print PhaseLaw.hit
#print PhaseLaw.directed
#print Slot
#print Edge.touches
#print Edge.apart
#print Edge.same
#print Edge.realizes
#print price
#print Matchings
#print Candidates
#print Blocks.incident
#print Blocks.sameGroup
#print Blocks.Valid
#print Blocks.filled
#print Coord
#print Planes
#print Planes.V
#print Planes.axis
#print Planes.generator
#print Planes.line
#print Planes.plane
#print Planes.kills
#print Planes.reads
#print Planes.realizes
#print Planes.serves
#print Planes.exactConstruction
#print Digits.window
#print Digits.sumAt
#print Digits.coversMod
#print Digits.coversInt
#print Digits.Family52
#print Digits.eventually52
#print Digits.Kind
#print Digits.bit
#print Digits.works
#print Digits.Family53

#check PhaseLaw.split_hit
#check PhaseLaw.density_hit
#check Edge.swap_realizes
#check price_iff_square
#check Blocks.no_shared_slot
#check Planes.kills_iff
#check Planes.extend
#check Planes.pick_kills
#check Planes.exact_serves
#check Planes.usable
#check exact_to_42
#check to_filled
#check Matchings.singles_filled
#check Matchings.singles_valid
#check filled_to_41
#check Digits.mem_window
#check Digits.works_swap
#check Digits.zero_bad
#check construction_to_52
#check construction_to_53

#print axioms Theorem31
#print axioms Theorem41
#print axioms Lemma42
#print axioms Lemma52
#print axioms Lemma53
#print axioms PhaseOne
#print axioms Lemma42Exact
#print axioms Lemma42Filled
#print axioms Lemma52Construction
#print axioms Lemma53Construction
#print axioms PhaseLaw.split_hit
#print axioms PhaseLaw.density_hit
#print axioms Edge.swap_realizes
#print axioms price_iff_square
#print axioms Blocks.no_shared_slot
#print axioms Planes.kills_iff
#print axioms Planes.extend
#print axioms Planes.pick_kills
#print axioms Planes.exact_serves
#print axioms Planes.usable
#print axioms exact_to_42
#print axioms to_filled
#print axioms Matchings.singles_filled
#print axioms Matchings.singles_valid
#print axioms filled_to_41
#print axioms Digits.mem_window
#print axioms Digits.works_swap
#print axioms Digits.zero_bad
#print axioms construction_to_52
#print axioms construction_to_53
