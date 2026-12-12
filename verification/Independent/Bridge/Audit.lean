import Bridge.Results
import Bridge.PhaseConverse

/-! Project-boundary reachability checks adapted from verification/TraceDependencies.lean
(Discovery Lab, RO-0001 v1.1.0, Apache-2.0). Includes the frozen and bridge modules. -/
open Lean Elab Command
set_option autoImplicit false
#check ROCore.PhaseTable.universal_phase
#check ROCore.PhaseTable.CyclicLaw.ordered_eq_twice
#check RO0001.Matching.mc16_5
#check RO0001.Matching.private_slots
#check ROCore.Cyclic.long_card_le
#check ROCore.Cyclic.factorial_pair
#check ROCore.Cyclic.factorial_short
#check ROCore.Buffers.exists_buffers
#check ROCore.BufferResponse.bad_size
#check ROCore.BufferResponse.response
#print RO0001.PhaseOne
#print RO0001.Theorem31
#print RO0001.Theorem41
#print RO0001.Lemma42
#print RO0001.Lemma52
#print RO0001.Lemma53
#print Comparison.Historical31
#print Comparison.Historical41
#check (Comparison.allFive : RO0001.PhaseOne)
#check Comparison.extraTargets
#check Comparison.iff31
#check Comparison.matching_equiv
#check Comparison.registration_exact
#check Comparison.exact_iff_42
#check Comparison.long_exact
#check Comparison.Carry.common_output
#print axioms Comparison.iff31
#print axioms Comparison.matching_equiv
#print axioms Comparison.registration_exact
#print axioms Comparison.exact_iff_42
#print axioms Comparison.long_exact
#print axioms Comparison.phase31
#print axioms Comparison.matching41
#print axioms Comparison.planes42
#print axioms Comparison.matching41ViaPlanes
#print axioms Comparison.digits52
#print axioms Comparison.carry53
#print axioms Comparison.allFive
#print axioms Comparison.extraTargets
#print axioms Comparison.historical31
#print axioms Comparison.historical41

run_cmd do
  let env ← getEnv
  let moduleOf := fun (n : Name) => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let localModule := fun (m : Name) =>
    m == `Model || m == `Layers || m == `Heights || m == `SPEC ||
      (`ROCore).isPrefixOf m || (`RO0001).isPrefixOf m || (`Bridge).isPrefixOf m
  let phase := [`ROCore.PhaseTable.universal_phase, `ROCore.PhaseTable.CyclicLaw.ordered_eq_twice]
  let matching := [`RO0001.Matching.mc16_5]
  let planes := [`RO0001.Matching.private_slots]
  let digits := [`ROCore.Cyclic.factorial_pair, `ROCore.Cyclic.factorial_short,
    `ROCore.Cyclic.long_in_aperture, `Comparison.long_exact]
  let carry := [`ROCore.Buffers.exists_buffers, `ROCore.BufferResponse.bad_size, `ROCore.BufferResponse.response]
  let tests : List (Name × List Name × List Name) := [
    (`Comparison.phase31, phase, []),
    (`Comparison.matching41, matching, []),
    (`Comparison.planes42, planes, []),
    (`Comparison.digits52, digits, [`ROCore.Cyclic.long_card_le]),
    (`Comparison.carry53, carry, []),
    (`Comparison.allFive, phase ++ matching ++ planes ++ digits ++ carry, []),
    (`Comparison.reverse31, [`Comparison.rationalApprox], [`ROCore.PhaseTable.universal_phase, `Comparison.phase31]),
    (`Comparison.reverse41, [], matching ++ [`Comparison.matching41]),
    (`Comparison.to_exact42, [`Comparison.exactEdge], planes ++ [`Comparison.planes42]),
    (`Comparison.carryShape53, [`ROCore.Buffers.scheduled], [`ROCore.Buffers.exists_buffers])]
  for (root,required,excluded) in tests do
    let mut pending := [root]
    let mut visited : NameSet := {}
    while !pending.isEmpty do
      let n := pending.head!
      pending := pending.tail!
      if visited.contains n then continue
      visited := visited.insert n
      let some ci := env.find? n | throwError "missing constant {n}"
      let mut refs := ci.getUsedConstantsAsSet
      if let .recInfo r := ci then
        for rule in r.rules do
          refs := refs ++ rule.rhs.getUsedConstantsAsSet
      for d in refs do
        let some m := moduleOf d | throwError "missing module for {d} in {n}"
        if localModule m && !visited.contains d then pending := d :: pending
    for d in required do
      unless visited.contains d do throwError "missing dependency {root} -> {d}"
      liftIO <| IO.println s!"reach {root} -> {d} PASS"
    for d in excluded do
      if visited.contains d then throwError "unexpected dependency {root} -> {d}"
      liftIO <| IO.println s!"exclude {root} -> {d} PASS"
