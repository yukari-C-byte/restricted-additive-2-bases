import Lean
import ROCore.FinalTheorems

open Lean Elab Command

/- Print project constants reachable from the two endpoints, and every immediate
    constant reference including the external library boundary. The traversal uses
    Lean's ConstantInfo dependency API and also inspects recursor rule bodies. -/
run_cmd do
  let env ← getEnv
  let moduleOf := fun (n : Name) => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let localModule := fun (m : Name) =>
    m == `Model || m == `Layers || m == `Heights || (`ROCore).isPrefixOf m
  let mut pending := [`ROCore.m16_08, `ROCore.m16_09]
  let mut visited : NameSet := {}
  let mut lines : Array String := #[]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | throwError "missing constant {n}"
    let some owner := moduleOf n | throwError "missing module for {n}"
    let mut refs := ci.getUsedConstantsAsSet
    if let .recInfo r := ci then
      for rule in r.rules do
        refs := refs ++ rule.rhs.getUsedConstantsAsSet
    for d in refs do
      let some m := moduleOf d | throwError "missing module for {d} in {n}"
      let kind := if localModule m then "project" else "library"
      lines := lines.push s!"{owner}\t{n}\t{kind}\t{m}\t{d}"
      if localModule m && !visited.contains d then
        pending := d :: pending
  liftIO <| IO.println ("\n".intercalate lines.toList)

