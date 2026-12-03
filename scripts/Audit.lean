import ReverseLittlewoodOfford
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut audited := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`ReverseLittlewoodOfford).isPrefixOf mod do continue
    -- Compiler IR (e.g. _cstage1) is not an authored mathematical declaration.
    -- collectAxioms still traverses all dependencies of every selected root.
    let userName := (privateToUserName? name).getD name
    if userName.isInternal then continue
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{name} in {mod} depends on unapproved axiom {ax}"
    audited := audited + 1
    if !name.isInternal && !isPrivateName name then
      logInfo m!"{name} | {axioms}"
  if audited = 0 then throwError "No project declarations found"
  logInfo m!"Audited {audited} mathematical roots with their transitive dependencies."
