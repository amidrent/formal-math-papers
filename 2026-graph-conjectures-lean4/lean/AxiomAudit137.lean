import Statement137
import Lean.Util.CollectAxioms

#print axioms Statements137.wowiiConjecture137

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let roots := [`Statement137, `WOWII137]
  let mut count := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (·.isPrefixOf name) then
      for decl in data.constNames do
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{decl} depends on forbidden axiom {ax}"
        count := count + 1
  if count == 0 then throwError "No declarations audited"
  IO.println s!"Axiom audit passed for {count} local declarations (WOWII 137)"
