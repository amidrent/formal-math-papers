import Statement
import Lean.Util.CollectAxioms

#print axioms Statements.hierarchy
#print axioms Statements.inventory
#print axioms Statements.gluing
#print axioms Statements.lifting
#print axioms Statements.regret

-- Fail in Lean itself, including on an axiom hidden behind an auxiliary lemma.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let roots := [`Statement, `Pep, `Robust, `BridgeFormalV2, `BridgeFormalV3, `AroProofs]
  let mut count := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (·.isPrefixOf name) then
      for decl in data.constNames do
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{decl} depends on forbidden axiom {ax}"
        count := count + 1
  if count == 0 then throwError "No declarations audited"
  IO.println s!"Axiom audit passed for {count} local declarations"
