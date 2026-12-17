module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

@[expose] public section


/-! Axiom gate used by ``run_cmd Erdos361.Final.requireStandardAxioms ``decl``.
Allowed: `propext`, `Classical.choice`, `Quot.sound`, and nothing else. -/

namespace Erdos361.Final

meta def requireStandardAxioms (declaration : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for axiomName in (← Lean.collectAxioms declaration) do
    unless allowed.contains axiomName do
      throwError "{declaration} depends on the extra axiom {axiomName}"

end Erdos361.Final
