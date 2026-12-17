module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

@[expose] public section


namespace Erdos361.Final
meta def requireStandardAxioms (declaration : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for a in (← Lean.collectAxioms declaration) do
    unless allowed.contains a do throwError "{declaration} depends on {a}"
end Erdos361.Final
