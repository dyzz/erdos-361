module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
public import CheckAxioms

@[expose] public section


/-! Strict axiom check for the two end statements of the kernel-only build. -/

namespace Erdos361.Final

meta def requireOnlyStandard (declaration : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for axiomName in (← Lean.collectAxioms declaration) do
    unless allowed.contains axiomName do
      throwError "{declaration} depends on the extra axiom {axiomName}"

end Erdos361.Final
