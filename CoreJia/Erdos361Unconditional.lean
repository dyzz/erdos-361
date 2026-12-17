module
public import Erdos361.Main
public import Erdos361.Paper.Product

@[expose] public section

/-!
The asymptotic theorem is provided by Erdos361.Main. The product theorem
recovers the independent layered statement with its original interface.
-/

run_cmd Erdos361.Final.requireStandardAxioms ``Shortcut.W8ASM.original
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.ordinarySup_prod
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.layered_minFac
#print axioms Shortcut.W8ASM.original
#print axioms Erdos361.Final.erdos361_unconditional
