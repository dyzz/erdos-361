module
public import Erdos361.Paper.Main
public import Erdos361.Axioms.Check

@[expose] public section


/-! The unconditional Erdős #361 theorem, proved along the paper `E361_Unified`
(`Erdos361/Paper/`; the map from the paper to Lean is in `PAPER_PROGRESS.md`).

`Erdos361.Paper.erdos361_paper` is `erdos361_of_paper` with every input supplied.  The proof uses
no `native_decide`. -/

theorem Erdos361.Final.erdos361_unconditional : Erdos361.Final.Erdos361Asymptotic :=
  Erdos361.Paper.erdos361_paper

run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.erdos361_unconditional
#print axioms Erdos361.Final.erdos361_unconditional
