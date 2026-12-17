module
public import Mathlib.Tactic
-- W8EX port: verbatim copy of `CoreJia.DenseSmallComplete` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.DenseConductorReduction
public import Shortcut.W8EX.Port.DenseInitialPayment
public import Shortcut.W8EX.Port.DenseWindowPayment
public import Shortcut.W8EX.Port.DenseFixedKernels

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! P07, complete on all original parameters and the closed d≤1/3 window.
The half-density zero-clock boundary is discharged by the actual conductor
reduction, including its flat subgroup branch. No conductor, price, rank,
birth, or ordinary-bound hypothesis remains in the public paper root. -/
noncomputable section
namespace Shortcut.W8EX.CoreJia.DenseSmallComplete
open _root_.CoreJia
open Model Erdos361.Final
open DenseConductorReduction DenseInitialPayment DenseWindowPayment

private theorem prime_cases {ℓ : ℕ} (hp : ℓ.Prime) (hl : 7 ≤ ℓ) :
    ℓ=7 ∨ ℓ=11 ∨ ℓ=13 ∨ ℓ=17 ∨ 19≤ℓ := by
  by_cases hh : 19≤ℓ
  · exact Or.inr (Or.inr (Or.inr (Or.inr hh)))
  have hu : ℓ≤18 := by omega
  interval_cases ℓ <;> (try norm_num at hp) <;> norm_num

/-- All actual-conductor models are paid, with no restriction on the
original label modulus, target, or prime layer count. -/
theorem conductor_payment : ConductorPayment := by
  intro q ℓ inst X hwindow hdense hconductor
  by_cases hfifth : X.d≤1/5
  · exact paid_initial X hfifth hdense hconductor
  have hlower : 1/5≤X.d := (lt_of_not_ge hfifth).le
  rcases prime_cases X.prime X.large with h7 | h11 | h13 | h17 | hlarge
  · subst ℓ
    exact paid_of_stair_dominates X
      (DenseFixedLow.stair_seven X hwindow hdense hconductor)
  · subst ℓ
    exact paid_of_stair_dominates X
      (DenseFixedKernels.stair_eleven X hwindow hdense hconductor)
  · subst ℓ
    exact paid_of_stair_dominates X
      (DenseFixedKernels.stair_thirteen X hwindow hdense hconductor)
  · subst ℓ
    by_cases hquarter : X.d≤1/4
    · exact paid_of_stair_dominates X
        (DenseFixedKernels.stair_seventeen_quarter X hquarter hdense hconductor)
    · exact paid_third X (by omega) (lt_of_not_ge hquarter).le hwindow hdense hconductor
  · by_cases hquarter : X.d≤1/4
    · exact paid_quarter X hlarge hlower hquarter hdense hconductor
    · exact paid_third X (by omega) (lt_of_not_ge hquarter).le hwindow hdense hconductor

/-- Exact original P07 interface. -/
theorem denseSmall : CoreJia.DenseSmall :=
  denseSmall_of_conductor_payment conductor_payment

end Shortcut.W8EX.CoreJia.DenseSmallComplete

