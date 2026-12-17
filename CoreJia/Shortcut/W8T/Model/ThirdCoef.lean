module
public import Shortcut.W8LOW.P8.CoefSound
public import Shortcut.W8T.R8All.Pure

@[expose] public section


/-! # W8LOW's coefficient table `mkCoef 23 11 3` is dominated by the table `pureTab` of r8checkall

`M = 23` instead of `24` switches off the exceptional rule of `P8` (at most two half-full classes at `24, 25, 27`),
which r8checkall does not use; the index `23` is prime, so no half-full index is added. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Shortcut.W8T.Model
open Shortcut.W8T.R8All Shortcut.W8LOW.P8

/-- the check -/
def coefLe : Bool :=
  match mkCoef 23 11 3 with
  | none => false
  | some C => pureTab.all fun e => decide (C.p e.1 ≤ e.2.1) && decide (C.d e.1 ≤ e.2.2)

theorem coefLe_ok : coefLe = true := by decide +kernel

theorem coef_dom : ∃ C, mkCoef 23 11 3 = some C ∧ ∀ k PD, pureT k = some PD → C.p k ≤ PD.1 ∧ C.d k ≤ PD.2 := by
  have h := coefLe_ok
  unfold coefLe at h
  revert h
  cases mkCoef 23 11 3 with
  | none => simp
  | some C =>
    intro h
    refine ⟨C, rfl, fun k PD hk => ?_⟩
    unfold pureT at hk
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hk
    have h1 := List.all_eq_true.1 h e (List.mem_of_find?_eq_some he)
    have h2 := List.find?_some he
    simp only [beq_iff_eq] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [← h2]; exact h1

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.coef_dom
