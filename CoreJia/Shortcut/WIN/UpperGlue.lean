module
public import Shortcut.WIN.IndexAux
public import Shortcut.W8UP.Top
public import Shortcut.W8UP.Inputs

@[expose] public section


/-! # P1: the ordinary upper window `Upper` from W8UP's Theorem 8.221 (`upper_window`)

Budget `B = cyclicCandidate q ν.val d` (`candidate_budget`).  The index hypothesis: a subgroup
`J ≤ ZMod q` avoiding `ν` has `J.index ∣ q` and `¬ J.index ∣ ν.val`; the prime hypothesis:
`¬ InMul p ν → ¬ p ∣ ν.val`.  The two inputs `UpperStab`, `ScalarRelM1S` come from
`Shortcut.W8UP.Inputs` (OPEN DEPENDENCY: its closure contains `Leanify.CoreJiaLiveBase_Mg4`,
on W8RED's removal list; shared with the W8 assembly). -/

set_option autoImplicit false
noncomputable section
open Erdos361.W0Contract
open CoreJiaR7 (InMul)
namespace Shortcut.WIN.Summit
open Erdos361.Final

theorem inMul_of_dvd_val' {q p : ℕ} [NeZero q] (η : ZMod q) (h : p ∣ η.val) : InMul p η := by
  obtain ⟨k, hk⟩ := h
  exact ⟨(k : ZMod q), by rw [nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]⟩

/-- `Upper` from the two named inputs of Theorem 8.221. -/
theorem upper_of_inputs (hU : Shortcut.W8UP.UpperStab) (hS : Shortcut.W8UP.ScalarRelM1S) :
    Upper := by
  intro q _ ν A hA d hd hh
  have hb := candidate_budget q ν.val d
  refine Shortcut.W8UP.upper_window hU hS hA hd.le hh hb.env ?_ ?_
  · intro J hJ
    obtain ⟨h0, hq, hn⟩ := index_not_dvd J hJ
    exact hb.div _ h0 hq hn
  · intro p hp hpq hpν
    rw [ZMod.card] at hpq
    exact hb.prime p hp hpq (fun h => hpν (inMul_of_dvd_val' ν h))

/-- `Upper`, unconditionally (inputs from `Shortcut.W8UP.Inputs`). -/
theorem upper : Upper := upper_of_inputs Shortcut.W8UP.Inputs.upperStab Shortcut.W8UP.Inputs.scalarRelM1S

end Shortcut.WIN.Summit
end

#print axioms Shortcut.WIN.Summit.upper_of_inputs
#print axioms Shortcut.WIN.Summit.upper
