module
public import UnitPrimeAssembly

@[expose] public section


/-! Alternative induction, conditional only on the layered estimate and the
two ordinary estimates. The unit branch receives the full smaller-modulus
hypothesis. No prime-power theorem or critical-quotient reduction is used
by this induction. -/

set_option autoImplicit false
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.A5Payment
namespace Shortcut.WIN.Summit
open Erdos361.Final

/-- Only the open-left part of the ordinary upper window is used. -/
def Upper : Prop :=
  ∀ (q : ℕ) [NeZero q] (ν : ZMod q) (A : ZMod q → Set ℝ), TargetAdmissible A ν →
    ∀ d : ℝ, 1/3 < d → d ≤ 1/2 → prefixMass A d ≤ cyclicCandidate q ν.val d

/-- Section 8, ordinary input. No IH or restriction on the modulus. -/
def Radical : Prop :=
  ∀ (q : ℕ) [NeZero q] (ν : ZMod q) (A : ZMod q → Set ℝ), TargetAdmissible A ν → ν ≠ 0 →
    (∀ p : ℕ, p.Prime → p ∣ q → p ∣ ν.val) →
    ∀ d : ℝ, 0 < d → d ≤ 1/3 → prefixMass A d ≤ cyclicCandidate q ν.val d

theorem five_of_upper (hu : Upper) : UnitPrimeRemainder := by
  intro n _ _ hcop ih ν Ω hΩ h5 honly d hd hhalf
  intros
  exact hu (n * 5) ν (generatedPrefix Ω d)
    (generatedPrefix_admissible hΩ (by linarith : 0 < d)) d hd hhalf

theorem cyclic (hc : CoreJia) (hu : Upper) (hr : Radical) : CyclicUpper := by
  have unit := unitPrimeStep_of_remainder hc (five_of_upper hu)
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro _ ν Ω hΩ d hd hhalf
    by_cases hν : ν = 0
    · subst ν
      exact prefixMass_le_candidate_zero_target hΩ hd hhalf
    by_cases high : 1/3 < d
    · exact hu q ν Ω hΩ d high hhalf
    by_cases active : ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ ¬p ∣ ν.val
    · have small : SmallerUpper q := by
        intro m _ hm ζ A hA x hx hhalf'
        exact ih m hm ζ A hA x hx hhalf'
      exact unit q small ν Ω hΩ active d hd hhalf
    refine hr q ν Ω hΩ hν ?_ d hd (le_of_not_gt high)
    intro p hprime hdvd
    by_contra hmiss
    exact active ⟨p, hprime, hdvd, hmiss⟩

end Shortcut.WIN.Summit
