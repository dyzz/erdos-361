module
public import Mathlib.Tactic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Data.Nat.Factorization.Basic
public import A5Payment.Physical
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace Erdos361.A5H
open Erdos361.Final




/-- For odd q, an arbitrarily large even diagonal has the original target label.
This is precisely the h=2 CRT needed by the active-3 H outlet. -/
theorem even_diagonal_exists {q : ℕ} [NeZero q] (hodd : ¬2∣q)
    (ρ : ZMod q) (B : ℕ) :
    ∃ N : ℕ, B<N ∧ 2∣N ∧ (N : ZMod q)=ρ := by
  have hc : Nat.Coprime q 2 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 2)).mpr hodd).symm
  let c := Nat.chineseRemainder hc ρ.val 0
  let N := c.val+(2*q)*(B+1)
  have hNq : N ≡ ρ.val [MOD q] := by
    have hh : c.val%q=ρ.val%q := c.property.1
    change N%q=ρ.val%q
    simp [N,Nat.add_mod,Nat.mul_mod,hh]
  have hc2 : c.val%2=0 := c.property.2
  have hN2 : 2∣N := by
    apply Nat.dvd_of_mod_eq_zero
    simp [N,Nat.add_mod,Nat.mul_mod,hc2]
  have hq : 0<q := NeZero.pos q
  have hBN : B<N := by dsimp [N]; nlinarith
  refine ⟨N,hBN,hN2,?_⟩
  calc
    (N : ZMod q) = (ρ.val : ZMod q) := by
      exact (ZMod.natCast_eq_natCast_iff N ρ.val q).mpr hNq
    _ = ρ := ZMod.natCast_zmod_val ρ

#print axioms even_diagonal_exists

def evenDiagonalSequence {q : ℕ} [NeZero q] (hodd : ¬2∣q)
    (ρ : ZMod q) (B : ℕ) : ℕ :=
  Classical.choose (even_diagonal_exists hodd ρ B)

theorem evenDiagonalSequence_spec {q : ℕ} [NeZero q] (hodd : ¬2∣q)
    (ρ : ZMod q) (B : ℕ) :
    B<evenDiagonalSequence hodd ρ B ∧
      2∣evenDiagonalSequence hodd ρ B ∧
      (evenDiagonalSequence hodd ρ B : ZMod q)=ρ :=
  Classical.choose_spec (even_diagonal_exists hodd ρ B)

theorem evenDiagonalSequence_unbounded {q : ℕ} [NeZero q] (hodd : ¬2∣q)
    (ρ : ZMod q) : Filter.Tendsto (evenDiagonalSequence hodd ρ)
      Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_mono (fun B => (evenDiagonalSequence_spec hodd ρ B).1.le)
  exact Filter.tendsto_id

#print axioms evenDiagonalSequence_unbounded

end Erdos361.A5H
