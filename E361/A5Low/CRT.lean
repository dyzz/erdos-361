module
public import A5H.Diagonal

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace Erdos361.A5Low
open Filter

/-- Arbitrarily large compatible multiples, preserving the ORIGINAL label;
neither coprimality nor odd modulus is required. -/
theorem multiple_diagonal_exists {q M : ℕ} [NeZero q] (hM : 0<M)
    (ρ : ZMod q) (hc : Nat.gcd q M∣ρ.val) (B : ℕ) :
    ∃ N : ℕ,B<N ∧ M∣N ∧ (N : ZMod q)=ρ := by
  have hcon : ρ.val≡0 [MOD Nat.gcd q M] := by
    change ρ.val%Nat.gcd q M=0%Nat.gcd q M
    rw [Nat.mod_eq_zero_of_dvd hc,Nat.zero_mod]
  let c := Nat.chineseRemainder' hcon
  let N := c.val+(M*q)*(B+1)
  have hNq : N ≡ρ.val [MOD q] := by
    have hh : c.val%q=ρ.val%q := c.property.1
    change N%q=ρ.val%q
    simp [N,Nat.add_mod,Nat.mul_mod,hh]
  have hcM : c.val%M=0 := by
    have ht : c.val%M=0%M := c.property.2
    simpa using ht
  have hNM : M∣N := by
    apply Nat.dvd_of_mod_eq_zero
    simp [N,Nat.add_mod,Nat.mul_mod,hcM]
  have hq : 0<q := NeZero.pos q
  have hBN : B<N := by
    have hMQ : 1≤M*q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hM.ne' hq.ne')
    have hb := Nat.mul_le_mul_right (B+1) hMQ
    dsimp [N]
    nlinarith
  refine ⟨N,hBN,hNM,?_⟩
  calc
    (N : ZMod q)=(ρ.val : ZMod q) := (ZMod.natCast_eq_natCast_iff N ρ.val q).mpr hNq
    _ = ρ := ZMod.natCast_zmod_val ρ

def multipleSequence {q M : ℕ} [NeZero q] (hM : 0<M)
    (ρ : ZMod q) (hc : Nat.gcd q M∣ρ.val) (B : ℕ) : ℕ :=
  Classical.choose (multiple_diagonal_exists hM ρ hc B)

theorem multipleSequence_spec {q M : ℕ} [NeZero q] (hM : 0<M)
    (ρ : ZMod q) (hc : Nat.gcd q M∣ρ.val) (B : ℕ) :
    B<multipleSequence hM ρ hc B ∧ M∣multipleSequence hM ρ hc B ∧
      (multipleSequence hM ρ hc B : ZMod q)=ρ :=
  Classical.choose_spec (multiple_diagonal_exists hM ρ hc B)

theorem multipleSequence_unbounded {q M : ℕ} [NeZero q] (hM : 0<M)
    (ρ : ZMod q) (hc : Nat.gcd q M∣ρ.val) :
    Tendsto (multipleSequence hM ρ hc) atTop atTop := by
  apply Filter.tendsto_atTop_mono (fun B => (multipleSequence_spec hM ρ hc B).1.le)
  exact Filter.tendsto_id

#print axioms multiple_diagonal_exists
end Erdos361.A5Low
