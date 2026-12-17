module
public import BearingGap.Transfer
public import W0Lean.CertifiedCorners.C19

@[expose] public section


/-! Actual-model FAR reduction. Two geometric bridges are explicit hypotheses:
bearing-root profile realization and the local three-template payment theorem.
All truncation, early-zero accounting and group-order arithmetic are proved. -/
noncomputable section
open Set
namespace Erdos361.BearingGap
open Erdos361.ZeroFibre Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}

theorem zero_time_multiple (hΩ : TargetAdmissible Ω nu) {g : Q} (hg : (0:ℝ)∈Ω g) (n : ℕ) :
    (0:ℝ)∈Ω (n • g) := by
  induction n with
  | zero => simpa using hΩ.origin
  | succ n ih => simpa [succ_nsmul,add_comm] using hΩ.additive g (n • g) 0 0 hg ih

def zeroTimes (hΩ : TargetAdmissible Ω nu) : AddSubgroup Q where
  carrier := {g | (0:ℝ)∈Ω g}
  zero_mem' := hΩ.origin
  add_mem' := by intro g h hg hh; simpa using hΩ.additive g h 0 0 hg hh
  neg_mem' := by
    intro g hg
    have hm := zero_time_multiple hΩ hg (Fintype.card Q-1)
    have he : (Fintype.card Q-1) • g = -g := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← succ_nsmul,Nat.sub_one_add_one_eq_of_pos Fintype.card_pos]
      exact card_nsmul_eq_zero
    simpa [he] using hm



end Erdos361.BearingGap
