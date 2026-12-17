module
public import Erdos361.Paper.RowsLow
public import Erdos361.Paper.NumBasic
public import Erdos361.Paper.Phase

@[expose] public section


/-!
# The extra rows of the upper window (§§7–8)

`upperRowsOfFailure : UpperRowsOfFailure`.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (InMul relSup RelSource safe)
open CoreJiaR7Counted

namespace Erdos361.Paper

theorem upperRowsOfFailure : UpperRowsOfFailure := by
  intro G H _ _ _ _ π hπ hp hcop ν d B h1 h2 henv hst hq M hM hJ hfail
  have hd : 0 < d := by linarith
  have hcard := card_eq_ker_mul π hπ
  -- the bottom layer is dense enough for its labels to generate
  have hcopH : Nat.Coprime (Fintype.card H) 6 :=
    Nat.Coprime.coprime_dvd_left (by rw [hcard]; exact dvd_mul_left _ _) hcop
  have hl0 := row_l0 hπ hM hd h2 hq hfail
  rw [div_lt_div_iff_of_pos_right hd] at hl0
  have hS : (1 : ℝ) / 12 ≤ envelope d := Num.S_one_three.trans
    (Erdos361.W0Foundations.envelope_mono h1)
  have hgen : Shortcut.W8UP.labels (layer π M 0) d = ⊤ := by
    set K := Shortcut.W8UP.labels (layer π M 0) d with hK
    have hcap := CoreJiaOrdinaryThird.support_capacity (Ω := layer π M 0) K hd.le
      (fun g hg => AddSubgroup.subset_closure hg)
    have hpos : 0 < K.index := Nat.pos_of_ne_zero K.index_ne_zero_of_finite
    rw [← AddSubgroup.index_eq_one]
    by_contra hne
    have hdvd : K.index ∣ Fintype.card G := by
      rw [hcard]
      exact (by simpa [Nat.card_eq_fintype_card] using K.index_dvd_card :
        K.index ∣ Fintype.card H).mul_left _
    have hc6 : Nat.Coprime K.index 6 := Nat.Coprime.coprime_dvd_left hdvd hcop
    have h5 : 4 ≤ K.index := by
      by_contra hlt
      have : K.index = 2 ∨ K.index = 3 := by omega
      rcases this with h | h <;> rw [h] at hc6 <;> norm_num at hc6
    have h5' : (4 : ℝ) ≤ K.index := by exact_mod_cast h5
    have : d / K.index ≤ d / 4 := div_le_div_of_nonneg_left hd.le (by norm_num) h5'
    unfold L at hl0
    linarith
  have hR := rows_of_failure hπ hp hd h2 henv hst hq hM hJ hfail hgen
  have h5 : 5 ≤ Nat.card π.ker := by
    have hc : Nat.Coprime (Nat.card π.ker) 6 :=
      Nat.Coprime.coprime_dvd_left (by rw [hcard]; exact dvd_mul_right _ _) hcop
    have h2' := hp.two_le
    by_contra hlt
    generalize Nat.card π.ker = p at *
    interval_cases p <;> revert hc hp <;> decide
  exact ⟨_, hR, by rw [div_le_iff₀ hd]; linarith, h5, row_pair hp hM hcopH h1 h2,
    row_phase hp hM hcopH h1 h2⟩

end Erdos361.Paper
end
