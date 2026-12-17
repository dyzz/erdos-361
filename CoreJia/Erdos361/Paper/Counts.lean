module
public import Erdos361.Paper.UpperShort
public import Erdos361.Paper.UpperLarge
public import Erdos361.Paper.LowBasic
public import Erdos361.Paper.LargeLongDense
public import Erdos361.Paper.LargeLongSparse
public import Erdos361.Paper.LargeMidDense
public import Erdos361.Paper.LargeMidSparse
public import Erdos361.Paper.SmallPrimeDense
public import Erdos361.Paper.SmallPrimeSparse

@[expose] public section


/-!
# The numerical counts of §§7–12, assembled

`upperCount : UpperCount` (§§7–8), `lowCount_five_seven` (§12), `lowCount_large` (§11).
-/

set_option autoImplicit false
noncomputable section
namespace Erdos361.Paper

private theorem five_or_seven {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h : p < 11) : p = 5 ∨ p = 7 := by
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)

theorem upperCount : UpperCount := by
  intro p r W A l v β h
  rcases le_or_gt (l 0) (1 / 2) with h0 | h0
  · exact upperCount_sparse p r W A l v β h h0
  by_cases hc : 11 ≤ p ∨ ¬ A
  · exact upperCount_dense_large p r W A l v β h h0 hc
  push Not at hc
  exact upperCount_dense_small p r W A l v β h h0 (five_or_seven h.prime h.five_le hc.1) hc.2

theorem lowCount_five_seven : LowCount (fun p => p = 5 ∨ p = 7) := by
  intro p r W A l v β hp h
  rcases (h.l_nonneg 1).eq_or_lt with h1 | h1
  · exact lowCount_bottom h (by omega) h1.symm
  rcases le_or_gt (l 0) (1 / 2) with h0 | h0
  · exact lowCount_five_seven_sparse p r W A l v β h hp h0 h1
  · exact lowCount_five_seven_dense p r W A l v β h hp h0 h1

theorem lowCount_large : LowCount (11 ≤ ·) := by
  intro p r W A l v β hp h
  have hp' : 11 ≤ p := hp
  rcases (h.l_nonneg 1).eq_or_lt with h1 | h1
  · exact lowCount_bottom h (by omega) h1.symm
  rcases le_or_gt (l 0) (1 / 2) with h0 | h0
  · rcases le_total 7 r with hr | hr
    · exact lowCount_long_sparse p r W A l v β h hp' hr h0 h1
    · exact lowCount_mid_sparse p r W A l v β h hp' hr h0
  · rcases le_total 6 r with hr | hr
    · exact lowCount_long_dense p r W A l v β h hp' hr h0 h1
    · exact lowCount_mid_dense p r W A l v β h hp' hr h0

end Erdos361.Paper
end
