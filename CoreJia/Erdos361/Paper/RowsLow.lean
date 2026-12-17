module
public import Erdos361.Paper.Statements
public import Erdos361.Paper.Vacancy
public import Erdos361.Paper.Word
public import Erdos361.Paper.Transfer
public import Erdos361.Paper.SafeDivisor
public import Erdos361.Paper.Center

@[expose] public section


/-!
# The rows of §§7–12 from a counterexample

`rowsOfFailure : RowsOfFailure` and `lowRowsOfFailure : LowRowsOfFailure`.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (InMul relSup RelSource safe)
open CoreJiaR7Counted (L V layer)

namespace Erdos361.Paper

/-- The rows, with the vacancies `β i = (1 - μ(X_i[1])) / d`. -/
theorem rows_of_failure {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    {π : G →+ H} (hπ : Function.Surjective π) (hp : (Nat.card π.ker).Prime) {ν : G} {d B : ℝ}
    (hd : 0 < d) (hd2 : d ≤ 1 / 2) (henv : envelope d ≤ B)
    (hst : ¬ InMul (Nat.card π.ker) ν → stair (Nat.card π.ker) d ≤ B) (hq : relSup (π ν) d ≤ B)
    {M : G → Set ℝ} (hM : RelSource M) (hJ : 0 < prefixMass (safe M ν) d)
    (hfail : 2 * B < prefixMass M d + prefixMass (safe M ν) d)
    (hgen : Shortcut.W8UP.labels (layer π M 0) d = ⊤) :
    Rows (Nat.card π.ker) (1 / d) (2 * B / d) (InMul (Nat.card π.ker) ν)
      (fun i => L π M d i / d) (fun i => V π M ν d i / d)
      (fun i => (1 - prefixMass (layer π M i) 1) / d) where
  prime := hp
  two_le_r := by rw [le_div_iff₀ hd]; linarith
  l_nonneg := row_l_nonneg hd
  v_nonneg := row_v_nonneg hd
  v_le_l := row_v_le_l hd
  l_anti := row_l_anti hd
  v_anti := row_v_anti hd
  l_le_one := row_l_le_one hd
  l_zero := row_l_zero
  v_top := row_v_top hπ hM hd hd2 hq hfail
  l0 := row_l0 hπ hM hd hd2 hq hfail
  v0 := row_v0 hπ hM hd hJ
  env := row_env hd henv
  active := fun h => row_active hd h (hst h)
  short := row_short hp hM hd hd2
  word := row_word hp hM hd hd2 (row_beta_le hp hM hd hgen 0
    (lt_of_lt_of_le (row_v0 hπ hM hd hJ) (row_v_le_l hd 0)))
  transfer := row_transfer hp hM hd hd2 hq
  beta_nonneg := row_beta_nonneg hd
  beta_mono := row_beta_mono hd
  beta_le := row_beta_le hp hM hd hgen
  beta_add := row_beta_add hp hM hd
  beta_reflect := row_beta_reflect hp hM hd hd2
  center := row_center hp hM hd
  center' := row_center' hp hM hd
  center_self := row_center_self hp hM hd

theorem rowsOfFailure : RowsOfFailure :=
  fun _ _ _ _ _ _ _ hπ hp _ _ _ hd hd2 henv hst hq _ hM hJ hfail hgen =>
    ⟨_, rows_of_failure hπ hp hd hd2 henv hst hq hM hJ hfail hgen⟩

theorem lowRowsOfFailure : LowRowsOfFailure := by
  intro G H _ _ _ _ π hπ hp ν d B hd hd3 hP hq M hM hJ hfail
  have hgen := labels_layer_top hπ (labels_top_of_failure hP hd hd3 hM hJ hfail)
  have hst : ¬ InMul (Nat.card π.ker) ν → stair (Nat.card π.ker) d ≤ B := fun h =>
    hP.prime _ hp (by rw [CoreJiaR7Counted.card_eq_ker_mul π hπ]; exact dvd_mul_right _ _) h
  have hR := rows_of_failure hπ hp hd (by linarith) hP.env hst hq hM hJ hfail hgen
  refine ⟨_, hR, by rw [lt_div_iff₀ hd]; linarith, fun hA _ _ _ => ?_⟩
  exact row_short_low hp hM hd hA hgen ((div_pos_iff_of_pos_right hd).mp hR.v0)

end Erdos361.Paper
end
