module
public import Shortcut.W8LOW.Low.ThirdBudget
public import Shortcut.W8LOW.Low.Norm

@[expose] public section


/-!
# Lower bounds for `S(d)` on `[1/4, 1/3]` (pieces `U_3, U_4, U_7, U_10` of Table `tab:w0-pieces`)

* `env_ge_U10`: `3/11 ≤ d ⇒ min(d,3/10) - 27/110 ≤ S(d)`;
* `env_third`: `12d/67 ≤ S(d)` on `[2/7,1/3]` (`lem:cj-d23-thirdbudget`);
* `env_small3`: `14d ≤ 79 S(d)`, `28d - 1 ≤ 138 S(d)` on `[1/4,1/3]` (rows of `prop:cj-smallidx`, `m = 3`).
-/

set_option autoImplicit false

noncomputable section

open Set

namespace Shortcut.W8T.Model
open CoreJia Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low

theorem env_ge_U10 {d : ℝ} (h1 : 3 / 11 ≤ d) : min d (3 / 10) - 27 / 110 ≤ envelope d := by
  have hm1 : (3 / 11 : ℝ) ≤ min d (3 / 10) := le_min h1 (by norm_num)
  have hm2 : min d (3 / 10) ≤ 3 / 10 := min_le_right _ _
  have hm3 : min d (3 / 10) ≤ d := min_le_left _ _
  have := Erdos361.W0EnvelopeLower.intervals_le_envelope (n := 3) 9 (d := d) (by linarith)
    ![1 / 11, 2 / 11, 3 / 11] ![1 / 10, 2 / 10, min d (3 / 10)]
    (by intro i; fin_cases i <;> simp <;> norm_num)
    (by
      intro i; fin_cases i
      · norm_num
      · norm_num
      · exact hm1)
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by
      intro i t ht
      fin_cases i
      · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
        simp at ht ⊢; norm_num; constructor <;> linarith [ht.1, ht.2]
      · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
        simp at ht ⊢; norm_num; constructor <;> linarith [ht.1, ht.2]
      · refine Set.mem_iUnion.mpr ⟨2, ?_⟩
        have ht1 : (3 / 11 : ℝ) < t := ht.1
        have ht2 : t < min d (3 / 10) := ht.2
        norm_num; constructor <;> linarith)
    (by
      have key : ∀ i j : Fin 3, i < j → Disjoint (Ioo ((![1 / 11, 2 / 11, 3 / 11] : Fin 3 → ℝ) i)
          ((![1 / 10, 2 / 10, min d (3 / 10)] : Fin 3 → ℝ) i)) (Ioo ((![1 / 11, 2 / 11, 3 / 11] : Fin 3 → ℝ) j)
          ((![1 / 10, 2 / 10, min d (3 / 10)] : Fin 3 → ℝ) j)) := by
        intro i j hij
        refine Set.disjoint_left.mpr fun t h1 h2 => ?_
        have h3 := h1.2
        have h4 := h2.1
        fin_cases i <;> fin_cases j <;> simp at hij h3 h4 <;> linarith
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact key i j h
      · exact (key j i h).symm)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at this
  linarith

theorem env_gap3 {d : ℝ} (h1 : 1 / 4 ≤ d) (h2 : d ≤ 1 / 3) : d - 1 / 4 ≤ envelope d := by
  have := env_ge_gap (N := 3) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at this; linarith

theorem env_third {d : ℝ} (h1 : 2 / 7 ≤ d) (h2 : d ≤ 1 / 3) : 12 / 67 * d ≤ envelope d := by
  refine (thirdbudget (envelope d) d h1 h2 ?_ ?_ ?_ (env_gap3 (by linarith) h2)).1
  · have := env_ge_U7 (d := d) (by linarith)
    rw [min_eq_right h1] at this; linarith
  · intro h3 h4
    have := env_ge_U10 h3
    rw [min_eq_left h4] at this; linarith
  · intro h4
    have := env_ge_U10 (d := d) (by linarith)
    rw [min_eq_right h4] at this; linarith

theorem env_small3 {d : ℝ} (h1 : 1 / 4 ≤ d) (h2 : d ≤ 1 / 3) :
    14 * d ≤ 79 * envelope d ∧ 28 * d - 1 ≤ 138 * envelope d := by
  have a1 := env_gap3 h1 h2
  have a2 := env_ge_band 3 (d := d) (by norm_num; linarith)
  norm_num at a2
  have a3 := env_ge_U7 h1
  rcases le_total d (79 / 280) with c1 | c1
  · constructor <;> linarith
  rcases le_total d (2 / 7) with c2 | c2
  · rw [min_eq_left c2] at a3; constructor <;> linarith
  rw [min_eq_right c2] at a3
  rcases le_total d (921 / 3080) with c3 | c3
  · constructor <;> linarith
  have a4 := env_ge_U10 (d := d) (by linarith)
  rcases le_total d (3 / 10) with c4 | c4
  · rw [min_eq_left c4] at a4; constructor <;> linarith
  rw [min_eq_right c4] at a4
  constructor <;> rcases le_total d (67 / 220) with c5 | c5 <;> linarith

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.env_third
#print axioms Shortcut.W8T.Model.env_small3
