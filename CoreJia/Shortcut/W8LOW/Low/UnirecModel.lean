module
public import Shortcut.W8LOW.Low.Unirec
public import Shortcut.W8LOW.Low.NormRows
public import Shortcut.W8LOW.Low.Reflect

@[expose] public section


/-!
# `prop:cj-unirec` for a model, normalisation discharged

For a model `X` with first clock `(a, ρ)`, whose primes `p ∣ q` divide `η`, in the range of one of the 11 rows
(`rowsR`), the index hypotheses `IdxHyp` and the familyword avoidance `hfam` of the grade lift imply that `X` is
paid. The normalisation input of `Low.unirec_model` (choice of `U`, relaxed legality, unpaid mass) is proved here
(`Low.normalise`, `Low.row_norm`, `Low.row_floor`, `Low.sum_wq_eq`).
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace Shortcut.W8LOW.Low
open CoreJia Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.P8

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

theorem rows_coef {r : ℕ × ℚ × ℚ × ℕ} (hr : r ∈ rows) : ∃ C, mkCoef r.1 r.2.2.2 (floorN r.2.1) = some C := by
  have hall := allRowsOK_ok
  unfold allRowsOK at hall
  rw [List.all_eq_true] at hall
  have h := hall r hr
  unfold rowOK at h
  revert h
  cases mkCoef r.1 r.2.2.2 (floorN r.2.1) with
  | none => simp
  | some C => intro _; exact ⟨C, rfl⟩

/-- **prop:cj-unirec, model level** (normalisation discharged): conditional on `IdxHyp` and `hfam` -/
theorem unirec_paid (X : Model q ℓ) {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d)
    (hρ : a ∈ X.layers 0 ρ) (hleast : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t)
    (hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val)
    {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR)
    (hd1 : (x.2.1.1 : ℝ) ≤ X.d) (hd2 : X.d ≤ (x.2.1.2 : ℝ)) (hl1 : x.2.2.1 ≤ ℓ)
    (hl2 : x.2.2.2 = 0 ∨ ℓ ≤ x.2.2.2)
    (hX : IdxHyp (lift X) a X.d (ρ, 0) (X.eta, -1) x.1.1 x.1.2.2.2 (floorN x.1.2.1))
    (hfam : ∀ (j : ℕ) (t : ℝ), 0 ≤ t → (j + 2) * t ≤ 1 + a → FamAvoid (lift X) (ρ, 0) (X.eta, -1) j t) :
    X.Paid := by
  by_contra hu
  have hu' : X.bound < X.score X.d := lt_of_not_ge hu
  have hK := lift_clock X ha had hρ hleast
  have hd := X.positive
  have hr := rowsR_mem hx
  obtain ⟨C, hC⟩ := rows_coef hr
  obtain ⟨μ, hμ⟩ := model_target_even X hdiv
  have hd3 : 3 * X.d ≤ 1 + 2 * a := by
    have : X.d ≤ 73 / 252 := by
      refine hd2.trans ?_
      simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    linarith
  have hM : 1 ≤ x.1.1 := by
    simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hN := row_norm X hx hd1 hd2 hl1 hl2 hu'
  have hB : (0 : ℝ) < (x.1.2.2.1 : ℝ) := by
    simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨U, hU, hrelax, hmass⟩ := normalise hd ha hB hN
  have hsum := unirec_model hr hC hK.adm ha hK.root hK.least hμ had hd3 hM hX hfam
    (row_floor X hx hd2) hU hrelax
  rw [sum_wq_eq hK.adm ha hK.least hd.le hU, prefixMass_lift] at hsum
  linarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.unirec_paid
