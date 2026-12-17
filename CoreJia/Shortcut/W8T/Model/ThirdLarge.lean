module
public import Shortcut.W8T.Model.ThirdBuild
public import Shortcut.W8T.Model.HQ0

@[expose] public section


/-!
# `prop:cj-third-large` (8.188, `ℓ > 7`) and `prop:cj-third-paid` (8.195) for reduced models

* `third_large`: `Reduced X`, `ℓ > 7`, `73/252 ≤ d < 1/3` ⇒ paid;
* `third_paid`: **the third window**, all `ℓ`.
The strict inequality `T_0 > pU` comes from `bound < score` (unpaid), so the zero-margin certificates suffice.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Finset
open scoped Classical

namespace Shortcut.W8T.Model
open CoreJia Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.P8

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ] {X : Model q ℓ} {a : ℝ} {ρ : ZMod q}

/-- budget and relaxed legality, `p = 12/67`, `h_* = 220/67 = 4(1-p)`, `U = bound/(a p)` -/
theorem third_norm {d b a : ℝ} (hd : 0 < d) (ha : 0 < a) (h1 : 12 / 67 * d ≤ b) (h2 : d - 1 / 4 ≤ b) :
    d / a ≤ b / (a * (12 / 67)) ∧
      ∀ k : ℕ, 4 ≤ k → ((k : ℝ) - 1 / d) * (d / a) ≤ ((k : ℝ) - hst) * (b / (a * (12 / 67))) := by
  constructor
  · rw [div_le_div_iff₀ ha (by positivity)]; nlinarith
  · intro k hk
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have e1 : ((k : ℝ) - 1 / d) * (d / a) = ((k : ℝ) * d - 1) / a := by field_simp
    have e2 : ((k : ℝ) - hst) * (b / (a * (12 / 67))) = ((k : ℝ) - hst) * b / (a * (12 / 67)) := by ring
    rw [e1, e2, div_le_div_iff₀ ha (by positivity)]
    unfold hst
    have hkH : (0 : ℝ) ≤ (k : ℝ) - 220 / 67 := by linarith
    have key : ((k : ℝ) * d - 1) * (12 / 67) ≤ ((k : ℝ) - 220 / 67) * b := by
      rcases le_total (d * (220 / 67)) 1 with h | h
      · have h3 := mul_le_mul_of_nonneg_left h1 hkH
        linarith
      · have h3 := mul_le_mul_of_nonneg_left h2 hkH
        have h4 : 0 ≤ ((k : ℝ) / 4 - 1) * (d * (220 / 67) - 1) := mul_nonneg (by linarith) (by linarith)
        linarith
    have := mul_le_mul_of_nonneg_right key ha.le
    linarith

/-- the family hypotheses `TH` of an unpaid model in the third window, `ℓ > 7` -/
theorem RC.toTH (R : RC X a ρ) (hℓ : 8 ≤ ℓ) (hd1 : 2 / 7 ≤ X.d) (hd2 : X.d < 1 / 3) :
    ∃ μ, TH (lift X) a X.d (ρ, 0) (X.eta, -1) μ (X.bound / (a * (12 / 67))) := by
  have hd := X.positive
  have hK := R.clock
  have ha := R.ha
  obtain ⟨μ, hμ⟩ := model_target_even X R.div
  have hQ := fun H hσ hν y hy => hQ0_big R hℓ (by linarith) hd2.le H hσ hν y hy
  have hgap : X.d - 1 / 4 ≤ X.bound := (env_gap3 (by linarith) hd2.le).trans (env_le_bound X)
  obtain ⟨hU, hrelax⟩ := third_norm hd ha ((env_third hd1 hd2.le).trans (env_le_bound X)) hgap
  have hlong := third_long_model X R.unpaid R.div (by omega) ha R.had R.root R.least hd1 hd2
  refine ⟨μ, ⟨hK.adm, ha, hK.root, hK.least, hμ, by linarith, by linarith, ?_, ?_,
    hfam_of_unpaid X R.unpaid R.z0 ha R.had R.root R.least, hU, hrelax, ?_⟩⟩
  · exact idxHyp_of X R.unpaid R.div ha R.had R.root R.top hd2.le (ell_ge X hℓ) (by norm_num) le_rfl
      (by push_cast; linarith) (fun H hσ hν y hy => le_trans (by norm_num) (hQ H hσ hν y hy))
      (fun H _ _ h => by simp [exception] at h)
  · intro K hσ hν hlt y hy
    have := hQ K hσ hν y hy
    omega
  · rw [prefixMass_lift]
    have e : 12 / 67 * (X.bound / (a * (12 / 67))) = X.bound / a := by field_simp
    rw [e]
    exact div_lt_div_of_pos_right (lt_of_not_ge R.unpaid) ha

/-- **`prop:cj-third-large`, `ℓ > 7`** (8.188), reduced models -/
theorem third_large (hR : Shortcut.W8.Reduced X) (hℓ : 7 < ℓ) (hd1 : 73 / 252 ≤ X.d) (hd2 : X.d < 1 / 3) :
    X.Paid := by
  by_contra hu
  obtain ⟨a, ρ, R⟩ := RC.of_reduced hR hu
  obtain ⟨μ, T⟩ := R.toTH hℓ (by linarith) hd2
  exact T.false

/-- **`prop:cj-third-paid`** (8.195), the third window for all `ℓ` -/
theorem third_paid (hR : Shortcut.W8.Reduced X) (_ih : Shortcut.W8.MinimalBelow q) (hd1 : 73 / 252 < X.d)
    (hd2 : X.d < 1 / 3) : X.Paid := by
  rcases (ell_ge_seven hR hd2.le).eq_or_lt with h | h
  · exact third_seven hR h.symm hd1.le hd2
  · exact third_large hR h hd1.le hd2

/-- the window `1/6 ≤ d < 1/3`: `window_mid` and `third_paid` together -/
theorem window_sixth_third (hR : Shortcut.W8.Reduced X) (ih : Shortcut.W8.MinimalBelow q) (hd1 : 1 / 6 ≤ X.d)
    (hd2 : X.d < 1 / 3) : X.Paid := by
  rcases le_or_gt X.d (73 / 252) with h | h
  · exact window_mid hR hd1 h
  · exact third_paid hR ih h hd2

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.third_large
#print axioms Shortcut.W8T.Model.third_paid
#print axioms Shortcut.W8T.Model.window_sixth_third
