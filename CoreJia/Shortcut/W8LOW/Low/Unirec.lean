module
public import Shortcut.W8LOW.Low.SysModel
public import Shortcut.W8LOW.P8.Main

@[expose] public section


/-! # W8LOW: prop:cj-unirec at model level (conditional)

`model_sys` + `p8_rows` (resp. `p8_extra`): for a parameter row `r = (Q_0, H, B, L)` of `p8final` and a model
satisfying the index hypotheses `IdxHyp` (with `M = Q_0`, `L`, `h' = ⌊H⌋`), the familyword avoidance and the
normalisation `⌊H⌋ ≤ 1/d`, `d/a ≤ U`, `relax`, the window mass is at most the budget:
`Σ_{i < ⌊U⌋} w(d - i a) ≤ B U` (i.e. `F(d)/a ≤ B U` — the model cannot be unpaid). -/

set_option autoImplicit false

noncomputable section

open Finset

namespace Shortcut.W8LOW.Low

open Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.P8

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q}

/-- **prop:cj-unirec** (rows of the table), model level, conditional on `IdxHyp`, familyword and normalisation -/
theorem unirec_model {r : ℕ × ℚ × ℚ × ℕ} (hr : r ∈ rows) {C : Coef}
    (hC : mkCoef r.1 r.2.2.2 (floorN r.2.1) = some C)
    (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) {μ : Q} (hμ : ν = μ + μ) {d : ℝ} (had : a ≤ d)
    (hd3 : 3 * d ≤ 1 + 2 * a) (hM : 1 ≤ r.1)
    (hX : IdxHyp Ω a d σ ν r.1 r.2.2.2 (floorN r.2.1))
    (hfam : ∀ (j : ℕ) (t : ℝ), 0 ≤ t → (j + 2) * t ≤ 1 + a → FamAvoid Ω σ ν j t)
    {U : ℝ} (hH : (⌊(r.2.1 : ℝ)⌋₊ : ℝ) ≤ 1 / d) (hU : d / a ≤ U)
    (hrelax : ∀ k : ℕ, ⌊(r.2.1 : ℝ)⌋₊ + 1 ≤ k → ((k : ℝ) - 1 / d) * (d / a) ≤ ((k : ℝ) - r.2.1) * U) :
    ∑ i ∈ range ⌊U⌋₊, wq Ω a (a * (d / a - i)) ≤ (r.2.2.1 : ℝ) * U := by
  by_contra hmass
  push Not at hmass
  exact p8_rows r hr C hC _ _ _ _ _
    (model_sys hΩ ha hσ hleast hμ had hd3 hM hC hX hfam hH hU hrelax hmass)

/-- **rem:cj-unirec-ell7** (the extra `ℓ = 7`, `Q_0 = 16` row), model level, for `U ≥ 2` -/
theorem unirec_model_ell7 {C : Coef} (hC : mkCoef 16 7 (floorN (1628 / 511)) = some C)
    (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) {μ : Q} (hμ : ν = μ + μ) {d : ℝ} (had : a ≤ d)
    (hd3 : 3 * d ≤ 1 + 2 * a)
    (hX : IdxHyp Ω a d σ ν 16 7 (floorN (1628 / 511)))
    (hfam : ∀ (j : ℕ) (t : ℝ), 0 ≤ t → (j + 2) * t ≤ 1 + a → FamAvoid Ω σ ν j t)
    {U : ℝ} (hU2 : 2 ≤ U) (hH : (⌊((1628 / 511 : ℚ) : ℝ)⌋₊ : ℝ) ≤ 1 / d) (hU : d / a ≤ U)
    (hrelax : ∀ k : ℕ, ⌊((1628 / 511 : ℚ) : ℝ)⌋₊ + 1 ≤ k →
      ((k : ℝ) - 1 / d) * (d / a) ≤ ((k : ℝ) - ((1628 / 511 : ℚ) : ℝ)) * U) :
    ∑ i ∈ range ⌊U⌋₊, wq Ω a (a * (d / a - i)) ≤ ((104 / 511 : ℚ) : ℝ) * U := by
  by_contra hmass
  push Not at hmass
  exact p8_extra C hC _ _ _ _ _ hU2
    (model_sys hΩ ha hσ hleast hμ had hd3 (by norm_num) hC hX hfam hH hU hrelax hmass)

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.unirec_model
#print axioms Shortcut.W8LOW.Low.unirec_model_ell7
