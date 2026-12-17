module
public import Shortcut.W8LOW.Low.ThirdLong
public import Shortcut.W8LOW.Low.UnirecEll7

@[expose] public section


/-! # W8LOW: lem:cj-third-long at model level, and rem:cj-unirec-ell7 without the `U ≥ 2` hypothesis

* `third_long_model`: an unpaid model with the reduced prime condition, `ℓ ≥ 7`, `2/7 ≤ d < 1/3` and first clock
  `(a,ρ)` has `a < d/2` (`x < 1/2`). Inputs: `idx_allowed` (every `ν`-avoiding subgroup has index `≥ 7`),
  `model_target_even` (`ν = 2μ`), `bound ≥ S(d) ≥ max(3/56, d - 1/4)` (`U_7`, `U_3`).
* `unirec_ell7_paid`: `unirec_ell7_full` with `hU2` discharged (`U = bound/(a·104/511) ≥ d/a > 2`); the
  range is `73/252 ≤ d < 1/3` (the paper's third window is `73/252 < d < 1/3`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set

namespace Shortcut.W8LOW.Low

open CoreJia Erdos361.Final Erdos361.W0Contract

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

/-- **lem:cj-third-long** (model level): `x = a/d < 1/2`. -/
theorem third_long_model (X : Model q ℓ) (hu : ¬ X.Paid) (hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val)
    (hℓ : 7 ≤ ℓ) {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d) (hρ : a ∈ X.layers 0 ρ)
    (hleast : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t) (hd1 : 2 / 7 ≤ X.d) (hd3 : X.d < 1 / 3) :
    a < X.d / 2 := by
  have K := lift_clock X ha had hρ hleast
  obtain ⟨μ, hμ⟩ := model_target_even X hdiv
  have hidx : ∀ J : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ J →
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ J → 7 ≤ J.index := fun J _ hνJ =>
    allowed_ge7 (idx_allowed X hu hdiv (L := 7) (h' := 3) hℓ le_rfl le_rfl (by push_cast; linarith) J hνJ)
  have hb1 : 3 / 56 ≤ X.bound := by
    have := env_ge_U7 (d := X.d) (by linarith)
    rw [min_eq_right hd1] at this
    linarith [env_le_bound X]
  have hb2 : X.d - 1 / 4 ≤ X.bound := by
    have := env_ge_gap (N := 3) (by norm_num) (d := X.d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at this
    linarith [env_le_bound X]
  have hY : X.bound < prefixMass (lift X) X.d := by
    rw [prefixMass_lift]; exact lt_of_not_ge hu
  exact third_long K.adm ha K.root K.least hμ hidx had (by linarith) hd3 hb1 hb2 hY

open scoped Classical in
/-- **rem:cj-unirec-ell7 (model level), `U ≥ 2` discharged**: `ℓ = 7`, `73/252 ≤ d < 1/3`, reduced prime
condition, zero time only at the origin, first clock, top mass `> 0`, half-full subgroups `∋ σ, ∌ ν` of index
`≥ 16` ⇒ paid. -/
theorem unirec_ell7_paid (X : Model q ℓ) (hℓ7 : ℓ = 7) (hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val)
    (hz0 : ∀ i g, (0 : ℝ) ∈ X.layers i g → i = 0 ∧ g = 0)
    {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d) (hρ : a ∈ X.layers 0 ρ)
    (hleast : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t) (htop : 0 < X.topMass)
    (hd1 : 73 / 252 ≤ X.d) (hd2 : X.d < 1 / 3)
    (hQ0 : ∀ H : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H →
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H → ∀ y, HalfFull (lift X) a X.d H y → 16 ≤ H.index) :
    X.Paid := by
  by_contra hu
  have hx := third_long_model X hu hdiv (by omega) ha had hρ hleast (by linarith) hd2
  have hd := X.positive
  have hS7 : (104 / 511 : ℝ) * X.d ≤ X.bound := by
    have hs := stair_two ℓ (by omega) X.d
    subst hℓ7
    norm_num at hs
    have := stair_le_bound X
    linarith
  have hU2 : 2 ≤ X.bound / (a * ((104 / 511 : ℚ) : ℝ)) := by
    push_cast
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  exact hu (unirec_ell7_full X hℓ7 hdiv hz0 ha had hρ hleast htop hd1 hd2.le hU2 hQ0)

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.third_long_model
#print axioms Shortcut.W8LOW.Low.unirec_ell7_paid
