module
public import Shortcut.W8LOW.Low.UnirecFull

@[expose] public section


/-!
# `rem:cj-unirec-ell7` at model level (the extra row `(H,B,L,Q_0) = (1628/511, 104/511, 7, 16)`)

For `ℓ = 7`, `73/252 ≤ d ≤ 1/3` (the third window), with `U = B_act u / B`, `B_act = bound(X)/d`
(i.e. `U = bound(X)/(aB)`), the remark's normalisation condition `U ≥ 2` is kept as the hypothesis `hU2`.
`B_act ≥ B` comes from `P_7(d)/d = (2-h/6)/7 ≥ 104/511` (`h ≤ 252/73`), and `B_act ≥ 1 - h/4` from eq:cj-Slow;
together they give the relaxed legality for every `k ≥ 4`.
-/

set_option autoImplicit false

noncomputable section

namespace Shortcut.W8LOW.Low
open CoreJia Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.P8

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

theorem ell7_coef : ∃ C, mkCoef 16 7 (floorN (1628 / 511)) = some C := by
  have h := extraRowOK_ok
  unfold rowOK at h
  revert h
  cases mkCoef 16 7 (floorN (1628 / 511)) with
  | none => simp
  | some C => intro _; exact ⟨C, rfl⟩

open scoped Classical in
/-- **rem:cj-unirec-ell7 (model level)**: `ℓ = 7`, `73/252 ≤ d ≤ 1/3`, normalisation `bound(X)/(a·104/511) ≥ 2`,
half-full subgroups `∋ σ, ∌ ν` of index `≥ 16` ⇒ paid -/
theorem unirec_ell7_full (X : Model q ℓ) (hℓ7 : ℓ = 7) (hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val)
    (hz0 : ∀ i g, (0 : ℝ) ∈ X.layers i g → i = 0 ∧ g = 0)
    {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d) (hρ : a ∈ X.layers 0 ρ)
    (hleast : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t) (htop : 0 < X.topMass)
    (hd1 : 73 / 252 ≤ X.d) (hd2 : X.d ≤ 1 / 3)
    (hU2 : 2 ≤ X.bound / (a * ((104 / 511 : ℚ) : ℝ)))
    (hQ0 : ∀ H : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H →
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H → ∀ y, HalfFull (lift X) a X.d H y → 16 ≤ H.index) :
    X.Paid := by
  by_contra hu
  have hu' : X.bound < X.score X.d := lt_of_not_ge hu
  have hd := X.positive
  have hK := lift_clock X ha had hρ hleast
  obtain ⟨C, hC⟩ := ell7_coef
  obtain ⟨μ, hμ⟩ := model_target_even X hdiv
  have hfl : floorN (1628 / 511) = 3 := floorN_eq (by norm_num) (by norm_num)
  have hflR : ⌊((1628 / 511 : ℚ) : ℝ)⌋₊ = 3 := floor_eq' (by norm_num) (by norm_num)
  have hX : IdxHyp (lift X) a X.d (ρ, 0) (X.eta, -1) 16 7 (floorN (1628 / 511)) := by
    rw [hfl]
    exact idxHyp_of X hu hdiv ha had hρ htop hd2 (by omega) le_rfl le_rfl (by push_cast; linarith) hQ0
      (fun H _ _ h => by simp [exception] at h)
  -- budget: `B d ≤ bound` (P_7) and `d - 1/4 ≤ bound` (eq:cj-Slow)
  set B : ℝ := ((104 / 511 : ℚ) : ℝ) with hBdef
  have hB : B = 104 / 511 := by rw [hBdef]; push_cast; ring
  have hS7 : B * X.d ≤ X.bound := by
    have hs := stair_two ℓ (by omega) X.d
    subst hℓ7
    norm_num at hs
    have := stair_le_bound X
    rw [hB]; linarith
  have hgap : X.d - 1 / 4 ≤ X.bound := by
    have := env_ge_gap (N := 3) (by norm_num) (d := X.d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at this
    linarith [env_le_bound X]
  have hBpos : 0 < B := by rw [hB]; norm_num
  have haB : 0 < a * B := mul_pos ha hBpos
  set U := X.bound / (a * B) with hUdef
  have hUu : X.d / a ≤ U := by
    rw [hUdef, div_le_div_iff₀ ha haB]
    nlinarith
  have hrelax : ∀ k : ℕ, ⌊((1628 / 511 : ℚ) : ℝ)⌋₊ + 1 ≤ k →
      ((k : ℝ) - 1 / X.d) * (X.d / a) ≤ ((k : ℝ) - ((1628 / 511 : ℚ) : ℝ)) * U := by
    intro k hk
    rw [hflR] at hk
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have e1 : ((k : ℝ) - 1 / X.d) * (X.d / a) = ((k : ℝ) * X.d - 1) / a := by field_simp
    have e2 : ((k : ℝ) - ((1628 / 511 : ℚ) : ℝ)) * U = ((k : ℝ) - 1628 / 511) * X.bound / (a * B) := by
      rw [hUdef]; push_cast; ring
    rw [e1, e2, div_le_div_iff₀ ha haB]
    -- `(kd-1)B ≤ (k-H) bound`, using `bound ≥ max(Bd, d-1/4)`
    have hkH : (0 : ℝ) ≤ (k : ℝ) - 1628 / 511 := by linarith
    have key : ((k : ℝ) * X.d - 1) * (104 / 511) ≤ ((k : ℝ) - 1628 / 511) * X.bound := by
      rcases le_total (X.d * (1628 / 511)) 1 with h | h
      · have h1 := mul_le_mul_of_nonneg_left hS7 hkH
        rw [hB] at h1
        have e : ((k : ℝ) - 1628 / 511) * (104 / 511 * X.d) - ((k : ℝ) * X.d - 1) * (104 / 511) =
            104 / 511 * (1 - X.d * (1628 / 511)) := by ring
        linarith
      · have h1 := mul_le_mul_of_nonneg_left hgap hkH
        have e : ((k : ℝ) - 1628 / 511) * (X.d - 1 / 4) - ((k : ℝ) * X.d - 1) * (104 / 511) =
            ((k : ℝ) / 4 - 1) * (X.d * (1628 / 511) - 1) := by ring
        have h2 : 0 ≤ ((k : ℝ) / 4 - 1) * (X.d * (1628 / 511) - 1) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
    rw [hB]
    have := mul_le_mul_of_nonneg_right key ha.le
    linarith
  have hmass : B * U < prefixMass (lift X) X.d / a := by
    rw [prefixMass_lift, hUdef]
    have e : B * (X.bound / (a * B)) = X.bound / a := by field_simp
    rw [e]
    exact div_lt_div_of_pos_right hu' ha
  have hsum := unirec_model_ell7 hC hK.adm ha hK.root hK.least hμ had (by linarith) hX
    (hfam_of_unpaid X hu hz0 ha had hρ hleast) hU2 (by rw [hflR]; push_cast; rw [le_div_iff₀ hd]; linarith)
    hUu hrelax
  rw [sum_wq_eq hK.adm ha hK.least hd.le hUu] at hsum
  linarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.unirec_ell7_full
