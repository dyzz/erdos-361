module
public import Shortcut.W8LOW.Low.Fields2

@[expose] public section


/-! # W8LOW: the periodic-branch field (F2') of prop:cj-unirec at model level

`w(t) ≤ max (1/j, min (P_j, D_{j+2} (t/a - 1)^+))` for `j` legal copies of `t` (`j t ≤ 1 + a`):
if `w(t) > 1/j`, `window_Pj` gives a stable quotient `J` with `j r + 2 + … ≤ I + j`, so
`r/I ≤ f_j(I) ≤ D_{j+2}` (`D_4 = 1/2` for `j = 2`), and `w(t) ≤ F(t)/a ≤ (r/I)(t-a)/a`
(`wq_le_F`, `F_le_rank` = classarea (i)). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Pointwise Classical

namespace Shortcut.W8LOW.Low

open Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.P8

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q}
variable {M L h' : ℕ} {C : Coef}

/-- the `k = 2` slope entry: `D_4 = 1/2` -/
theorem mkCoef_d4 {M L h : ℕ} {C : Coef} (hC : mkCoef M L h = some C) : C.d 4 = 1 / 2 := by
  unfold mkCoef at hC
  cases hcs : (List.range' 2 59).mapM (coefK M L h) with
  | none => simp [hcs] at hC
  | some cs =>
  simp only [hcs, Option.some.injEq] at hC
  subst hC
  have hck := mapM_range' (coefK M L h) (0, 0, 0) 59 2 cs hcs 0 (by omega)
  simp only [add_zero, coefK, show (2 : ℕ) ≤ 2 from le_rfl, if_true, Option.some.injEq] at hck
  have hD : Coef.d ⟨[0, 0] ++ cs.map (·.1), [0, 0, 0, 1] ++ cs.map (·.2.1), [0, 0] ++ cs.map (·.2.2),
      bndPairs.map fun mt => (mt, bound M L mt.1 mt.2)⟩ 4 = (cs.getD 0 (0, 0, 0)).2.1 := by
    unfold Coef.d
    rw [List.getD_append_right _ _ _ _ (by simp)]
    exact List.getD_map (l := cs) (d := ((0 : ℚ), (0 : ℚ), (0 : ℚ))) (f := fun x : ℚ × ℚ × ℚ => x.2.1)
  rw [hD, ← hck]
  norm_num

/-- the window is below the quotient support times the elapsed clock time -/
theorem wq_le_rank_time (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x)
    (J : AddSubgroup Q) (t : ℝ) :
    wq Ω a t ≤ ((cls Ω t J).card / (J.index : ℝ)) * max 0 (t / a - 1) := by
  have hI : (0 : ℝ) < J.index := index_pos J
  have h1 := wq_le_F hΩ ha t
  have h2 := F_le_rank hleast hΩ J t
  have e : max 0 (t / a - 1) = max 0 (t - a) / a := by
    rw [show t / a - 1 = (t - a) / a by field_simp, ← max_div_div_right ha.le, zero_div]
  rw [e, div_mul_div_comm, le_div_iff₀ (mul_pos hI ha)]
  have h3 : (J.index : ℝ) * (a * wq Ω a t) ≤ J.index * prefixMass Ω t := mul_le_mul_of_nonneg_left h1 hI.le
  nlinarith

/-- **(F2') periodic branch** -/
theorem field_period (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) {μ : Q} (hμ : ν = μ + μ) {d : ℝ}
    (hC : mkCoef M L h' = some C) (hX : IdxHyp Ω a d σ ν M L h') {j : ℕ} (hj2 : 2 ≤ j) (hj60 : j ≤ 60)
    {t : ℝ} (ht : 0 ≤ t) (htd : t ≤ d) (hjt : j * t ≤ 1 + a) :
    wq Ω a t ≤ max (1 / (j : ℝ)) (min (C.p j : ℝ) ((C.d (j + 2) : ℝ) * max 0 (t / a - 1))) := by
  by_cases hw : wq Ω a t ≤ 1 / (j : ℝ)
  · exact hw.trans (le_max_left _ _)
  push Not at hw
  refine le_trans ?_ (le_max_right _ _)
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hta : a < t := by
    by_contra hle
    push Not at hle
    have := (field_zero hΩ ha hleast hle).1
    rw [this] at hw
    have : (0 : ℝ) < 1 / j := by positivity
    linarith
  have htpos : 0 < t := ha.trans hta
  obtain ⟨H, hσH, hνH, -, hr⟩ := window_Pj hΩ ha hσ hμ (by omega : 1 ≤ j) ht hjt hw
  have hI : (0 : ℝ) < H.index := index_pos H
  -- `r/I ≤ D_{j+2}`
  have hD : ((cls Ω t H).card : ℝ) / H.index ≤ (C.d (j + 2) : ℝ) := by
    rcases eq_or_lt_of_le hj2 with rfl | hj3
    · rw [mkCoef_d4 hC]
      have h2 : 2 * (cls Ω t H).card ≤ H.index := by split_ifs at hr <;> omega
      rw [div_le_iff₀ hI]
      have : (2 * (cls Ω t H).card : ℝ) ≤ H.index := by exact_mod_cast h2
      push_cast; linarith
    · have hall := hX.idx H hσH hνH
      have h7 := allowed_ge7 hall
      have h1 := r_le_fk (by omega : 1 ≤ j) (by omega : 2 ≤ H.index) hr
      have h2 := ((mkCoef_sound hC).1 j (by omega) hj60).2.2.2.2 H.index hall
      have : ((cls Ω t H).card : ℚ) / H.index ≤ C.d (j + 2) := h1.trans h2.2.1
      have h' := (Rat.cast_le (K := ℝ)).2 this
      rwa [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at h'
  refine le_min ?_ ?_
  · rcases eq_or_lt_of_le hj2 with rfl | hj3
    · rw [(mkCoef_two hC).1]
      have := field_capP_two hΩ ha hσ hμ ht (by exact_mod_cast hjt)
      push_cast; linarith
    · exact field_capP hΩ ha hσ hμ hC hX (by omega) hj60 htpos htd hjt
  · exact (wq_le_rank_time hΩ ha hleast H t).trans
      (mul_le_mul_of_nonneg_right hD (le_max_left _ _))

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.mkCoef_d4
#print axioms Shortcut.W8LOW.Low.wq_le_rank_time
#print axioms Shortcut.W8LOW.Low.field_period
