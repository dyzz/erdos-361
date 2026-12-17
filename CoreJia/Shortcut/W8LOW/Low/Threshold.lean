module
public import Shortcut.W8LOW.Low.RowsH
public import Shortcut.W8LOW.Low.Bridge
public import Shortcut.W8LOW.Low.ThreshAvg

@[expose] public section


/-! # W8LOW: lem:cj-threshold (class level)

On an arbitrary finite Abelian group `Q` with first clock (`Clock`), `σ ∈ H`, `I = [Q:H]`:
* `occ_gt_half_iff`: half-full ⇔ `o_y > 1/2` (classstrips (i));
* `phi_le_slide`: a class that is not half-full has `φ_y ≤ o(d-β_y) + o(1-o)a` (proof of classrows (d));
* `threshold_avg`: there is `ξ ∈ (1/3,1/2)` with `Z ⊆ K ⊆ L ⊆ A` and
  `I·μ(Ω;d)/d ≤ (1/6)Σ_K(1-b) + (1/3)Σ_L(1-b) + l x/4 + (r-l)x/36 + Σ_Z (1-u)/2`
  (`b = β/d`, `u = θ/d`, `x = a/d`; the paper's `tv/2` is `Σ_Z (1-u)/2`);
* `threshold_shift`: for every `ξ ∈ (1/3,1/2)`, `z ∈ Z`, `e ∈ Ω_γ`, `0 ≤ e < (h+x-2-u_z)d`:
  `ν̄ ∉ z + K + L + γ̄`; `threshold_shift3`: the same for `e < (h+x-3)d` and all `z ∈ Z`.
`K ξ = {y : o_y > ξ}`, `L ξ = {y : o_y > 1-2ξ}`, `A` = active classes, `Z` = half-full classes. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace Shortcut.W8LOW.Low

open Erdos361.Final Erdos361.W0Contract

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

section Sets
variable (Ω : Q → Set ℝ) (a d : ℝ) (H : AddSubgroup Q)


end Sets

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {H : AddSubgroup Q}

/-- a positive strip has a point of `Ω` in `[0,t]` -/
theorem nonempty_of_str_pos {ν : Q} (hΩ : TargetAdmissible Ω ν) {c : Q ⧸ H} {t : ℝ}
    (h : 0 < str Ω a H c t) : ∃ g ∈ lab H c, (Ω g ∩ Icc 0 t).Nonempty := by
  by_contra hne
  push Not at hne
  have : str Ω a H c t = 0 := by
    unfold str
    rw [Finset.sum_eq_zero, zero_div]
    intro g hg
    have : win Ω a t g = ∅ := by
      ext x
      simp only [win, mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      intro hx _ hxt
      have : x ∈ Ω g ∩ Icc 0 t := ⟨hx, hΩ.nonnegative g x hx, hxt⟩
      rw [hne g hg] at this; exact this
    rw [this]; simp
  linarith


/-- positive end occupancy ⇒ active -/
theorem active_of_occ_pos (C : Clock Ω ν σ a d) {y : Q ⧸ H} (h : 0 < occ Ω a d H y) : Active Ω d H y := by
  have hs : 0 < str Ω a H y d := by
    by_contra hc; push Not at hc
    have : occ Ω a d H y ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (index_pos H).le hc) C.ha.le
    linarith
  obtain ⟨g, hg, e, he, he'⟩ := nonempty_of_str_pos C.adm hs
  exact ⟨g, hg, e, he, he'.2⟩

/-- `o_y > 1/2 ⇔` `y` half-full (classstrips (i)) -/
theorem occ_gt_half_iff (C : Clock Ω ν σ a d) (hσH : σ ∈ H) (y : Q ⧸ H) :
    1 / 2 < occ Ω a d H y ↔ HalfFull Ω a d H y := by
  have hI := index_pos H
  have key : ∀ v, 1 / 2 < H.index * str Ω a H y v / a ↔ a / (2 * H.index) < str Ω a H y v := by
    intro v
    rw [lt_div_iff₀ C.ha, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    exact ⟨d, C.ha.trans_le C.had, le_rfl, (key d).1 h⟩
  · rintro ⟨v, _, hvd, hs⟩
    have := classstrips_i C.adm C.ha.le C.root hσH y hvd
    exact (key d).2 (hs.trans_le this)










end Shortcut.W8LOW.Low
