module
public import Shortcut.W8LOW.Low.Rows
public import Shortcut.W8LOW.Low.Strips3

@[expose] public section


/-! # W8LOW: lem:cj-d23-classrows (h) -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set

namespace Shortcut.W8LOW.Low

open Erdos361.Final

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {H : AddSubgroup Q}

/-- an active class has a label with a point in `[0,d]` -/
theorem active_point (C : Clock Ω ν σ a d) {y : Q ⧸ H} (hy : Active Ω d H y) :
    ∃ g ∈ lab H y, (Ω g ∩ Icc 0 d).Nonempty := by
  obtain ⟨g, hg, e, he, hed⟩ := hy
  exact ⟨g, hg, e, he, C.adm.nonnegative _ _ he, hed⟩

/-- a positive strip has a point -/
theorem strip_point {y : Q ⧸ H} {v : ℝ} (hs : 0 < str Ω a H y v) :
    ∃ g ∈ lab H y, ∃ x ∈ Ω g, v - a < x ∧ x ≤ v := by
  by_contra hno
  push Not at hno
  have : str Ω a H y v = 0 := by
    unfold str
    rw [Finset.sum_eq_zero, zero_div]
    intro g hg
    have : win Ω a v g = ∅ := by
      ext x; simp only [win, mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨hx, h1, h2⟩; exact absurd h2 (not_le.2 (hno g hg x hx h1))
    simp [this]
  linarith

/-- a half-full class is active -/
theorem HalfFull.active (C : Clock Ω ν σ a d) {y : Q ⧸ H} (hy : HalfFull Ω a d H y) : Active Ω d H y := by
  obtain ⟨v, _, hvd, hs⟩ := hy
  have hpos : 0 < str Ω a H y v := lt_trans (div_pos C.ha (by linarith [index_pos H])) hs
  obtain ⟨g, hg, x, hx, _, hxv⟩ := strip_point hpos
  exact ⟨g, hg, x, hx, hxv.trans hvd⟩

/-- a half-full class has end occupancy `> 1/2` -/
theorem HalfFull.occ_gt (C : Clock Ω ν σ a d) (hσH : σ ∈ H) {y : Q ⧸ H} (hy : HalfFull Ω a d H y) :
    1 / 2 < occ Ω a d H y := by
  obtain ⟨v, _, hvd, hs⟩ := hy
  have hm := classstrips_i C.adm C.ha.le C.root hσH y hvd
  have hI := index_pos H
  unfold occ
  rw [lt_div_iff₀ C.ha]
  have : a / 2 < (H.index : ℝ) * str Ω a H y v := by
    have := mul_lt_mul_of_pos_left hs hI
    rwa [show (H.index : ℝ) * (a / (2 * H.index)) = a / 2 by field_simp] at this
  nlinarith


end Shortcut.W8LOW.Low

