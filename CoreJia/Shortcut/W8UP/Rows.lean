module
public import Shortcut.W8UP.Range

@[expose] public section


/-! # The arithmetic of one triple of layers

All the inequalities produced by the reflections of §8.10 are collected as real hypotheses;
this file contains only the linear bookkeeping that turns them into `e + f + y ≤ 3B`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Shortcut.W8UP

/-- The three-layer estimate.  `(b,x,c)`, `(A,z,C)`, `(u,v,w)` are the `Q`-layers of the
nested families `E ⊇ X ⊇ Y`, with masses `e, f, y`; `β` is the mass of `X₀` on `[0,1-2d]`. -/
theorem triple_arith {b x c A z C u v w e f y d B β : ℝ}
    (hd1 : 55 / 126 < d) (hd2 : d ≤ 4 / 9) (hB1 : 3 / 28 ≤ B) (hB2 : d - 1 / 3 ≤ B)
    (hB6 : (6 * d - 1) / 16 ≤ B)
    -- nesting inside each family
    (hcx : c ≤ x) (hxb : x ≤ b) (hCz : C ≤ z) (hzA : z ≤ A) (hwv : w ≤ v) (hvu : v ≤ u)
    -- nesting between the families
    (huA : u ≤ A) (hvz : v ≤ z) (hwC : w ≤ C) (hAb : A ≤ b) (hzx : z ≤ x) (hCc : C ≤ c)
    (hw0 : 0 ≤ w) (hβ0 : 0 ≤ β)
    (he3 : b + x + c = 3 * e) (hf3 : A + z + C = 3 * f) (hy3 : u + v + w = 3 * y)
    (he : e ≤ 2 * B) (hf : f ≤ B)
    -- complementary pairs, in the form `Π(d,b_*) < 2B`
    (q1 : 0 < b → 0 < w → b + w < 2 * B) (q2 : 0 < x → 0 < v → x + v < 2 * B)
    (q3 : 0 < c → 0 < u → c + u < 2 * B)
    -- the sparse regime `b ≤ d/2`
    (sparse2 : b ≤ d / 2 → 0 < x → 0 < v → x + v ≤ 3 * d - 1 / 2 - 3 * b)
    (sparse3 : b ≤ d / 2 → 0 < c → 0 < u → c + u ≤ 3 * d - 1 / 2 - 3 * b)
    (sparseT : b ≤ d / 2 → 0 < u → 0 < x → u + x + x ≤ 5 * d - 1 - 3 * b)
    -- the dense regime `b > d/2`
    (r1 : d / 2 < b → b + u ≤ 2 * d - 1 / 3)
    (r2 : d / 2 < b → A ≤ d - 1 / 6)
    (r3 : d / 2 < b → β ≤ (1 - 2 * d) / 3)
    (r4 : d / 2 < b → 0 < u → 0 < x → b + u + 2 * x ≤ 4 * d - 1)
    (r5 : d / 2 < b → 0 < u → 0 < c → b + u + c ≤ 2 * d - 1 / 2)
    (r6 : d / 2 < b → 0 < x → 0 < v → b + x + v ≤ 2 * d - 1 / 2)
    (r7 : d / 2 < b → 0 < z → A + 2 * z ≤ 3 * d - 1 + β)
    (r8 : d / 2 < b → 0 < β → 0 < z → 0 < x → b + β + z + x ≤ d)
    (r9 : d / 2 < b → 0 < x → 0 < v → A + x + v ≤ 3 * d - 1 + β) :
    e + f + y ≤ 3 * B := by
  by_contra hcon
  push_neg at hcon
  have hey : 2 * B < e + y := by linarith
  have hfin := final_bounds hd1 hd2 hB1 hB2
  obtain ⟨fa, fb, fc, fd⟩ := hfin
  -- `u > 0`
  have hv0 : 0 ≤ v := le_trans hw0 hwv
  have hu0' : 0 ≤ u := le_trans hv0 hvu
  have hx0 : 0 ≤ x := le_trans (le_trans hw0 hwC) (le_trans hCc hcx)
  have hc0 : 0 ≤ c := le_trans (le_trans hw0 hwC) hCc
  have hC0 : 0 ≤ C := le_trans hw0 hwC
  have hz0 : 0 ≤ z := le_trans hC0 hCz
  have hA0 : 0 ≤ A := le_trans hz0 hzA
  have hb0 : 0 ≤ b := le_trans hx0 hxb
  have hu : 0 < u := by
    rcases hu0'.eq_or_lt with h | h
    · exfalso; linarith
    · exact h
  -- `w = 0`
  have hw : w = 0 := by
    rcases hw0.eq_or_lt with h | h
    · exact h.symm
    · exfalso
      have h1 := q1 (by linarith) h
      have h2 := q2 (by linarith) (by linarith)
      have h3 := q3 (by linarith) hu
      linarith
  -- `b > 2B`
  have hb : 2 * B < b := by
    by_contra hbb
    push_neg at hbb
    rcases hc0.eq_or_lt with hc | hc
    · rcases hv0.eq_or_lt with hv | hv
      · linarith
      · have h2 := q2 (by linarith) hv
        linarith
    · have h3 := q3 hc hu
      rcases hv0.eq_or_lt with hv | hv
      · linarith
      · have h2 := q2 (by linarith) hv
        linarith
  rcases le_or_gt b (d / 2) with hbd | hbd'
  · -- sparse
    rcases hc0.eq_or_lt with hc | hc
    · rcases hv0.eq_or_lt with hv | hv
      · rcases hx0.eq_or_lt with hxx | hxx
        · linarith
        · have ht := sparseT hbd hu hxx
          linarith
      · have h2 := sparse2 hbd (by linarith) hv
        linarith
    · have h3 := sparse3 hbd hc hu
      rcases hv0.eq_or_lt with hv | hv
      · linarith
      · have h2 := sparse2 hbd (by linarith) hv
        linarith
  · -- dense
    have h1 := r1 hbd'
    have h2 := r2 hbd'
    have h3 := r3 hbd'
    rcases hc0.eq_or_lt with hc | hc
    · -- `c = 0`
      rcases hv0.eq_or_lt with hv | hv
      · -- `v = 0`
        have hxu : b + u + x ≤ 3 * d - 2 / 3 := by
          rcases hx0.eq_or_lt with hxx | hxx
          · linarith
          · have := r4 hbd' hu hxx
            linarith
        rcases hz0.eq_or_lt with hz | hz
        · -- `z = 0`
          linarith
        · rcases hβ0.eq_or_lt with hbe | hbe
          · -- `β = 0`
            have h7 := r7 hbd' hz
            linarith
          · have h7 := r7 hbd' hz
            have h8 := r8 hbd' hbe hz (lt_of_lt_of_le hz hzx)
            have hxu2 : (0:ℝ) < x ∨ x = 0 := by
              rcases hx0.eq_or_lt with hxx | hxx
              · exact Or.inr hxx.symm
              · exact Or.inl hxx
            rcases hxu2 with hxx | hxx
            · have h4 := r4 hbd' hu hxx
              linarith
            · linarith
      · -- `v > 0`
        have hzpos : 0 < z := lt_of_lt_of_le hv hvz
        have h7 := r7 hbd' hzpos
        have h9 := r9 hbd' (lt_of_lt_of_le hv (hvz.trans hzx)) hv
        have h6 := r6 hbd' (lt_of_lt_of_le hv (hvz.trans hzx)) hv
        linarith
    · -- `c > 0`
      have h5 := r5 hbd' hu hc
      have hxv : x + v ≤ (4 * d - 1) / 3 := by
        rcases hv0.eq_or_lt with hv | hv
        · rcases hx0.eq_or_lt with hxx | hxx
          · linarith
          · have h4 := r4 hbd' hu hxx
            linarith
        · have h6 := r6 hbd' (lt_of_lt_of_le hv (hvz.trans hzx)) hv
          linarith
      linarith

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.triple_arith
