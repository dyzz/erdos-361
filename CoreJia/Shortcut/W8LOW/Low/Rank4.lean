module
public import Shortcut.W8LOW.Low.Rank4Comb
public import Shortcut.W8LOW.Low.L4
public import Shortcut.W8LOW.Low.L2

@[expose] public section


/-! # W8LOW: the rank-four/six case of prop:cj-lowcut (class level)

`rank_four`: rows `(n, J, r) ∈ r4list` (`(6,16,4)`, `(6,24,6)`, `(7,18,4)`, `(8,20,4)`, `(8,21,4)`), `|T| = 1`,
`γ ∉ 2T + (n-2)B`, trivial stabiliser, `γ`-avoiding index `≥ n+2`, `e = 0` if `J = 16`, `f > d/(n+3)`: contradiction.
(L4) with `h ≤ h₀ - 1` already contradicts `f > d/(n+3)`; otherwise the (L4) stabiliser feeds `rank4_comb`,
which leaves `J = 16`, `B = {0,p,u,v}`, `u, v ∉ T`, `u+p, v+p` inactive, and then
`J f ≤ φ₀ + φ_p + φ_u + φ_v ≤ 7d/4 < 16d/9`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Set Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

theorem rank_four (C : Clock Ω ν σ a d) {U : AddSubgroup Q} (hσU : σ ∈ U) [IsAddCyclic (Q ⧸ U)]
    {n : ℕ} (hrow : (n, U.index, (actSet Ω d U).card) ∈ r4list)
    (T : Finset (Q ⧸ U)) (hTB : T ⊆ actSet Ω d U) (hT1 : T.card = 1)
    (hhalf : ∀ c, HalfFull Ω a d U c → c ∈ T)
    (hγ : (ν : Q ⧸ U) ∉ 2 • T + (n - 2) • actSet Ω d U)
    (hst : (2 • T + (n - 2) • actSet Ω d U).addStab = {0})
    (hidx : ∀ S : AddSubgroup (Q ⧸ U), (ν : Q ⧸ U) ∉ S → n + 2 ≤ S.index)
    (he0 : U.index = 16 → ¬ (HalfFull Ω a d U 0 ∧ d / 2 < phi Ω d U 0))
    (hf : (U.index : ℝ) * d / (n + 3) < U.index * prefixMass Ω d) : False := by
  have hd : 0 < d := C.ha.trans_le C.had
  have ha := C.ha
  set B := actSet Ω d U with hBdef
  have hJc : Fintype.card (Q ⧸ U) = U.index := by
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  have h0B : (0 : Q ⧸ U) ∈ B := mem_actSet.2 (zero_active C)
  -- (L4) with `h = h₀ - 1`
  by_cases hh : ∀ X Y : Finset (Q ⧸ U), (0 : Q ⧸ U) ∈ X → (0 : Q ⧸ U) ∈ Y → X + Y ⊆ B →
      (X + Y).addStab.card - B.card % (X + Y).addStab.card ≤ (if U.index = 24 then 3 else 2) - 1
  · have hL4 := L4_bound C hσU T hhalf hh
    rw [hT1] at hL4
    simp only [r4list, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hrow
    have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    rcases hrow with ⟨hn, hJ, hr⟩ | ⟨hn, hJ, hr⟩ | ⟨hn, hJ, hr⟩ | ⟨hn, hJ, hr⟩ | ⟨hn, hJ, hr⟩ <;>
    · rw [hJ] at hL4 hf; rw [hr] at hL4; rw [hn] at hf
      norm_num at hL4 hf
      linarith
  push Not at hh
  obtain ⟨X, Y, hX0, hY0, hXY, hj⟩ := hh
  have hW0 : (0 : Q ⧸ U) ∈ X + Y := Finset.mem_add.2 ⟨0, hX0, 0, hY0, add_zero 0⟩
  have hj' : (if Fintype.card (Q ⧸ U) = 24 then 3 else 2) ≤
      (X + Y).addStab.card - B.card % (X + Y).addStab.card := by
    rw [hJc]; split_ifs at hj ⊢ <;> omega
  rw [← hJc] at hrow
  obtain ⟨hn6, hc16, p, u, v, hB, hp0, hu0, hv0, huv, hup, hvp, hTp, hup', hvp'⟩ :=
    rank4_comb' hrow h0B hTB hT1 hγ hst hidx hW0 hXY hj'
  subst hn6
  have hJ16 : U.index = 16 := by rw [← hJc]; exact hc16
  -- the score
  have hsum : (U.index : ℝ) * prefixMass Ω d = phi Ω d U 0 + phi Ω d U p + phi Ω d U u + phi Ω d U v := by
    rw [pm_eq_sum U, ← hBdef, hB, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair huv]
    · ring
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hup.symm, hvp.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hp0.symm, hu0.symm, hv0.symm⟩
  have hβ0 := birth_zero C hσU
  have hφ0 : phi Ω d U 0 ≤ d / 2 := by
    by_cases hz : HalfFull Ω a d U 0
    · by_contra h; exact he0 hJ16 ⟨hz, lt_of_not_ge h⟩
    · have := (rows_d C hσU 0 hz).1; linarith
  have hφ0' : phi Ω d U 0 ≤ d - a := by have := (rows_a3 C (0 : Q ⧸ U) (H := U)).2; linarith
  have hφp : phi Ω d U p ≤ d - birth Ω d U p := (rows_a3 C p).2
  have hβp := le_birth C p (H := U)
  have hnh : ∀ w : Q ⧸ U, w ≠ 0 → w ≠ p → w + p ∉ B → phi Ω d U w ≤ (d - birth Ω d U w) / 2 + a / 4 ∧
      d ≤ birth Ω d U w + birth Ω d U p ∧ a ≤ birth Ω d U w := by
    intro w hw0 hwp hwB
    have hwT : w ∉ T := by
      intro h; have := hTp h
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      · exact hw0 h
      · exact hwp h
    exact ⟨phi_nonhalf C (fun h => hwT (hhalf w h)), rows_e C w p (fun h => hwB (mem_actSet.2 h)),
      le_birth C w⟩
  obtain ⟨hu1, hu2, hu3⟩ := hnh u hu0 hup hup'
  obtain ⟨hv1, hv2, hv3⟩ := hnh v hv0 hvp hvp'
  have hbound : (U.index : ℝ) * prefixMass Ω d ≤ 7 * d / 4 := by
    rw [hsum]
    rcases le_or_gt (2 * a) d with h2a | h2a
    · linarith
    · linarith
  rw [hJ16] at hf hbound
  norm_num at hf hbound
  linarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.rank_four
