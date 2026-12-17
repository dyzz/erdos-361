module
public import Shortcut.W8LOW.Low.L2
public import Shortcut.W8LOW.Low.Threshold
public import Shortcut.W8LOW.Low.Growth

@[expose] public section


/-! # W8LOW: the final quotient of prop:cj-lowcut, case A (class level)

`select_A`: `H` a half-full σ-subgroup avoiding `ν` of minimal index, `n d ≤ 1`.  With
`U = Stab(2Z̃ + (n-2)A(d) + H)`, `T = Z̃ mod U`, `B = A(d) mod U = actSet U`:
`H ≤ U`, `T ⊆ B` nonempty, half-full `U`-classes lie in `T`, (L1) `γ ∉ 2T + (n-2)B`, `Stab = 0`,
`(n-2)(r-1) + 2t ≤ J`, (L2) `J F(d) ≤ (r + e) d/2` with `e = eD U`, and `e = 1 ⇒ U = H`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

theorem halfL_active (C : Clock Ω ν σ a d) {H U : AddSubgroup Q} (hσH : σ ∈ H) (hHU : H ≤ U) {g : Q}
    (hg : g ∈ halfL Ω a d H) : (g : Q ⧸ U) ∈ actSet Ω d U := by
  have hh : HalfFull Ω a d H (g : Q ⧸ H) := (Finset.mem_filter.1 hg).2
  have hocc := (occ_gt_half_iff C hσH _).2 hh
  obtain ⟨g', hg', e, he, hed⟩ := active_of_occ_pos C (by linarith : (0 : ℝ) < occ Ω a d H (g : Q ⧸ H))
  rw [mem_actSet]
  refine ⟨g', ?_, e, he, hed⟩
  rw [mem_lab] at hg' ⊢
  rw [QuotientAddGroup.eq] at hg' ⊢
  exact hHU hg'

theorem select_A (C : Clock Ω ν σ a d) {n : ℕ} (hn : 3 ≤ n) (hnd : (n : ℝ) * d ≤ 1)
    {H : AddSubgroup Q} (hσH : σ ∈ H) (hy : ∃ y, HalfFull Ω a d H y)
    (hmin : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < H.index → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k) :
    ∃ U : AddSubgroup Q, ∃ T : Finset (Q ⧸ U), H ≤ U ∧ T ⊆ actSet Ω d U ∧ T.Nonempty ∧
      (∀ c, HalfFull Ω a d U c → c ∈ T) ∧
      (ν : Q ⧸ U) ∉ 2 • T + (n - 2) • actSet Ω d U ∧
      (2 • T + (n - 2) • actSet Ω d U).addStab = {0} ∧
      (n - 2) * ((actSet Ω d U).card - 1) + 2 * T.card ≤ U.index ∧
      (U.index : ℝ) * prefixMass Ω d ≤ ((actSet Ω d U).card + eD Ω a d U) * d / 2 ∧
      (eD Ω a d U = 1 → U = H) := by
  have hd : 0 < d := C.ha.trans_le C.had
  have h3 : 3 * d ≤ 1 + 2 * a := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [C.ha]
  have hkd : (((n - 2 : ℕ) : ℝ) + 2) * d ≤ 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hν := avoid_half C hσH hkd
  obtain ⟨y, hyh⟩ := hy
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hZ : (halfL Ω a d H).Nonempty := ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hyh⟩⟩
  have hA : (At Ω d).Nonempty := ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, a, C.root, C.ha.le, C.had⟩⟩
  obtain ⟨hHU, hγ, hst, hL1⟩ := select_L1 hZ hA hν
  set U := stabQ (selS Ω d H (halfL Ω a d H) (n - 2)) with hUdef
  have hB : img (At Ω d) U = actSet Ω d U := (actSet_eq_cls C.adm U d).symm
  rw [hB] at hγ hst hL1
  set T := img (halfL Ω a d H) U
  have hσU : σ ∈ U := hHU hσH
  have hTB : T ⊆ actSet Ω d U := by
    intro c hc
    obtain ⟨g, hg, rfl⟩ := mem_img.1 hc
    exact halfL_active C hσH hHU hg
  have h0B : (0 : Q ⧸ U) ∈ actSet Ω d U := mem_actSet.2 (zero_active C)
  have hhalf : ∀ c, HalfFull Ω a d U c → c ∈ T := fun c hc => halfFull_mem_T hHU hc
  -- `0 ∈ T ⇒ γ ≠ 0`
  have hT0 : (0 : Q ⧸ U) ∈ T → (ν : Q ⧸ U) ≠ 0 := by
    intro h0 hg; apply hγ; rw [hg]
    refine Finset.mem_add.2 ⟨0, ?_, 0, zero_mem_nsmul' h0B _, add_zero 0⟩
    rw [two_nsmul]; exact Finset.mem_add.2 ⟨0, h0, 0, h0, add_zero 0⟩
  -- `U ≠ H`, `γ ≠ 0` ⇒ no half-full `U`-class
  have hnoU : U ≠ H → (ν : Q ⧸ U) ≠ 0 → ∀ c, ¬ HalfFull Ω a d U c := by
    intro hne hg0 c hc
    have hνU : ν ∉ U := fun h => hg0 ((QuotientAddGroup.eq_zero_iff ν).2 h)
    have hlt : H < U := lt_of_le_of_ne hHU (Ne.symm hne)
    exact hmin U hσU hνU (AddSubgroup.index_strictAnti hlt) c hc
  have he1 : eD Ω a d U = 1 → U = H := by
    intro he
    unfold eD at he
    split_ifs at he with h
    by_contra hne
    exact hnoU hne (hT0 (hhalf 0 h.1)) 0 h.1
  refine ⟨U, T, hHU, hTB, hZ.image _, hhalf, hγ, hst, hL1, ?_, he1⟩
  have hr : ((actSet Ω d U).card : ℝ) * d / 2 ≤ ((actSet Ω d U).card + eD Ω a d U) * d / 2 := by
    have : (0 : ℝ) ≤ eD Ω a d U := Nat.cast_nonneg _
    nlinarith
  by_cases hUH : U = H
  · -- `U = H`: indexrank
    refine L2b C hσU h3 fun K hUK hνK hKI k => hmin K (hUK hσU) hνK (hUH ▸ hKI) k
  by_cases hg0 : (ν : Q ⧸ U) = 0
  · -- `γ = 0`: the zero `H`-class is not half-full
    have h0 : ¬ HalfFull Ω a d H 0 := by
      intro h; apply hT0 _ hg0
      exact mem_img.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h⟩, by simp⟩
    exact (L2c C hσH hHU h3 (fun K hHK => hmin K (hHK hσH)) h0).trans hr
  · exact (L2a C hσU (hnoU hUH hg0)).trans hr

/-- **case B** of the selection: no half-full σ-subgroup avoids `ν`; `U = Stab((n-2)A(d) + ⟨σ⟩)`, `T = {0}` -/
theorem select_B (C : Clock Ω ν σ a d) {n : ℕ} (hn : 3 ≤ n)
    (hno : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k)
    (hfam : FamAvoid Ω σ ν (n - 2) d) :
    ∃ U : AddSubgroup Q, ∃ T : Finset (Q ⧸ U), σ ∈ U ∧ T ⊆ actSet Ω d U ∧ T.Nonempty ∧
      (∀ c, HalfFull Ω a d U c → c ∈ T) ∧
      (ν : Q ⧸ U) ∉ 2 • T + (n - 2) • actSet Ω d U ∧
      (2 • T + (n - 2) • actSet Ω d U).addStab = {0} ∧
      (n - 2) * ((actSet Ω d U).card - 1) + 2 * T.card ≤ U.index ∧
      (U.index : ℝ) * prefixMass Ω d ≤ ((actSet Ω d U).card + eD Ω a d U) * d / 2 := by
  have hν := avoid_fam hfam
  have hZ : ({0} : Finset Q).Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hA : (At Ω d).Nonempty := ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, a, C.root, C.ha.le, C.had⟩⟩
  obtain ⟨hHU, hγ, hst, hL1⟩ := select_L1 hZ hA hν
  set U := stabQ (selS Ω d (AddSubgroup.zmultiples σ) {0} (n - 2)) with hUdef
  have hB : img (At Ω d) U = actSet Ω d U := (actSet_eq_cls C.adm U d).symm
  rw [hB] at hγ hst hL1
  have hσU : σ ∈ U := hHU (AddSubgroup.mem_zmultiples σ)
  have h0B : (0 : Q ⧸ U) ∈ actSet Ω d U := mem_actSet.2 (zero_active C)
  have hT : img ({0} : Finset Q) U = {0} := by ext y; simp [img]
  rw [hT] at hγ hst hL1
  -- `γ ≠ 0`, hence no half-full `U`-class
  have hg0 : (ν : Q ⧸ U) ≠ 0 := by
    intro hg; apply hγ; rw [hg]
    refine Finset.mem_add.2 ⟨0, ?_, 0, zero_mem_nsmul' h0B _, add_zero 0⟩
    rw [two_nsmul]; exact Finset.mem_add.2 ⟨0, Finset.mem_singleton_self 0, 0, Finset.mem_singleton_self 0, add_zero 0⟩
  have hνU : ν ∉ U := fun h => hg0 ((QuotientAddGroup.eq_zero_iff ν).2 h)
  have hnoU := hno U hσU hνU
  refine ⟨U, {0}, hσU, Finset.singleton_subset_iff.2 h0B, ⟨0, Finset.mem_singleton_self 0⟩,
    fun c hc => absurd hc (hnoU c), hγ, hst, hL1, ?_⟩
  have h := L2a C hσU hnoU
  have : (0 : ℝ) ≤ eD Ω a d U := Nat.cast_nonneg _
  have hd : 0 < d := C.ha.trans_le C.had
  nlinarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.select_A
#print axioms Shortcut.W8LOW.Low.select_B
