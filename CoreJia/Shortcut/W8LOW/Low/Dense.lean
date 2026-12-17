module
public import Shortcut.W8LOW.Low.L2

@[expose] public section

-- Shortcut.W8LOW.Low.WCost
section
/-! # W8LOW: capped word cost on `Q/U` (dense zero class of prop:cj-lowcut)

`wcost y = inf ({1} ∪ {Σ β_{z_i} : z_i active, Σ z_i = y})`: the minimal word cost with letter costs the
births, capped at `1`.  It is `≥ 0`, `≤ 1`, `= 0` at `0`, `≤ β_y` on active classes and subadditive. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

/-- costs of words reaching `y` -/
def wset (Ω : Q → Set ℝ) (d : ℝ) (U : AddSubgroup Q) (y : Q ⧸ U) : Set ℝ :=
  insert 1 {s | ∃ l : List (Q ⧸ U), (∀ z ∈ l, Active Ω d U z) ∧ l.sum = y ∧ s = (l.map (birth Ω d U)).sum}

/-- the capped word cost -/
noncomputable def wcost (Ω : Q → Set ℝ) (d : ℝ) (U : AddSubgroup Q) (y : Q ⧸ U) : ℝ := sInf (wset Ω d U y)

variable {U : AddSubgroup Q}

theorem wset_nonneg (C : Clock Ω ν σ a d) {y : Q ⧸ U} {s : ℝ} (hs : s ∈ wset Ω d U y) : 0 ≤ s := by
  rcases hs with rfl | ⟨l, -, -, rfl⟩
  · norm_num
  · apply List.sum_nonneg
    intro x hx
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact C.ha.le.trans (le_birth C z)

theorem wset_bdd (C : Clock Ω ν σ a d) (y : Q ⧸ U) : BddBelow (wset Ω d U y) :=
  ⟨0, fun _ hs => wset_nonneg C hs⟩

theorem wcost_nonneg (C : Clock Ω ν σ a d) (y : Q ⧸ U) : 0 ≤ wcost Ω d U y :=
  le_csInf ⟨1, Set.mem_insert _ _⟩ fun _ hs => wset_nonneg C hs

theorem wcost_le (C : Clock Ω ν σ a d) {y : Q ⧸ U} {s : ℝ} (hs : s ∈ wset Ω d U y) : wcost Ω d U y ≤ s :=
  csInf_le (wset_bdd C y) hs

theorem wcost_le_one (C : Clock Ω ν σ a d) (y : Q ⧸ U) : wcost Ω d U y ≤ 1 :=
  wcost_le C (Set.mem_insert _ _)

theorem wcost_zero (C : Clock Ω ν σ a d) : wcost Ω d U 0 = 0 :=
  le_antisymm (wcost_le C (Set.mem_insert_of_mem _ ⟨[], by simp, by simp, by simp⟩)) (wcost_nonneg C 0)

theorem wcost_le_birth (C : Clock Ω ν σ a d) {y : Q ⧸ U} (hy : Active Ω d U y) :
    wcost Ω d U y ≤ birth Ω d U y :=
  wcost_le C (Set.mem_insert_of_mem _ ⟨[y], by simpa using hy, by simp, by simp⟩)

theorem wcost_add (C : Clock Ω ν σ a d) (y z : Q ⧸ U) :
    wcost Ω d U (y + z) ≤ wcost Ω d U y + wcost Ω d U z := by
  have key : ∀ s ∈ wset Ω d U y, ∀ t ∈ wset Ω d U z, wcost Ω d U (y + z) ≤ s + t := by
    intro s hs t ht
    have h1 := wcost_le_one C (y + z)
    have hs0 := wset_nonneg C hs
    have ht0 := wset_nonneg C ht
    rcases hs with rfl | ⟨l, hl, hly, rfl⟩
    · linarith
    rcases ht with rfl | ⟨m, hm, hmz, rfl⟩
    · linarith
    apply wcost_le C
    refine Set.mem_insert_of_mem _ ⟨l ++ m, ?_, by simp [hly, hmz], by simp⟩
    intro w hw
    rcases List.mem_append.1 hw with h | h
    exacts [hl w h, hm w h]
  have hy : ∀ s ∈ wset Ω d U y, wcost Ω d U (y + z) - wcost Ω d U z ≤ s := by
    intro s hs
    have : wcost Ω d U (y + z) - s ≤ wcost Ω d U z :=
      le_csInf ⟨1, Set.mem_insert _ _⟩ fun t ht => by have := key s hs t ht; linarith
    linarith
  have : wcost Ω d U (y + z) - wcost Ω d U z ≤ wcost Ω d U y := le_csInf ⟨1, Set.mem_insert _ _⟩ hy
  linarith

/-- lower bound for the capped cost: every word reaching `y` costs at least `c ≤ 1` -/
theorem le_wcost {y : Q ⧸ U} {c : ℝ} (hc : c ≤ 1)
    (h : ∀ l : List (Q ⧸ U), (∀ z ∈ l, Active Ω d U z) → l.sum = y → c ≤ (l.map (birth Ω d U)).sum) :
    c ≤ wcost Ω d U y := by
  apply le_csInf ⟨1, Set.mem_insert _ _⟩
  rintro s (rfl | ⟨l, hl, hly, rfl⟩)
  · exact hc
  · exact h l hl hly

/-- **target cost**: if the kernel labels contain `[T,∞)`, every word reaching `ν̄` costs `≥ 1 - T` -/
theorem wcost_target (C : Clock Ω ν σ a d) {T : ℝ} (hT : 0 ≤ T) (hcond : ∀ u ∈ U, Set.Ici T ⊆ Ω u) :
    1 - T ≤ wcost Ω d U (ν : Q ⧸ U) := by
  apply le_wcost (by linarith)
  intro l hl hsum
  by_contra hlt
  push Not at hlt
  set S := (l.map (birth Ω d U)).sum
  set ε := (1 - T - S) / (l.length + 1)
  have hL : (0 : ℝ) < l.length + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) hL
  have hεL : (l.length : ℝ) * ε < 1 - T - S := by
    have : ((l.length : ℝ) + 1) * ε = 1 - T - S := by simp only [ε]; field_simp
    nlinarith
  obtain ⟨g, e, he, hg, hel⟩ := list_point C hε l hl
  have hmem : ν - g ∈ U := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hg, hsum, sub_self]
  have h1 : 1 - e ∈ Ω (ν - g) := hcond _ hmem (by simp only [Set.mem_Ici]; linarith)
  have h2 := C.adm.additive _ _ _ _ he h1
  rw [show g + (ν - g) = ν by abel, show e + (1 - e) = 1 by ring] at h2
  exact C.adm.avoids h2

end Shortcut.W8LOW.Low
end

-- Shortcut.W8LOW.Low.Dense
section
/-! # W8LOW: the dense zero class of prop:cj-lowcut, class-level core

`dense_core`: kernel ray `[2E,∞)` (`E = d - φ_0`), the ray family `y ↦ [p̃(y)/P', ∞)` bounded by `J b` for all
`P' < P* = p̃(ν̄)`, `b < μ(Ω;d)`, `r d - J b ≤ 1/2`  ⇒  `False`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical Topology
open Finset MeasureTheory Filter Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {U : AddSubgroup Q}

/-- the ray-family sum at scale `P` -/
noncomputable def raySum (Ω : Q → Set ℝ) (d : ℝ) (U : AddSubgroup Q) (P : ℝ) : ℝ :=
  ∑ y : Q ⧸ U, max 0 (d - wcost Ω d U y / P)

theorem raySum_limit {P b : ℝ} (hP : 0 < P) (h : ∀ P', 0 < P' → P' < P → raySum Ω d U P' ≤ b) :
    raySum Ω d U P ≤ b := by
  have hc : ContinuousAt (fun P' : ℝ => raySum Ω d U P') P := by
    unfold raySum
    fun_prop (disch := exact hP.ne')
  have ht : Tendsto (fun P' : ℝ => raySum Ω d U P') (𝓝[<] P) (𝓝 (raySum Ω d U P)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hP] with P' hP'
  exact h P' hP'.1 hP'.2

theorem dense_core (C : Clock Ω ν σ a d) (hd1 : d ≤ 1)
    (hcond : ∀ u ∈ U, Set.Ici (2 * (d - phi Ω d U 0)) ⊆ Ω u) (hφ : d / 2 < phi Ω d U 0) {b : ℝ}
    (hray : ∀ P', 0 < P' → P' < wcost Ω d U (ν : Q ⧸ U) → raySum Ω d U P' ≤ U.index * b)
    (hb : b < prefixMass Ω d) (hr : (actSet Ω d U).card * d - U.index * b ≤ 1 / 2) : False := by
  have hd : 0 < d := C.ha.trans_le C.had
  set φ0 := phi Ω d U 0
  set E := d - φ0
  have hE0 : 0 ≤ E := by have := phi_le_d C (0 : Q ⧸ U); simp only [E]; linarith
  have hE : E < d / 2 := by simp only [E]; linarith
  set P := wcost Ω d U (ν : Q ⧸ U)
  have hPlb : 1 - 2 * E ≤ P := wcost_target C (by linarith) hcond
  have hP : 0 < P := by linarith
  have hlim := raySum_limit hP hray
  set B := actSet Ω d U
  have h0B : (0 : Q ⧸ U) ∈ B := mem_actSet.2 (zero_active C)
  set B' := B.erase 0
  set J : ℝ := (U.index : ℝ)
  have hJ : 0 < J := index_pos U
  -- `Jf = φ_0 + Σ_{B'} φ`
  have hJf : J * prefixMass Ω d = φ0 + ∑ y ∈ B', phi Ω d U y := by
    rw [pm_eq_sum U, ← Finset.add_sum_erase B _ h0B]
  -- ray sum lower bound
  have hray_lb : d + ∑ y ∈ B', (d - wcost Ω d U y / P) ≤ raySum Ω d U P := by
    unfold raySum
    have h1 : ∑ y ∈ B, max 0 (d - wcost Ω d U y / P) ≤ ∑ y : Q ⧸ U, max 0 (d - wcost Ω d U y / P) :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_left _ _
    rw [← Finset.add_sum_erase B _ h0B, wcost_zero C, zero_div, sub_zero, max_eq_right hd.le] at h1
    have h2 : ∑ y ∈ B', (d - wcost Ω d U y / P) ≤ ∑ y ∈ B', max 0 (d - wcost Ω d U y / P) :=
      Finset.sum_le_sum fun _ _ => le_max_right _ _
    linarith
  -- per-class bounds on `B'`
  set W := ∑ y ∈ B', wcost Ω d U y
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun y _ => wcost_nonneg C y
  have hφB : ∑ y ∈ B', phi Ω d U y ≤ ∑ y ∈ B', (d - wcost Ω d U y) := by
    apply Finset.sum_le_sum
    intro y hy
    have hyA : Active Ω d U y := mem_actSet.1 (Finset.mem_of_mem_erase hy)
    have := (rows_a3 C y).2
    have := wcost_le_birth C hyA
    linarith
  have hcardB' : (B'.card : ℝ) = B.card - 1 := by
    rw [Finset.card_erase_of_mem h0B]; push_cast [Finset.card_pos.2 ⟨0, h0B⟩]; ring
  have hsumd : ∑ y ∈ B', (d - wcost Ω d U y) = (B.card - 1) * d - W := by
    rw [Finset.sum_sub_distrib, sum_const, nsmul_eq_mul, hcardB']
  have hsumP : ∑ y ∈ B', (d - wcost Ω d U y / P) = (B.card - 1) * d - W / P := by
    rw [Finset.sum_sub_distrib, sum_const, nsmul_eq_mul, hcardB', ← Finset.sum_div]
  have hJb : J * b < J * prefixMass Ω d := mul_lt_mul_of_pos_left hb hJ
  -- `W ≤ r d - Jf - E < 1/2 - E`
  have hWub : W < 1 / 2 - E := by
    have := hφB; rw [hsumd] at this; simp only [E] at *; linarith
  -- `W / P ≤ W + E`
  have hkey : W / P ≤ W + E := by
    rw [div_le_iff₀ hP]
    rcases le_or_gt 1 P with h1 | h1
    · nlinarith
    · have hWP : W ≤ P / 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hWP (by linarith : (0 : ℝ) ≤ 1 - P)]
  rw [hsumP] at hray_lb
  rw [hsumd] at hφB
  simp only [E] at hkey
  linarith

end Shortcut.W8LOW.Low
end
