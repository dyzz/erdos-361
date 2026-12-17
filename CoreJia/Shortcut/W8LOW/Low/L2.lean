module
public import Shortcut.W8LOW.Low.SubClass
public import Shortcut.W8LOW.Low.IndexRank

@[expose] public section


/-! # W8LOW: (L2) of prop:cj-lowcut, `J f ≤ (r+e) d / 2` (class level)

`J = [Q:U]`, `r = |actSet U|`, `J f = J · μ(Ω;d)`, `e = 1` iff the zero `U`-class is half-full with `φ_0 > d/2`.
* `L2a`: no half-full `U`-class;
* `L2b`: `U` minimal (no half-full class in a ν-avoiding σ-subgroup of smaller index containing `U`);
* `L2c`: `H ≤ U`, `H` minimal, zero `H`-class not half-full (case `U ⊋ H`, `γ = 0`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

theorem phi_le_d (C : Clock Ω ν σ a d) {H : AddSubgroup Q} (y : Q ⧸ H) : phi Ω d H y ≤ d := by
  have h1 := rows_c C y
  have h2 := le_birth C y (H := H)
  have h3 := birth_le_half C y (H := H)
  have := C.ha
  linarith

theorem pm_eq_sum (U : AddSubgroup Q) :
    (U.index : ℝ) * prefixMass Ω d = ∑ y ∈ actSet Ω d U, phi Ω d U y := by
  rw [← sum_sc_eq U d, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun y => Active Ω d U y)]
  have : ∑ y ∈ univ.filter (fun y => ¬ Active Ω d U y), (U.index : ℝ) * sc Ω U y d = 0 :=
    Finset.sum_eq_zero fun y hy => by rw [sc_inactive (mem_filter.1 hy).2, mul_zero]
  rw [this, add_zero]
  apply Finset.sum_congr
  · ext y; simp [mem_actSet]
  · intro y _; rfl

/-- **(L2), no half-full class** -/
theorem L2a (C : Clock Ω ν σ a d) {U : AddSubgroup Q} (hσU : σ ∈ U) (hno : ∀ c, ¬ HalfFull Ω a d U c) :
    (U.index : ℝ) * prefixMass Ω d ≤ (actSet Ω d U).card * d / 2 := by
  rw [pm_eq_sum U]
  have : ∀ y ∈ actSet Ω d U, phi Ω d U y ≤ d / 2 := fun y _ => by
    have := (rows_d C hσU y (hno y)).1; have := C.ha; linarith
  have := Finset.sum_le_sum this
  simp only [sum_const, nsmul_eq_mul] at this
  linarith

/-- the dense indicator `e` -/
noncomputable def eD (Ω : Q → Set ℝ) (a d : ℝ) (U : AddSubgroup Q) : ℕ :=
  if HalfFull Ω a d U 0 ∧ d / 2 < phi Ω d U 0 then 1 else 0

theorem phi0_le (C : Clock Ω ν σ a d) {U : AddSubgroup Q} (hσU : σ ∈ U) :
    phi Ω d U 0 ≤ d / 2 + eD Ω a d U * (d / 2) := by
  unfold eD
  split_ifs with h
  · have := phi_le_d C (0 : Q ⧸ U); push_cast; linarith
  · push_cast
    by_cases hz : HalfFull Ω a d U 0
    · have : ¬ d / 2 < phi Ω d U 0 := fun h' => h ⟨hz, h'⟩
      linarith
    · have := (rows_d C hσU 0 hz).1; have := C.ha; linarith

/-- **(L2), minimal `U`** (lem:cj-d23-indexrank) -/
theorem L2b (C : Clock Ω ν σ a d) {U : AddSubgroup Q} (hσU : σ ∈ U) (h3 : 3 * d ≤ 1 + 2 * a)
    (hmin : ∀ K : AddSubgroup Q, U ≤ K → ν ∉ K → K.index < U.index → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k) :
    (U.index : ℝ) * prefixMass Ω d ≤ ((actSet Ω d U).card + eD Ω a d U) * d / 2 := by
  have h := (indexrank C hσU h3 hmin).1
  rw [sum_sc_eq] at h
  have h0 := phi0_le C hσU
  unfold phi at h0
  have := C.ha
  have hd : 0 < d := C.ha.trans_le C.had
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (eD Ω a d U)) hd.le
  refine h.trans (max_le ?_ ?_) <;> nlinarith

/-- `|P| · [Q:U] ≤ |B| · [Q:H]` for `H ≤ U` -/
theorem act_card_index {H U : AddSubgroup Q} (hHU : H ≤ U) (hΩ : TargetAdmissible Ω ν) :
    ((actSet Ω d H).card : ℝ) * U.index ≤ (actSet Ω d U).card * H.index := by
  rw [actSet_eq_cls hΩ, actSet_eq_cls hΩ]
  -- every active `H`-class lies in `subs H U c` for an active `U`-class `c`
  have hsub : cls Ω d H ⊆ (cls Ω d U).biUnion (subs H U) := by
    intro y hy
    obtain ⟨g, hg, rfl⟩ := mem_img.1 hy
    exact mem_biUnion.2 ⟨g, mem_img.2 ⟨g, hg, rfl⟩, mem_image.2 ⟨g, mem_lab.2 rfl, rfl⟩⟩
  have hc1 : ((cls Ω d H).card : ℝ) ≤ ∑ c ∈ cls Ω d U, ((subs H U c).card : ℝ) := by
    have := (card_le_card hsub).trans card_biUnion_le
    exact_mod_cast this
  -- `|subs c| · |H| = |U|`
  have hsubs : ∀ c : Q ⧸ U, ((subs H U c).card : ℝ) * U.index = H.index := by
    intro c
    have hf := sum_lab_fiber hHU c (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at hf
    have hconst : ∀ y ∈ subs H U c, ((lab H y).card : ℝ) = Nat.card H := fun y _ => by
      rw [card_lab]
    rw [Finset.sum_congr rfl hconst, sum_const, nsmul_eq_mul, card_lab] at hf
    have e1 := (AddSubgroup.index_mul_card H)
    have e2 := (AddSubgroup.index_mul_card U)
    have hH : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
    have e : (H.index : ℝ) * Nat.card H = U.index * Nat.card U := by exact_mod_cast e1.trans e2.symm
    have hf' : (Nat.card U : ℝ) = (subs H U c).card * Nat.card H := hf
    rw [hf'] at e
    have e' : (H.index : ℝ) * Nat.card H = (U.index * (subs H U c).card) * Nat.card H := by
      rw [e]; ring
    have := mul_right_cancel₀ hH.ne' e'
    linarith
  calc ((cls Ω d H).card : ℝ) * U.index ≤ (∑ c ∈ cls Ω d U, ((subs H U c).card : ℝ)) * U.index :=
        mul_le_mul_of_nonneg_right hc1 (index_pos U).le
    _ = (cls Ω d U).card * H.index := by
        rw [Finset.sum_mul, Finset.sum_congr rfl fun c _ => hsubs c, sum_const, nsmul_eq_mul]

/-- **(L2), case `U ⊋ H`, `γ = 0`** -/
theorem L2c (C : Clock Ω ν σ a d) {H U : AddSubgroup Q} (hσH : σ ∈ H) (hHU : H ≤ U) (h3 : 3 * d ≤ 1 + 2 * a)
    (hmin : ∀ K : AddSubgroup Q, H ≤ K → ν ∉ K → K.index < H.index → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k)
    (h0 : ¬ HalfFull Ω a d H 0) :
    (U.index : ℝ) * prefixMass Ω d ≤ (actSet Ω d U).card * d / 2 := by
  have h := (indexrank C hσH h3 hmin).1
  rw [sum_sc_eq] at h
  have hz := (rows_d C hσH 0 h0).1
  unfold phi at hz
  have := C.ha
  have hH : (H.index : ℝ) * prefixMass Ω d ≤ (actSet Ω d H).card * d / 2 :=
    h.trans (max_le (by nlinarith) (by nlinarith))
  have hc := act_card_index (d := d) hHU C.adm
  have hIH := index_pos H
  have hIU := index_pos U
  have hd : 0 < d := C.ha.trans_le C.had
  -- multiply by `[Q:U] / [Q:H]`
  have : (U.index : ℝ) * prefixMass Ω d * H.index ≤ (actSet Ω d U).card * d / 2 * H.index := by
    calc (U.index : ℝ) * prefixMass Ω d * H.index = U.index * (H.index * prefixMass Ω d) := by ring
      _ ≤ U.index * ((actSet Ω d H).card * d / 2) := mul_le_mul_of_nonneg_left hH hIU.le
      _ = ((actSet Ω d H).card * U.index) * (d / 2) := by ring
      _ ≤ ((actSet Ω d U).card * H.index) * (d / 2) := mul_le_mul_of_nonneg_right hc (by linarith)
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hIH

end Shortcut.W8LOW.Low
