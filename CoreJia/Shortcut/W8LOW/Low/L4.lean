module
public import Shortcut.W8LOW.Low.ThreeQuot
public import Shortcut.W8LOW.Low.IndexRank
public import Shortcut.W8LOW.Low.BirthSum
public import Shortcut.W8LOW.Low.Growth

@[expose] public section


/-! # W8LOW: (L4) of prop:cj-lowcut (class level)

On the final quotient `Q/U` (`σ ∈ U`, `J = [Q:U]`), `B` = active classes (`r = |B|`), `T ⊇` half-full classes
(`t = |T|`), and `h` bounding `j - r mod j` for the stabiliser order `j` of any `X + Y ⊆ B`:
* `birth_lower`: `Σ_B β_y ≥ h·a + (r-h)d/2` (for `2a ≤ d`), from `B_s + B_{d-s} ⊆ B` (classrows (e)) and Kneser;
* `L4_bound`: `J·F(d) ≤ max((r+2t+h)/4, (3r+t)/8)·d`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Pointwise Classical

namespace Shortcut.W8LOW.Low

open Erdos361.Final Erdos361.W0Contract

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {U : AddSubgroup Q}

/-- the zero class is born at `a` -/
theorem birth_zero (C : Clock Ω ν σ a d) (hσU : σ ∈ U) : birth Ω d U 0 = a := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  refine le_antisymm ?_ (le_birth C 0)
  exact birth_le_of hd (by rw [mem_lab, QuotientAddGroup.eq_zero_iff]; exact hσU) C.root C.ha C.had

/-- the Kneser count of (L4): `|B_{<s}| + |B_{<d-s}| ≤ r + h` on `(a, d-a)` -/
theorem birth_count (C : Clock Ω ν σ a d) (hσU : σ ∈ U) {h : ℕ}
    (hh : ∀ X Y : Finset (Q ⧸ U), (0 : Q ⧸ U) ∈ X → (0 : Q ⧸ U) ∈ Y → X + Y ⊆ actSet Ω d U →
      (X + Y).addStab.card - (actSet Ω d U).card % (X + Y).addStab.card ≤ h)
    {s : ℝ} (hs1 : a < s) (hs2 : s < d - a) :
    ((actSet Ω d U).filter fun y => birth Ω d U y < s).card +
      ((actSet Ω d U).filter fun y => birth Ω d U y < d - s).card ≤ (actSet Ω d U).card + h := by
  set B := actSet Ω d U
  set X := B.filter fun y => birth Ω d U y < s
  set Y := B.filter fun y => birth Ω d U y < d - s
  have h0B : (0 : Q ⧸ U) ∈ B := mem_actSet.2 (zero_active C)
  have hb0 := birth_zero C hσU
  have hX0 : (0 : Q ⧸ U) ∈ X := Finset.mem_filter.2 ⟨h0B, by rw [hb0]; exact hs1⟩
  have hY0 : (0 : Q ⧸ U) ∈ Y := Finset.mem_filter.2 ⟨h0B, by rw [hb0]; linarith⟩
  have hX : X.Nonempty := ⟨0, hX0⟩
  have hY : Y.Nonempty := ⟨0, hY0⟩
  have hXY : X + Y ⊆ B := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 hz
    have hx' := (Finset.mem_filter.1 hx).2
    have hy' := (Finset.mem_filter.1 hy).2
    by_contra hn
    have := rows_e C x y (fun hact => hn (mem_actSet.2 hact))
    linarith
  have hk := kneser_step hX hY hXY
  have hj := hh X Y hX0 hY0 hXY
  have hj1 : 1 ≤ (X + Y).addStab.card := Finset.card_pos.2 (hX.add hY).addStab
  have := Nat.mod_lt B.card (show 0 < (X + Y).addStab.card by omega)
  have := Nat.mod_le B.card (X + Y).addStab.card
  omega

/-- **(L4), birth part**: `Σ_B β ≥ h·a + (r-h)d/2` -/
theorem birth_lower (C : Clock Ω ν σ a d) (hσU : σ ∈ U) (h2a : 2 * a ≤ d) {h : ℕ}
    (hh : ∀ X Y : Finset (Q ⧸ U), (0 : Q ⧸ U) ∈ X → (0 : Q ⧸ U) ∈ Y → X + Y ⊆ actSet Ω d U →
      (X + Y).addStab.card - (actSet Ω d U).card % (X + Y).addStab.card ≤ h) :
    h * a + (((actSet Ω d U).card : ℝ) - h) * d / 2 ≤ ∑ y ∈ actSet Ω d U, birth Ω d U y := by
  have hβa : ∀ y ∈ actSet Ω d U, a ≤ birth Ω d U y := fun y _ => le_birth C y
  rcases le_or_gt h (actSet Ω d U).card with hhr | hhr
  · exact birth_sum _ _ hhr hβa (fun t ht1 ht2 => birth_count C hσU hh ht1 ht2)
  · -- `h > r`: `h a + (r-h) d/2 ≤ r a ≤ Σ β`
    have h1 : ((actSet Ω d U).card : ℝ) * a ≤ ∑ y ∈ actSet Ω d U, birth Ω d U y := by
      calc ((actSet Ω d U).card : ℝ) * a = ∑ _y ∈ actSet Ω d U, a := by simp
        _ ≤ _ := Finset.sum_le_sum hβa
    have h2 : ((actSet Ω d U).card : ℝ) < h := by exact_mod_cast hhr
    nlinarith

/-- **(L4)**: `J·F(d) ≤ max((r+2t+h)/4, (3r+t)/8)·d` -/
theorem L4_bound (C : Clock Ω ν σ a d) (hσU : σ ∈ U) (T : Finset (Q ⧸ U))
    (hhalf : ∀ y, HalfFull Ω a d U y → y ∈ T) {h : ℕ}
    (hh : ∀ X Y : Finset (Q ⧸ U), (0 : Q ⧸ U) ∈ X → (0 : Q ⧸ U) ∈ Y → X + Y ⊆ actSet Ω d U →
      (X + Y).addStab.card - (actSet Ω d U).card % (X + Y).addStab.card ≤ h) :
    (U.index : ℝ) * prefixMass Ω d ≤
      max ((((actSet Ω d U).card : ℝ) + 2 * T.card + h) / 4) ((3 * ((actSet Ω d U).card : ℝ) + T.card) / 8) * d := by
  have hd : 0 < d := C.ha.trans_le C.had
  set B := actSet Ω d U
  set S := B.filter fun y => HalfFull Ω a d U y
  have hST : S ⊆ T := fun y hy => hhalf y (Finset.mem_filter.1 hy).2
  have hsT : (S.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card hST
  have hSB : S.card ≤ B.card := Finset.card_filter_le _ _
  have hcount : (B.filter fun y => ¬ HalfFull Ω a d U y).card + S.card = B.card := by
    rw [add_comm]; convert Finset.card_filter_add_card_filter_not (s := B) (fun y => HalfFull Ω a d U y)
  -- the score on the active classes
  have hsum : (U.index : ℝ) * prefixMass Ω d = ∑ y ∈ B, phi Ω d U y := by
    rw [← sum_sc_eq U d, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    · rfl
    · intro y _ hy
      simp only [phi, sc_inactive (fun h => hy (mem_actSet.2 h)), mul_zero]
  rw [hsum]
  have hβa : ∀ y, a ≤ birth Ω d U y := fun y => le_birth C y
  have hβd : ∀ y, birth Ω d U y ≤ d := fun y => birth_le hd.le y
  -- per-class bound
  have hpc : ∀ y ∈ B, phi Ω d U y ≤ (d - birth Ω d U y) / 2 +
      (if HalfFull Ω a d U y then (d - birth Ω d U y) / 2 else a / 4) := by
    intro y _
    by_cases hy : HalfFull Ω a d U y
    · rw [if_pos hy]
      have := area_birth (Ω := Ω) (H := U) hd.le y le_rfl
      rw [max_eq_right (by linarith [hβd y])] at this
      simp only [phi]; linarith
    · rw [if_neg hy]
      have := rows_c (H := U) C y
      rw [half_eq_of_not C hy] at this
      linarith
  have hsplit : ∑ y ∈ B, (if HalfFull Ω a d U y then (d - birth Ω d U y) / 2 else a / 4) ≤
      S.card * (d - a) / 2 + ((B.card : ℝ) - S.card) * (a / 4) := by
    rw [Finset.sum_ite]
    have h1 : ∑ y ∈ S, (d - birth Ω d U y) / 2 ≤ S.card * (d - a) / 2 := by
      calc ∑ y ∈ S, (d - birth Ω d U y) / 2 ≤ ∑ _y ∈ S, (d - a) / 2 :=
            Finset.sum_le_sum fun y _ => by linarith [hβa y]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ∑ _y ∈ B.filter (fun y => ¬ HalfFull Ω a d U y), a / 4 = ((B.card : ℝ) - S.card) * (a / 4) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have e : ((B.filter fun y => ¬ HalfFull Ω a d U y).card : ℝ) = B.card - S.card := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast hcount
      rw [e]
    linarith
  have htot : ∑ y ∈ B, phi Ω d U y ≤
      ((B.card : ℝ) * d - ∑ y ∈ B, birth Ω d U y) / 2 + S.card * (d - a) / 2 + ((B.card : ℝ) - S.card) * (a / 4) := by
    have := Finset.sum_le_sum hpc
    rw [Finset.sum_add_distrib] at this
    have e : ∑ y ∈ B, (d - birth Ω d U y) / 2 = ((B.card : ℝ) * d - ∑ y ∈ B, birth Ω d U y) / 2 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  set r : ℝ := (B.card : ℝ)
  set t : ℝ := (T.card : ℝ)
  set s' : ℝ := (S.card : ℝ)
  have hsr : s' ≤ r := by simp only [s', r]; exact_mod_cast hSB
  rcases le_or_gt (2 * a) d with h2a | h2a
  · have hbl := birth_lower C hσU h2a hh
    set sb := ∑ y ∈ B, birth Ω d U y
    -- `Jf ≤ d(r+h+2t)/4 + a(r-3t-2h)/4`
    have hcoef : 0 ≤ d / 2 - 3 * a / 4 := by linarith
    have hst : s' * (d / 2 - 3 * a / 4) ≤ t * (d / 2 - 3 * a / 4) := mul_le_mul_of_nonneg_right hsT hcoef
    have hR : ∑ y ∈ B, phi Ω d U y ≤ d * (r + h + 2 * t) / 4 + a * (r - 3 * t - 2 * h) / 4 := by
      nlinarith
    rcases le_total (r - 3 * t - 2 * h) 0 with hc | hc
    · have : a * (r - 3 * t - 2 * h) / 4 ≤ 0 := by nlinarith [C.ha]
      have hm := le_max_left ((r + 2 * t + h) / 4) ((3 * r + t) / 8)
      nlinarith
    · have : a * (r - 3 * t - 2 * h) ≤ d / 2 * (r - 3 * t - 2 * h) := mul_le_mul_of_nonneg_right (by linarith) hc
      have hm := le_max_right ((r + 2 * t + h) / 4) ((3 * r + t) / 8)
      nlinarith
  · -- `x > 1/2`
    have hpc2 : ∀ y ∈ B, phi Ω d U y ≤ (if HalfFull Ω a d U y then d / 2 else 3 * d / 8) := by
      intro y _
      by_cases hy : HalfFull Ω a d U y
      · rw [if_pos hy]
        have := area_birth (Ω := Ω) (H := U) hd.le y le_rfl
        rw [max_eq_right (by linarith [hβd y])] at this
        simp only [phi]; linarith [hβa y]
      · rw [if_neg hy]
        have := (rows_d C hσU y hy).1
        linarith
    have := Finset.sum_le_sum hpc2
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at this
    have e : ((B.filter fun y => ¬ HalfFull Ω a d U y).card : ℝ) = r - s' := by
      rw [eq_sub_iff_add_eq]
      simp only [s', r]; exact_mod_cast hcount
    rw [e] at this
    have hm := le_max_right ((r + 2 * t + h) / 4) ((3 * r + t) / 8)
    nlinarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.L4_bound
