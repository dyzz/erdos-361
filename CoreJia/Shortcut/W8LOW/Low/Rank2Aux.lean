module
public import Shortcut.W8LOW.Low.L2
public import Shortcut.W8LOW.Low.SubClass
public import Shortcut.W8LOW.Low.RowsH
public import Shortcut.W8LOW.Low.IndicesGroup

@[expose] public section

-- Shortcut.W8LOW.Low.EarlyHalf
section
/-! # W8LOW: early labels of a dense class (rank-two case of prop:cj-lowcut)

* `early_half`: if `φ_y > d - (β_y + τ)/2` (`β_y ≤ τ ≤ d`), more than half of the labels of `y` have a point `≤ τ`;
* `early_pair`: then every label of the class `2y` is a sum of two such early labels (pigeonhole). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Set Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {U : AddSubgroup Q}

theorem vol_le_of_lb (g : Q) {v b : ℝ} (hb : ∀ x ∈ Ω g, 0 < x → x ≤ v → b ≤ x) :
    (volume (Ω g ∩ Icc 0 v)).toReal ≤ max 0 (v - b) := by
  have hsub : Ω g ∩ Icc 0 v ⊆ {0} ∪ Icc b v := by
    rintro x ⟨hx, h0, hv⟩
    rcases h0.lt_or_eq with h | h
    · exact Or.inr ⟨hb x hx h hv, hv⟩
    · exact Or.inl h.symm
  have h1 : volume (Ω g ∩ Icc 0 v) ≤ ENNReal.ofReal (v - b) := by
    calc volume (Ω g ∩ Icc 0 v) ≤ volume ({0} ∪ Icc b v) := measure_mono hsub
      _ ≤ volume ({0} : Set ℝ) + volume (Icc b v) := measure_union_le _ _
      _ = ENNReal.ofReal (v - b) := by simp [Real.volume_Icc]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal'] at this
  rw [max_comm]; exact this

/-- labels of `y` with a point `≤ τ` -/
noncomputable def early (Ω : Q → Set ℝ) (U : AddSubgroup Q) (y : Q ⧸ U) (τ : ℝ) : Finset Q :=
  (lab U y).filter fun g => ∃ x ∈ Ω g, x ≤ τ

theorem early_half (C : Clock Ω ν σ a d) (y : Q ⧸ U) {τ : ℝ} (hτ1 : birth Ω d U y ≤ τ) (hτ2 : τ ≤ d)
    (hφ : d - (birth Ω d U y + τ) / 2 < phi Ω d U y) :
    (lab U y).card < 2 * (early Ω U y τ).card := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  have hphi : phi Ω d U y * (lab U y).card = ∑ g ∈ lab U y, (volume (Ω g ∩ Icc 0 d)).toReal := by
    unfold phi sc
    have h1 := card_lab_mul_index U y
    have hQ := card_pos' (Q := Q)
    rw [← h1]
    have hI := index_pos U
    have hL : ((lab U y).card : ℝ) ≠ 0 := by
      intro h; rw [h, zero_mul] at h1; linarith
    field_simp
  have hLpos : (0 : ℝ) < (lab U y).card := by
    have h1 := card_lab_mul_index U y
    have hI := index_pos U
    have : (0 : ℝ) < (lab U y).card * U.index := by rw [h1]; exact card_pos'
    exact pos_of_mul_pos_left this hI.le
  by_contra hle
  push Not at hle
  set E := early Ω U y τ
  set β := birth Ω d U y
  set L := lab U y
  have hEL : E ⊆ L := filter_subset _ _
  have hE : ∀ g ∈ E, (volume (Ω g ∩ Icc 0 d)).toReal ≤ d - β := by
    intro g hg
    have := vol_le_of_lb (Ω := Ω) g (v := d) (b := β)
      (fun x hx h0 hxd => birth_le_of hd (hEL hg) hx h0 hxd)
    have hβd : β ≤ d := birth_le hd y
    rwa [max_eq_right (by linarith)] at this
  have hN : ∀ g ∈ L \ E, (volume (Ω g ∩ Icc 0 d)).toReal ≤ d - τ := by
    intro g hg
    obtain ⟨hgL, hgE⟩ := mem_sdiff.1 hg
    have := vol_le_of_lb (Ω := Ω) g (v := d) (b := τ) (fun x hx _ _ => by
      by_contra hlt; push Not at hlt
      exact hgE (mem_filter.2 ⟨hgL, x, hx, hlt.le⟩))
    rwa [max_eq_right (by linarith)] at this
  have hsum : ∑ g ∈ L, (volume (Ω g ∩ Icc 0 d)).toReal ≤ E.card * (d - β) + (L.card - E.card) * (d - τ) := by
    rw [← Finset.sum_sdiff hEL]
    have h1 := Finset.sum_le_sum hN
    have h2 := Finset.sum_le_sum hE
    simp only [sum_const, nsmul_eq_mul] at h1 h2
    rw [card_sdiff_of_subset hEL] at h1
    have : ((L.card - E.card : ℕ) : ℝ) = L.card - E.card := by
      rw [Nat.cast_sub (Finset.card_le_card hEL)]
    rw [this] at h1
    linarith
  have hle' : (2 : ℝ) * E.card ≤ L.card := by exact_mod_cast hle
  have hmono : E.card * (d - β) + (L.card - E.card) * (d - τ) ≤ L.card * (d - (β + τ) / 2) := by
    nlinarith
  have : phi Ω d U y * L.card ≤ L.card * (d - (β + τ) / 2) := by linarith
  have : phi Ω d U y ≤ d - (β + τ) / 2 := by nlinarith
  linarith

theorem early_pair (C : Clock Ω ν σ a d) (y : Q ⧸ U) {τ : ℝ} (hτ1 : birth Ω d U y ≤ τ) (hτ2 : τ ≤ d)
    (hφ : d - (birth Ω d U y + τ) / 2 < phi Ω d U y) {c : Q} (hc : (c : Q ⧸ U) = y + y) :
    ∃ e₁ ∈ early Ω U y τ, ∃ e₂ ∈ early Ω U y τ, e₁ + e₂ = c := by
  have hh := early_half C y hτ1 hτ2 hφ
  set E := early Ω U y τ
  have hEL : E ⊆ lab U y := filter_subset _ _
  set R := E.image fun e => c - e
  have hRL : R ⊆ lab U y := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    rw [mem_lab, QuotientAddGroup.mk_sub, hc, mem_lab.1 (hEL he)]; abel
  have hR : R.card = E.card := card_image_of_injective _ (fun a b h => by simpa using h)
  have hint : (E ∩ R).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have := card_union_of_disjoint (disjoint_iff_inter_eq_empty.2 hne)
    have := Finset.card_le_card (union_subset hEL hRL)
    omega
  obtain ⟨x, hx⟩ := hint
  obtain ⟨hxE, hxR⟩ := mem_inter.1 hx
  obtain ⟨e, he, rfl⟩ := mem_image.1 hxR
  exact ⟨c - e, hxE, e, he, by abel⟩

end Shortcut.W8LOW.Low
end

-- Shortcut.W8LOW.Low.Rank2Word
section
/-! # W8LOW: the word bound of the rank-two half-full case (prop:cj-lowcut)

`rank2_word`: `y` a half-full `U`-class, `ν̄ = (2+l) y` (`l ≥ 2`), `β_y ≤ τ ≤ d`, `φ_y > d - (β_y+τ)/2` ⇒
`1 + a ≤ 2d + (l-2) β_y + 2τ` (a half-full `H`-class `z ⊆ y` twice, `l-2` earliest points of `y`, and two early
points of `y` completing the label sum, then classrows (g) on `G/H`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Set Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

theorem birth_le_pt (C : Clock Ω ν σ a d) {H : AddSubgroup Q} (hσH : σ ∈ H) {g : Q} {x : ℝ} (hx : x ∈ Ω g)
    (hxd : x ≤ d) : birth Ω d H (g : Q ⧸ H) ≤ max x a := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  rcases (C.adm.nonnegative g x hx).lt_or_eq with h0 | h0
  · exact (birth_le_of hd (mem_lab.2 rfl) hx h0 hxd).trans (le_max_left _ _)
  · have h1 : x + a ∈ Ω (g + σ) := C.adm.additive _ _ _ _ hx C.root
    rw [← h0, zero_add] at h1
    have h2 : ((g + σ : Q) : Q ⧸ H) = (g : Q ⧸ H) := by
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff σ).2 hσH, add_zero]
    have := birth_le_of hd (mem_lab.2 h2) h1 C.ha C.had
    exact this.trans (le_max_right _ _)

theorem rank2_word (C : Clock Ω ν σ a d) {H U : AddSubgroup Q} (hσH : σ ∈ H) (hHU : H ≤ U)
    {y : Q ⧸ U} (hy : HalfFull Ω a d U y) {l : ℕ} (hl : 2 ≤ l) (hγ : (ν : Q ⧸ U) = (2 + l) • y)
    {τ : ℝ} (hτ1 : birth Ω d U y ≤ τ) (hτ2 : τ ≤ d) (hφ : d - (birth Ω d U y + τ) / 2 < phi Ω d U y) :
    1 + a ≤ 2 * d + (l - 2) * birth Ω d U y + 2 * τ := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  have hσU : σ ∈ U := hHU hσH
  obtain ⟨zl, hzl, hz⟩ := halfFull_sub hHU hy
  have hyA : Active Ω d U y := HalfFull.active C hy
  have hβa : a ≤ birth Ω d U y := le_birth C y
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε' : 0 < ε / ((l : ℝ) + 1) := by positivity
  obtain ⟨g0, hg0, x0, hx0, -, hx0d, hx0l⟩ := birth_approx' hd hyA hε' C.adm.nonnegative
  set c : Q := ν - zl - zl - (l - 2) • g0
  have hc : (c : Q ⧸ U) = y + y := by
    simp only [c, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul, hzl, mem_lab.1 hg0, hγ]
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [show 2 + (m + 2) = m + 4 by ring, add_nsmul]
    abel
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ := early_pair C y hτ1 hτ2 hφ hc
  obtain ⟨-, x₁, hx₁, hx₁τ⟩ := mem_filter.1 he₁
  obtain ⟨-, x₂, hx₂, hx₂τ⟩ := mem_filter.1 he₂
  -- the word on `Q/H`
  set w : List (Q ⧸ H) := (e₁ : Q ⧸ H) :: (e₂ : Q ⧸ H) :: List.replicate (l - 2) (g0 : Q ⧸ H)
  have hact : ∀ v ∈ w, Active Ω d H v := by
    intro v hv
    simp only [w, List.mem_cons, List.mem_replicate] at hv
    rcases hv with rfl | rfl | ⟨-, rfl⟩
    · exact ⟨e₁, mem_lab.2 rfl, x₁, hx₁, hx₁τ.trans hτ2⟩
    · exact ⟨e₂, mem_lab.2 rfl, x₂, hx₂, hx₂τ.trans hτ2⟩
    · exact ⟨g0, mem_lab.2 rfl, x0, hx0, hx0d⟩
  have hws : (zl : Q ⧸ H) + zl + w.sum = (ν : Q ⧸ H) := by
    have hQ : zl + zl + (e₁ + (e₂ + (l - 2) • g0)) = ν := by
      rw [← add_assoc e₁, hsum]; simp only [c]; abel
    simp only [w, List.sum_cons, List.sum_replicate]
    rw [← hQ]
    simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul]
  have hrow := rows_g C hσH _ _ hz hz w hact hws
  have h1 := half_le (Ω := Ω) (a := a) hd (zl : Q ⧸ H)
  have hb1 := birth_le_pt C hσH hx₁ (hx₁τ.trans hτ2)
  have hb2 := birth_le_pt C hσH hx₂ (hx₂τ.trans hτ2)
  have hb0 := birth_le_pt C hσH hx0 hx0d
  have hτa : a ≤ τ := hβa.trans hτ1
  have hsumw : (w.map (birth Ω d H)).sum ≤ 2 * τ + (l - 2) * (birth Ω d U y + ε / (l + 1)) := by
    simp only [w, List.map_cons, List.map_replicate, List.sum_cons, List.sum_replicate, nsmul_eq_mul]
    have e1 : birth Ω d H (e₁ : Q ⧸ H) ≤ τ := hb1.trans (max_le hx₁τ hτa)
    have e2 : birth Ω d H (e₂ : Q ⧸ H) ≤ τ := hb2.trans (max_le hx₂τ hτa)
    have e0 : birth Ω d H (g0 : Q ⧸ H) ≤ birth Ω d U y + ε / (l + 1) :=
      hb0.trans (max_le hx0l.le (by linarith))
    have hl2 : ((l - 2 : ℕ) : ℝ) = (l : ℝ) - 2 := by
      rw [Nat.cast_sub hl]; norm_num
    rw [hl2]
    have : (0 : ℝ) ≤ (l : ℝ) - 2 := by
      have : (2 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    nlinarith
  have hεl : ((l : ℝ) - 2) * (ε / (l + 1)) ≤ ε := by
    have hlp : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hlp]
    nlinarith
  nlinarith

end Shortcut.W8LOW.Low
end

-- Shortcut.W8LOW.Low.Rank2Aux
section
/-! # W8LOW: auxiliary facts for the rank-two case of prop:cj-lowcut -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Set Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

section Cls
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {H : AddSubgroup Q}

theorem half_eq_d {y : Q ⧸ H} (hy : ¬ HalfFull Ω a d H y) : half Ω a d H y = d := by
  unfold half
  have : halfSet Ω a d H y = {d} := by
    ext v
    simp only [halfSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨h0, hvd, hs⟩)
      · exact h
      · exact absurd ⟨v, h0, hvd, hs⟩ hy
    · exact Or.inl
  rw [this, csInf_singleton]

/-- classrows (c) for a class that is not half-full: `φ_y ≤ (d - β_y)/2 + a/4` -/
theorem phi_nonhalf (C : Clock Ω ν σ a d) {y : Q ⧸ H} (hy : ¬ HalfFull Ω a d H y) :
    phi Ω d H y ≤ (d - birth Ω d H y) / 2 + a / 4 := by
  have h := rows_c C y
  rw [half_eq_d hy] at h
  linarith

end Cls

section Grp
variable {C : Type*} [AddCommGroup C]

theorem nsmul_mem_pair [DecidableEq C] {B : Finset C} (h0 : (0 : C) ∈ B) {y : C} (hy : y ∈ B) :
    ∀ k j : ℕ, j ≤ k → j • y ∈ k • B
  | 0, j, hj => by
    rw [Nat.le_zero.1 hj, zero_nsmul, zero_nsmul]; exact Finset.mem_zero.2 rfl
  | k + 1, j, hj => by
    rw [succ_nsmul]
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact Finset.mem_add.2 ⟨j • y, nsmul_mem_pair h0 hy k j (by omega), 0, h0, add_zero _⟩
    · have : j = k + 1 := by omega
      subst this
      exact Finset.mem_add.2 ⟨k • y, nsmul_mem_pair h0 hy k k le_rfl, y, hy, by rw [succ_nsmul]⟩

/-- in a cyclic group of order `8` generated by `y`, an element of order dividing `2` is `0` or `4y` -/
theorem two_torsion_eight [Finite C] {y : C} (hgen : ∀ c : C, c ∈ AddSubgroup.zmultiples y)
    (h8 : Nat.card C = 8) {x : C} (hx : 2 • x = 0) : x = 0 ∨ x = 4 • y := by
  classical
  have hord : addOrderOf y = 8 := by rw [addOrderOf_eq_card_of_forall_mem_zmultiples hgen, h8]
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (mem_zmultiples_iff_mem_range_addOrderOf.1 (hgen x))
  rw [hord, Finset.mem_range] at hm
  rw [← mul_nsmul', ← addOrderOf_dvd_iff_nsmul_eq_zero, hord] at hx
  interval_cases m <;> simp_all

end Grp

/-- the rank-two arithmetic: `2 + l (3/2 - J/(n+3)) ≤ n` for `n ≥ 7`, `J ∈ {n+1, n+2}`, `l ≤ J - 1` -/
theorem r2_arith {n J l : ℕ} (hn : 7 ≤ n) (hJ : J = n + 1 ∨ J = n + 2) (hl : l + 1 ≤ J) :
    2 + (l : ℝ) * (3 / 2 - J / ((n : ℝ) + 3)) ≤ n := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hl' : (l : ℝ) + 1 ≤ J := by exact_mod_cast hl
  have hp : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hpos : 0 ≤ (3 / 2 - (J : ℝ) / ((n : ℝ) + 3)) := by
    rcases hJ with rfl | rfl <;> push_cast <;> rw [sub_nonneg, div_le_iff₀ hp] <;> linarith
  have h1 : (l : ℝ) * (3 / 2 - J / ((n : ℝ) + 3)) ≤ ((J : ℝ) - 1) * (3 / 2 - J / ((n : ℝ) + 3)) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos
  have h2 : 2 + ((J : ℝ) - 1) * (3 / 2 - J / ((n : ℝ) + 3)) ≤ n := by
    rcases hJ with rfl | rfl <;> push_cast <;> rw [← sub_nonneg] <;>
    · have e : ∀ x : ℝ, (n : ℝ) - (2 + x) = ((n : ℝ) - 2 - x) := fun x => by ring
      field_simp
      nlinarith
  linarith

end Shortcut.W8LOW.Low
end
