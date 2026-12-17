module
public import Shortcut.W8LOW.Low.Select

@[expose] public section

-- Shortcut.W8LOW.Low.Rank4Q
section
/-! # W8LOW: the second stabiliser quotient of the rank-four/six case (prop:cj-lowcut)

General form of the selection: for a subgroup `L`, finsets `T, A` and `m`, put `S = 2T + mA + L` and
`P = Stab(S)`.  If `γ ∉ S` then on `C/P`: `γ' ∉ 2T' + mA'`, trivial stabiliser, `m(|A'|-1) + 2|T'| ≤ [C:P]`,
and `L ≤ P`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset

namespace Shortcut.W8LOW.Low

variable {C : Type*} [Fintype C] [AddCommGroup C]

/-- the sumset `2T + mA + L` -/
noncomputable def selG (T A : Finset C) (m : ℕ) (L : AddSubgroup C) : Finset C := 2 • T + m • A + subF L

theorem selG_closed (T A : Finset C) (m : ℕ) (L : AddSubgroup C) : L ≤ stabQ (selG T A m L) := by
  apply le_stabQ
  intro x hx g hg
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hx
  refine Finset.mem_add.2 ⟨u, hu, g + v, ?_, by abel⟩
  simp only [subF, mem_filter, mem_univ, true_and] at hv ⊢
  exact L.add_mem hg hv

theorem img_selG {L P : AddSubgroup C} (hLP : L ≤ P) (T A : Finset C) (m : ℕ) :
    img (selG T A m L) P = 2 • img T P + m • img A P := by
  unfold selG
  rw [img_add, img_add, img_nsmul, img_nsmul, img_subF hLP]
  ext y; simp [Finset.mem_add]

theorem select_G {T A : Finset C} (hT : T.Nonempty) (hA : A.Nonempty) {m : ℕ} {L : AddSubgroup C} {γ : C}
    (hγ : γ ∉ selG T A m L) :
    let P := stabQ (selG T A m L)
    L ≤ P ∧ (γ : C ⧸ P) ∉ 2 • img T P + m • img A P ∧
      (2 • img T P + m • img A P).addStab = {0} ∧
      m * ((img A P).card - 1) + 2 * (img T P).card ≤ P.index := by
  intro P
  have hLP : L ≤ P := selG_closed T A m L
  have hSne : (selG T A m L).Nonempty := by
    unfold selG
    exact ((hT.nsmul).add (hA.nsmul)).add ⟨0, by simp [subF]⟩
  have hγ' : (γ : C ⧸ P) ∉ 2 • img T P + m • img A P := by
    rw [← img_selG hLP T A m]; exact fun h => hγ (stabQ_mem h)
  have hst : (2 • img T P + m • img A P).addStab = {0} := by
    rw [← img_selG hLP T A m]; exact stabQ_trivial hSne
  refine ⟨hLP, hγ', hst, ?_⟩
  have := L1_count (hT.image _) (hA.image _) m hst hγ'
  rwa [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]

/-- `2T + (m+1)A + L ⊆ 2T + (m+1)·A` when `L ⊆ A` (so it avoids `γ`) -/
theorem selG_sub {T A : Finset C} {L : AddSubgroup C} (hLA : ∀ x ∈ L, x ∈ A) (m : ℕ) :
    selG T A m L ⊆ 2 • T + (m + 1) • A := by
  intro x hx
  unfold selG at hx
  obtain ⟨u, hu, l, hl, rfl⟩ := Finset.mem_add.1 hx
  obtain ⟨t, ht, b, hb, rfl⟩ := Finset.mem_add.1 hu
  simp only [subF, mem_filter, mem_univ, true_and] at hl
  refine Finset.mem_add.2 ⟨t, ht, b + l, ?_, by abel⟩
  rw [succ_nsmul]
  exact Finset.mem_add.2 ⟨b, hb, l, hLA l hl, rfl⟩

end Shortcut.W8LOW.Low
end

-- Shortcut.W8LOW.Low.Rank4Aux
section
/-! # W8LOW: auxiliary facts for the rank-four/six case of prop:cj-lowcut

* `z8_cyc`: in a cyclic group of order 8, `B' = {0,b₁,b₂}`, `t₀ ∈ B'`, `2g = 0`, `g ∉ 2t₀ + 3B'`
  ⇒ `t₀ = 0`, `4b₁ = 4b₂ = g ≠ 0` (finite check, `decide`; cf. tools/z8.py);
* `card_subF`, `card_stabQ`, `stabQ_sub`;
* `card_le_img`: `|B| ≤ |P|·|B̄|`, and `sat_of_card`: equality ⇒ `B + P ⊆ B`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset

namespace Shortcut.W8LOW.Low

theorem z8_t : ∀ b1 b2 t0 g : Fin 8, b1 ≠ 0 → b2 ≠ 0 → b1 ≠ b2 → (t0 = 0 ∨ t0 = b1 ∨ t0 = b2) →
    g + g = 0 → (∀ i j : Fin 4, i.val + j.val ≤ 3 → g ≠ (t0 + t0) + i.val • b1 + j.val • b2) →
    t0 = 0 := by decide

theorem z8_b1 : ∀ b1 b2 t0 g : Fin 8, b1 ≠ 0 → b2 ≠ 0 → b1 ≠ b2 → (t0 = 0 ∨ t0 = b1 ∨ t0 = b2) →
    g + g = 0 → (∀ i j : Fin 4, i.val + j.val ≤ 3 → g ≠ (t0 + t0) + i.val • b1 + j.val • b2) →
    b1 + b1 + b1 + b1 = g := by decide

theorem z8_b2 : ∀ b1 b2 t0 g : Fin 8, b1 ≠ 0 → b2 ≠ 0 → b1 ≠ b2 → (t0 = 0 ∨ t0 = b1 ∨ t0 = b2) →
    g + g = 0 → (∀ i j : Fin 4, i.val + j.val ≤ 3 → g ≠ (t0 + t0) + i.val • b1 + j.val • b2) →
    b2 + b2 + b2 + b2 = g := by decide

theorem z8_g : ∀ b1 b2 t0 g : Fin 8, b1 ≠ 0 → b2 ≠ 0 → b1 ≠ b2 → (t0 = 0 ∨ t0 = b1 ∨ t0 = b2) →
    g + g = 0 → (∀ i j : Fin 4, i.val + j.val ≤ 3 → g ≠ (t0 + t0) + i.val • b1 + j.val • b2) →
    g ≠ 0 := by decide

theorem z8_cyc {G : Type*} [AddCommGroup G] [IsAddCyclic G] (hc : Nat.card G = 8) {b1 b2 t0 g : G}
    (h1 : b1 ≠ 0) (h2 : b2 ≠ 0) (h12 : b1 ≠ b2) (ht : t0 = 0 ∨ t0 = b1 ∨ t0 = b2) (hg2 : 2 • g = 0)
    (hg : ∀ i j : ℕ, i + j ≤ 3 → g ≠ 2 • t0 + i • b1 + j • b2) :
    t0 = 0 ∧ 4 • b1 = g ∧ 4 • b2 = g ∧ g ≠ 0 := by
  have e : G ≃+ ZMod 8 := addEquivOfAddCyclicCardEq (by rw [hc, Nat.card_zmod])
  have h1' : e b1 ≠ 0 := by simpa using h1
  have h2' : e b2 ≠ 0 := by simpa using h2
  have h12' : e b1 ≠ e b2 := fun h => h12 (e.injective h)
  have ht' : e t0 = 0 ∨ e t0 = e b1 ∨ e t0 = e b2 := by
    rcases ht with h | h | h <;> simp [h]
  have hg2' : e g + e g = 0 := by rw [← map_add, ← two_nsmul, hg2, map_zero]
  have hg' : ∀ i j : Fin 4, i.val + j.val ≤ 3 → e g ≠ (e t0 + e t0) + i.val • e b1 + j.val • e b2 := by
    intro i j hij h
    apply hg i.val j.val hij
    apply e.injective
    rw [h]; simp only [map_add, map_nsmul, two_nsmul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := z8_t _ _ _ _ h1' h2' h12' ht' hg2' hg'
    exact (map_eq_zero_iff e e.injective).1 this
  · have := z8_b1 _ _ _ _ h1' h2' h12' ht' hg2' hg'
    apply e.injective
    rw [map_nsmul, ← this]; abel
  · have := z8_b2 _ _ _ _ h1' h2' h12' ht' hg2' hg'
    apply e.injective
    rw [map_nsmul, ← this]; abel
  · have := z8_g _ _ _ _ h1' h2' h12' ht' hg2' hg'
    exact fun h => this (by rw [h]; exact map_zero e)

variable {C : Type*} [Fintype C] [AddCommGroup C]

theorem card_subF (P : AddSubgroup C) : (subF P).card = Nat.card P := by
  rw [Nat.card_eq_fintype_card]; unfold subF
  exact (Fintype.card_subtype (· ∈ P)).symm

theorem mem_subF {P : AddSubgroup C} {x : C} : x ∈ subF P ↔ x ∈ P := by simp [subF]

theorem mem_stabQ {W : Finset C} (hW : W.Nonempty) {x : C} : x ∈ stabQ W ↔ x ∈ W.addStab := by
  rw [Finset.mem_addStab hW]
  show x +ᵥ (W : Set C) = W ↔ _
  rw [← Finset.coe_vadd_finset, Finset.coe_inj]

theorem card_stabQ {W : Finset C} (hW : W.Nonempty) : Nat.card (stabQ W) = W.addStab.card := by
  rw [← card_subF]; congr 1
  ext x; rw [mem_subF, mem_stabQ hW]

theorem stabQ_sub {W : Finset C} (h0 : (0 : C) ∈ W) {x : C} (hx : x ∈ stabQ W) : x ∈ W := by
  have h : x +ᵥ (W : Set C) = W := hx
  have : x ∈ x +ᵥ (W : Set C) := ⟨0, h0, by simp⟩
  rw [h] at this; exact_mod_cast this

/-- each fibre of `B → B̄` has at most `|P|` elements -/
theorem fiber_le (B : Finset C) (P : AddSubgroup C) (c : C ⧸ P) :
    (B.filter fun x : C => (QuotientAddGroup.mk x : C ⧸ P) = c).card ≤ Nat.card P := by
  rw [← card_subF]
  rcases (B.filter fun x : C => (QuotientAddGroup.mk x : C ⧸ P) = c).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · rw [he]; exact Nat.zero_le _
  have hx0c := (Finset.mem_filter.1 hx0).2
  refine Finset.card_le_card_of_injOn (fun x : C => x - x0) ?_ ?_
  · intro x hx
    have hxc := (Finset.mem_filter.1 hx).2
    rw [Finset.mem_coe, mem_subF]
    have : ((x : C ⧸ P)) = (x0 : C ⧸ P) := hxc.trans hx0c.symm
    rw [QuotientAddGroup.eq] at this
    have h2 := P.neg_mem this
    rwa [show -(-x + x0) = x - x0 by abel] at h2
  · intro x _ y _ h; simpa using h

theorem card_le_img (B : Finset C) (P : AddSubgroup C) : B.card ≤ Nat.card P * (img B P).card := by
  unfold img
  exact Finset.card_le_mul_card_image B _ fun c _ => fiber_le B P c

/-- equality in `card_le_img` ⇒ `B` is a union of `P`-cosets -/
theorem sat_of_card {B : Finset C} {P : AddSubgroup C} (hc : B.card = Nat.card P * (img B P).card)
    {b p : C} (hb : b ∈ B) (hp : p ∈ P) : b + p ∈ B := by
  by_contra hbp
  -- the fibre of `b̄` misses `b + p`
  have hlt : (B.filter fun x : C => (QuotientAddGroup.mk x : C ⧸ P) = (b : C ⧸ P)).card < Nat.card P := by
    rw [← card_subF]
    have hsub : (B.filter fun x : C => (QuotientAddGroup.mk x : C ⧸ P) = (b : C ⧸ P)).card ≤ ((subF P).erase p).card := by
      refine Finset.card_le_card_of_injOn (fun x : C => x - b) ?_ ?_
      · intro x hx
        have hx' := Finset.mem_filter.1 hx
        rw [Finset.mem_coe, Finset.mem_erase, mem_subF]
        refine ⟨?_, ?_⟩
        · intro h; apply hbp; simp only at h; have : x = b + p := by rw [← h]; abel
          rw [← this]; exact hx'.1
        · have := hx'.2
          rw [QuotientAddGroup.eq] at this
          have h2 := P.neg_mem this
          rwa [show -(-x + b) = x - b by abel] at h2
      · intro x _ y _ h; simpa using h
    have hpm : p ∈ subF P := mem_subF.2 hp
    rw [Finset.card_erase_of_mem hpm] at hsub
    have : 0 < (subF P).card := Finset.card_pos.2 ⟨p, hpm⟩
    omega
  have hsum := Finset.card_eq_sum_card_image (fun x : C => (x : C ⧸ P)) B
  have hbi : (b : C ⧸ P) ∈ img B P := Finset.mem_image_of_mem _ hb
  have : ∑ c ∈ img B P, (B.filter fun x : C => (QuotientAddGroup.mk x : C ⧸ P) = c).card < ∑ _c ∈ img B P, Nat.card P :=
    Finset.sum_lt_sum (fun c _ => fiber_le B P c) ⟨_, hbi, hlt⟩
  rw [Finset.sum_const, smul_eq_mul] at this
  unfold img at this hc
  rw [← hsum] at this
  rw [mul_comm] at hc; omega

end Shortcut.W8LOW.Low
end
