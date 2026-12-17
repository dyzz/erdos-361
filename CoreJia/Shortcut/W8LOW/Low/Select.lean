module
public import Shortcut.W8LOW.Low.Reflect
public import Shortcut.W8LOW.Low.WinQuot
public import W0Lean.Vendor.MulStab
public import Shortcut.W8LOW.Low.Rows
public import Shortcut.W8LOW.Low.Bridge

@[expose] public section

-- Shortcut.W8LOW.Low.StabQuot
section
/-! # W8LOW: quotient by the stabiliser of a sumset (the final quotient of prop:cj-lowcut)

* `stabQ_mem`: for `U = Stab_Q(S)`, `x̄ ∈ S̄ ⇒ x ∈ S`;
* `stabQ_trivial`: `Stab(S̄) = {0}` in `Q/U` (vendored `addStab_image_coe_quotient`);
* `img_nsmul`: `(kA)‾ = k·Ā`;
* `L1_count`: `Stab(2T+kB) = {0}`, `γ ∉ 2T+kB` ⇒ `k(|B|-1) + 2|T| ≤ |C|` (iterated Kneser, `kneserL`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- the stabiliser of `S` as a subgroup -/
def stabQ (S : Finset Q) : AddSubgroup Q := AddAction.stabilizer Q (S : Set Q)

theorem stabQ_mem {S : Finset Q} {x : Q} (hx : (x : Q ⧸ stabQ S) ∈ img S (stabQ S)) : x ∈ S := by
  obtain ⟨s, hs, hsx⟩ := mem_img.1 hx
  have hm : x - s ∈ stabQ S := by
    rw [QuotientAddGroup.eq] at hsx
    have : -s + x = x - s := by abel
    rw [← this]; exact hsx
  have h2 : (x - s) +ᵥ (S : Set Q) = S := hm
  have : x ∈ (x - s) +ᵥ (S : Set Q) := ⟨s, hs, by simp⟩
  rw [h2] at this; exact_mod_cast this

theorem stabQ_trivial {S : Finset Q} (hS : S.Nonempty) : (img S (stabQ S)).addStab = {0} := by
  have := Finset.addStab_image_coe_quotient hS
  unfold img stabQ; convert this

theorem le_stabQ {S : Finset Q} {H : AddSubgroup Q} (h : ∀ x ∈ S, ∀ g ∈ H, g + x ∈ S) : H ≤ stabQ S := by
  intro g hg
  show g ∈ AddAction.stabilizer Q (S : Set Q)
  rw [AddAction.mem_stabilizer_iff]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact h x hx g hg
  · intro x hx
    refine ⟨-g + x, h x hx (-g) (H.neg_mem hg), by simp⟩

theorem img_nsmul (A : Finset Q) (H : AddSubgroup Q) : ∀ k : ℕ, img (k • A) H = k • img A H
  | 0 => by ext y; simp [img]
  | k + 1 => by rw [succ_nsmul, succ_nsmul, img_add, img_nsmul A H k]

/-- **(L1), count**: trivial stabiliser and `γ ∉ 2T + kB` ⇒ `k(|B|-1) + 2|T| ≤ |C|` -/
theorem L1_count {C : Type*} [AddCommGroup C] [Fintype C] [DecidableEq C] {T B : Finset C}
    (hT : T.Nonempty) (hB : B.Nonempty) (k : ℕ) (hst : (2 • T + k • B).addStab = {0}) {γ : C}
    (hγ : γ ∉ 2 • T + k • B) : k * (B.card - 1) + 2 * T.card ≤ Fintype.card C := by
  set L : List (Finset C) := T :: T :: List.replicate k B
  have hsum : L.sum = 2 • T + k • B := by
    simp only [L, List.sum_cons, List.sum_replicate, two_nsmul, add_assoc]
  have hK := kneserL L (by simp [L]) (by
    intro S hS
    simp only [L, List.mem_cons, List.mem_replicate] at hS
    rcases hS with rfl | rfl | ⟨_, rfl⟩ <;> assumption)
  rw [hsum, hst] at hK
  have e0 : ∀ S : Finset C, S + {0} = S := fun S => by
    ext x; simp [Finset.mem_add]
  simp only [L, e0, List.map_cons, List.map_replicate, List.sum_cons, List.sum_replicate,
    smul_eq_mul, List.length_cons, List.length_replicate, Finset.card_singleton, mul_one] at hK
  have hlt : (2 • T + k • B).card < Fintype.card C :=
    Finset.card_lt_univ_of_notMem hγ
  rcases Nat.eq_zero_or_pos B.card with h0 | _
  · exact absurd h0 (Finset.card_ne_zero.2 hB)
  · have : k * (B.card - 1) + k = k * B.card := by
      rw [← Nat.mul_succ]; congr 1; omega
    nlinarith

end Shortcut.W8LOW.Low
end

-- Shortcut.W8LOW.Low.Select
section
/-! # W8LOW: the selection step of prop:cj-lowcut (L1)

For a σ-subgroup `H`, a nonempty `Z̃ ⊆ Q` and `k`, put `S = 2Z̃ + k·A(d) + H` and `U = Stab_Q(S)`. If `ν ∉ S` then
on `C = Q/U` with `T = Z̃‾`, `B = A(d)‾`: `γ ∉ 2T + kB`, `Stab(2T+kB) = 0`, `k(r-1) + 2t ≤ [Q:U]`.
* `hf_avoid`: `ν ∉ 2Z̃ + kA(d) + H` for `Z̃` = labels of half-full `H`-classes, when `(k+2)d ≤ 1` (classrows (g)). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset Erdos361.Final

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- the finset of `H` -/
noncomputable def subF (H : AddSubgroup Q) : Finset Q := univ.filter (· ∈ H)

theorem mem_nsmul_list (A : Finset Q) : ∀ (k : ℕ) {x : Q}, x ∈ k • A →
    ∃ l : List Q, l.length = k ∧ (∀ y ∈ l, y ∈ A) ∧ l.sum = x
  | 0, x, hx => ⟨[], rfl, by simp, by simpa [zero_nsmul, eq_comm] using hx⟩
  | k + 1, x, hx => by
    rw [succ_nsmul] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hx
    obtain ⟨l, hl, hlA, rfl⟩ := mem_nsmul_list A k hu
    exact ⟨v :: l, by simp [hl], by
      intro y hy; rcases List.mem_cons.1 hy with rfl | h; exacts [hv, hlA y h], by
      simp [add_comm]⟩

/-- the sumset `2Z̃ + kA(d) + H` -/
noncomputable def selS (Ω : Q → Set ℝ) (d : ℝ) (H : AddSubgroup Q) (Z : Finset Q) (k : ℕ) : Finset Q :=
  2 • Z + k • At Ω d + subF H

theorem img_subF {H U : AddSubgroup Q} (hHU : H ≤ U) : img (subF H) U = {0} := by
  ext y
  simp only [mem_img, subF, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨g, hg, rfl⟩; exact (QuotientAddGroup.eq_zero_iff g).2 (hHU hg)
  · rintro rfl; exact ⟨0, H.zero_mem, rfl⟩

theorem selS_closed (Ω : Q → Set ℝ) (d : ℝ) (H : AddSubgroup Q) (Z : Finset Q) (k : ℕ) :
    H ≤ stabQ (selS Ω d H Z k) := by
  apply le_stabQ
  intro x hx g hg
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hx
  refine Finset.mem_add.2 ⟨u, hu, g + v, ?_, by abel⟩
  simp only [subF, mem_filter, mem_univ, true_and] at hv ⊢
  exact H.add_mem hg hv

theorem img_selS {H U : AddSubgroup Q} (hHU : H ≤ U) (Ω : Q → Set ℝ) (d : ℝ) (Z : Finset Q) (k : ℕ) :
    img (selS Ω d H Z k) U = 2 • img Z U + k • img (At Ω d) U := by
  unfold selS
  rw [img_add, img_add, img_nsmul, img_nsmul, img_subF hHU]
  ext y; simp [Finset.mem_add]

/-- **(L1)** for the selected quotient -/
theorem select_L1 {Ω : Q → Set ℝ} {d : ℝ} {H : AddSubgroup Q} {Z : Finset Q} (hZ : Z.Nonempty) {k : ℕ}
    (hA : (At Ω d).Nonempty) {ν : Q} (hν : ν ∉ selS Ω d H Z k) :
    let U := stabQ (selS Ω d H Z k)
    H ≤ U ∧ (ν : Q ⧸ U) ∉ 2 • img Z U + k • img (At Ω d) U ∧
      (2 • img Z U + k • img (At Ω d) U).addStab = {0} ∧
      k * ((img (At Ω d) U).card - 1) + 2 * (img Z U).card ≤ U.index := by
  intro U
  have hHU : H ≤ U := selS_closed Ω d H Z k
  have hSne : (selS Ω d H Z k).Nonempty := by
    unfold selS
    exact ((hZ.nsmul).add (hA.nsmul)).add ⟨0, by simp [subF]⟩
  have hγ : (ν : Q ⧸ U) ∉ 2 • img Z U + k • img (At Ω d) U := by
    rw [← img_selS hHU Ω d Z k]; exact fun h => hν (stabQ_mem h)
  have hst : (2 • img Z U + k • img (At Ω d) U).addStab = {0} := by
    rw [← img_selS hHU Ω d Z k]; exact stabQ_trivial hSne
  refine ⟨hHU, hγ, hst, ?_⟩
  have := L1_count (hZ.image _) (hA.image _) k hst hγ
  rwa [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]

end Shortcut.W8LOW.Low
end
