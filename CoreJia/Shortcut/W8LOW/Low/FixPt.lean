module
public import Shortcut.W8LOW.Low.Select
public import Shortcut.W8LOW.Low.IndicesGroup

@[expose] public section


/-! # W8LOW: the `n = 6` fixed-point bound of prop:cj-lowcut

On `C = Q/U` with `γ ∉ 2T + 4B`, `Stab(2T+4B) = 0`, `γ ∈ 2C`:
`|C| ≥ 4(|B|-1) + 2|T| + gcd(2,|C|)`.  (`S = 2B + T`, `γ - S` and the `gcd(2,|C|)` solutions of `2x = γ` are
pairwise disjoint; Kneser gives `|S| ≥ 2(|B|-1) + |T|`.)  `two_div`: `γ ∈ 2C` when no subgroup of index `≤ 2`
avoids `ν` in a cyclic group. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset

namespace Shortcut.W8LOW.Low

section Comb
variable {C : Type*} [AddCommGroup C] [Fintype C] [DecidableEq C]

theorem fix_count (S : Finset C) {γ : C} (hSS : γ ∉ S + S) {x0 : C} (hx0 : x0 + x0 = γ) :
    2 * S.card + Nat.gcd 2 (Fintype.card C) ≤ Fintype.card C := by
  set F : Finset C := univ.filter fun x => x + x = γ
  set R : Finset C := S.image fun s => γ - s
  have hR : R.card = S.card := card_image_of_injective _ (fun a b h => by simpa using h)
  have hd1 : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro x hx hxR
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hxR
    exact hSS (mem_add.2 ⟨γ - s, hx, s, hs, by abel⟩)
  have hd2 : Disjoint (S ∪ R) F := by
    rw [Finset.disjoint_left]
    intro x hx hxF
    have h2 : x + x = γ := (mem_filter.1 hxF).2
    rcases mem_union.1 hx with h | h
    · exact hSS (mem_add.2 ⟨x, h, x, h, h2⟩)
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 h
      have : s + s = γ := by
        rw [← sub_eq_zero] at h2 ⊢
        rw [show s + s - γ = -(γ - s + (γ - s) - γ) by abel, h2, neg_zero]
      exact hSS (mem_add.2 ⟨s, hs, s, hs, this⟩)
  have hF : Nat.gcd 2 (Fintype.card C) ≤ F.card := by
    have hx0F : x0 ∈ F := mem_filter.2 ⟨mem_univ _, hx0⟩
    by_cases h2 : 2 ∣ Fintype.card C
    · rw [Nat.gcd_eq_left h2]
      obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card 2 h2
      have hz0 : z ≠ 0 := by intro h; rw [h, addOrderOf_zero] at hz; norm_num at hz
      have hzz : z + z = 0 := by rw [← two_nsmul, ← hz, addOrderOf_nsmul_eq_zero]
      have hx1 : x0 + z ∈ F := mem_filter.2 ⟨mem_univ _, by
        rw [show x0 + z + (x0 + z) = (x0 + x0) + (z + z) by abel, hzz, add_zero, hx0]⟩
      have : ({x0, x0 + z} : Finset C) ⊆ F := by
        intro y hy; rcases mem_insert.1 hy with rfl | h
        · exact hx0F
        · rw [mem_singleton.1 h]; exact hx1
      have hc := card_le_card this
      rwa [card_pair (by intro h; apply hz0; simpa using h)] at hc
    · rw [Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2)]
      exact card_pos.2 ⟨x0, hx0F⟩
  have := card_le_univ ((S ∪ R) ∪ F)
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hR] at this
  omega

/-- **the `n = 6` bound** (general even `k = 2m`) -/
theorem fix_L1 {T B : Finset C} (hT : T.Nonempty) (hB : B.Nonempty) (m : ℕ)
    (hst : (2 • T + (2 * m) • B).addStab = {0}) {γ : C} (hγ : γ ∉ 2 • T + (2 * m) • B)
    {x0 : C} (hx0 : x0 + x0 = γ) :
    2 * (m * (B.card - 1) + T.card) + Nat.gcd 2 (Fintype.card C) ≤ Fintype.card C := by
  set S := m • B + T
  have hSS : S + S = 2 • T + (2 * m) • B := by
    simp only [S, two_nsmul, two_mul, add_nsmul]; abel
  have hSne : S.Nonempty := hB.nsmul.add hT
  have hstS : S.addStab = {0} := by
    apply Finset.eq_singleton_iff_unique_mem.2
    refine ⟨Finset.zero_mem_addStab.2 hSne, fun g hg => ?_⟩
    have : g ∈ (S + S).addStab := Finset.subset_addStab_add_left hSne hg
    rw [hSS, hst] at this; exact mem_singleton.1 this
  -- Kneser on `B + ⋯ + B + T`
  have hK := kneserL (List.replicate m B ++ [T]) (by simp) (by
    intro X hX
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hX
    rcases hX with ⟨_, rfl⟩ | rfl <;> assumption)
  have hsum : (List.replicate m B ++ [T]).sum = S := by simp [S, List.sum_replicate]
  have e0 : ∀ X : Finset C, X + {0} = X := fun X => by ext x; simp [Finset.mem_add]
  rw [hsum, hstS] at hK
  simp only [e0, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_eq_mul, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil, Finset.card_singleton, mul_one] at hK
  have hfix := fix_count S (hSS ▸ hγ) hx0
  have hB1 : 1 ≤ B.card := card_pos.2 hB
  have : m * (B.card - 1) + m = m * B.card := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

end Comb

/-- `γ ∈ 2C` when no subgroup of index `≤ 2` avoids `ν` (cyclic `G`) -/
theorem two_div {G : Type*} [AddCommGroup G] [Finite G] [IsAddCyclic G] (U : AddSubgroup G) {ν : G}
    (hbad : ∀ K : AddSubgroup G, ν ∉ K → 3 ≤ K.index) : ∃ x : G ⧸ U, x + x = (ν : G ⧸ U) := by
  let K : AddSubgroup G :=
    { carrier := {g | ∃ x : G ⧸ U, x + x = (g : G ⧸ U)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨x + y, by rw [QuotientAddGroup.mk_add, ← hx, ← hy]; abel⟩
      neg_mem' := by
        rintro a ⟨x, hx⟩
        exact ⟨-x, by rw [QuotientAddGroup.mk_neg, ← hx]; abel⟩ }
  by_contra hno
  have hνK : ν ∉ K := fun ⟨x, hx⟩ => hno ⟨x, hx⟩
  have h3 := hbad K hνK
  have hdvd : K.index ∣ 2 := index_dvd_of_nsmul K 2 fun g => ⟨(g : G ⧸ U), by
    rw [two_nsmul, QuotientAddGroup.mk_add]⟩
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

end Shortcut.W8LOW.Low
