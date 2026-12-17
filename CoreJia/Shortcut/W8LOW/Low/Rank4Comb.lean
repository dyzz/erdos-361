module
public import Shortcut.W8LOW.Low.Rank4Aux
public import Shortcut.W8LOW.Low.Rank3Aux
public import Shortcut.W8LOW.Low.Growth
public import Shortcut.W8LOW.Low.IndicesGroup

@[expose] public section


/-! # W8LOW: the rank-four/six case of prop:cj-lowcut, combinatorial reduction

Rows `(n, J, r) ∈ r4list`, `|T| = 1`, and the (L4) stabiliser `L = Stab(W)`, `0 ∈ W ⊆ B`, with
`|L| - r mod |L| ≥ h₀` (`h₀ = 3` for `J = 24`, else `2`).  Put `P = Stab(L + (k-1)B + 2T)`, `m = [C:P]`.
Then `m ≥ n` (`γ ∉ P ⇒ m ≥ n+2` by the index hypothesis; `γ ∈ P`, `m = n-1` is impossible), the
row arithmetic forces `P = L`, `r = 2|P|`, `m = n+2`, saturation forces `|B̄| = 3`, hence `n = 6`,
`m = 8`, and the `ℤ/8` check gives `T ⊆ P`, `4x̄ = γ̄` on `B ∖ P`.  `J = 24` is then impossible
(`γ ∈ 2T + 4B`), and `J = 16` leaves `B = {0,p,u,v}`, `T ⊆ {0,p}`, `u+p, v+p ∉ B`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset

namespace Shortcut.W8LOW.Low

def r4list : List (ℕ × ℕ × ℕ) := [(6, 16, 4), (6, 24, 6), (7, 18, 4), (8, 20, 4), (8, 21, 4)]

theorem r4_arith {n J r j P m : ℕ} (hrow : (n, J, r) ∈ r4list) (hPm : P * m = J) (hm : n ≤ m)
    (hjP : j ∣ P) (hjr : j ≤ r) (hh : (if J = 24 then 3 else 2) ≤ j - r % j) :
    P = j ∧ r = 2 * P ∧ m = n + 2 := by
  simp only [r4list, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hrow
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h] at hPm; omega
    · exact h
  have hmJ : m ≤ J := by rw [← hPm]; exact Nat.le_mul_of_pos_left m hP
  have hjP' := Nat.le_of_dvd hP hjP
  rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [show ¬ ((16:ℕ) = 24) by norm_num, show ¬ ((18:ℕ) = 24) by norm_num,
      show ¬ ((20:ℕ) = 24) by norm_num, show ¬ ((21:ℕ) = 24) by norm_num, ite_true, ite_false] at hh
    interval_cases m <;> (try omega) <;>
    (have hPv : P = _ := (Nat.eq_div_of_mul_eq_left (by norm_num) hPm); norm_num at hPv; subst hPv;
     interval_cases j <;> simp_all)

theorem r4list_n {n J r : ℕ} (hrow : (n, J, r) ∈ r4list) : (n = 6 ∧ (J = 16 ∨ J = 24)) ∨ n = 7 ∨ n = 8 := by
  simp only [r4list, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hrow
  omega

variable {C : Type*} [Fintype C] [AddCommGroup C]

/-- a `P`-saturated `B` makes `P` stabilise `2T + kB` -/
theorem stab_of_sat {B T : Finset C} {k : ℕ} (hk : 1 ≤ k) (hne : (2 • T + k • B).Nonempty) {p : C}
    (h : ∀ b ∈ B, b + p ∈ B) : p ∈ (2 • T + k • B).addStab := by
  rw [Finset.mem_addStab hne]
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_vadd_finset.1 hz
    obtain ⟨t, ht, w, hw, rfl⟩ := Finset.mem_add.1 hs
    rw [show k = (k - 1) + 1 by omega, succ_nsmul] at hw
    obtain ⟨x, hx, b, hb, rfl⟩ := Finset.mem_add.1 hw
    refine Finset.mem_add.2 ⟨t, ht, x + (b + p), ?_, by simp only [vadd_eq_add]; abel⟩
    rw [show k = (k - 1) + 1 by omega, succ_nsmul]
    exact Finset.mem_add.2 ⟨x, hx, b + p, h b hb, rfl⟩
  · rw [Finset.card_vadd_finset]

/-- **reduction**: the rows of `r4list` collapse to `n = 6`, `[C:P] = 8`, `P = L ⊆ B`, `r = 2|P|`, `|B̄| = 3`,
`T ⊆ P`, `4x̄ = γ̄` for `x ∈ B ∖ P`, `γ̄ ≠ 0` -/
theorem rank4_reduce [IsAddCyclic C] {n : ℕ} {B T W : Finset C} {γ : C}
    (hrow : (n, Fintype.card C, B.card) ∈ r4list)
    (h0B : (0 : C) ∈ B) (hTB : T ⊆ B) (hT1 : T.card = 1)
    (hγ : γ ∉ 2 • T + (n - 2) • B) (hst : (2 • T + (n - 2) • B).addStab = {0})
    (hidx : ∀ S : AddSubgroup C, γ ∉ S → n + 2 ≤ S.index)
    (hW0 : (0 : C) ∈ W) (hWB : W ⊆ B)
    (hj : (if Fintype.card C = 24 then 3 else 2) ≤ W.addStab.card - B.card % W.addStab.card) :
    n = 6 ∧ ∃ P : AddSubgroup C, P.index = 8 ∧ B.card = 2 * Nat.card P ∧ 2 ≤ Nat.card P ∧
      (∀ x ∈ P, x ∈ B) ∧ (∀ τ ∈ T, τ ∈ P) ∧ (img B P).card = 3 ∧
      (∀ x ∈ B, x ∉ P → 4 • (x : C ⧸ P) = (γ : C ⧸ P)) := by
  have hn := r4list_n hrow
  have hn6 : 6 ≤ n := by omega
  have hWne : W.Nonempty := ⟨0, hW0⟩
  set L := stabQ W with hLdef
  have hLB : ∀ x ∈ L, x ∈ B := fun x hx => hWB (stabQ_sub hW0 hx)
  have hLcard : Nat.card L = W.addStab.card := card_stabQ hWne
  have hT : T.Nonempty := Finset.card_pos.1 (by omega)
  have hBne : B.Nonempty := ⟨0, h0B⟩
  have hsub := selG_sub (T := T) (A := B) (L := L) hLB (n - 3)
  rw [show n - 3 + 1 = n - 2 by omega] at hsub
  have hγS : γ ∉ selG T B (n - 3) L := fun h => hγ (hsub h)
  obtain ⟨hLP, hγ', hst', hL1⟩ := select_G hT hBne hγS
  set P := stabQ (selG T B (n - 3) L) with hPdef
  have hPm : Nat.card P * P.index = Fintype.card C := by
    rw [AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]
  have hT'1 : (img T P).card = 1 := by
    have h1 : (img T P).card ≤ 1 := hT1 ▸ Finset.card_image_le
    have h2 : 0 < (img T P).card := Finset.card_pos.2 (hT.image _)
    omega
  rw [hT'1] at hL1
  have hcardQ : Nat.card (C ⧸ P) = P.index := rfl
  -- `m ≥ n`
  have hm : n ≤ P.index := by
    by_cases hγP : γ ∈ P
    · have hg0 : (γ : C ⧸ P) = 0 := (QuotientAddGroup.eq_zero_iff γ).2 hγP
      by_contra hlt; push Not at hlt
      have hB2 : (img B P).card ≤ 2 := by
        by_contra h; push Not at h
        have : (n - 3) * 2 ≤ (n - 3) * ((img B P).card - 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hB2' : 2 ≤ (img B P).card := by
        have h0 : (0 : C ⧸ P) ∈ img B P := Finset.mem_image_of_mem _ h0B
        by_contra h; push Not at h
        have hB1 : img B P = {0} := by
          apply Finset.eq_singleton_iff_unique_mem.2 ⟨h0, fun x hx => ?_⟩
          have := Finset.card_le_one.1 (by omega) x hx 0 h0; exact this
        obtain ⟨τ, hτ⟩ := hT
        have hτ0 : (τ : C ⧸ P) = 0 := by
          have := Finset.mem_image_of_mem (fun x : C => (x : C ⧸ P)) (hTB hτ)
          have h' : (τ : C ⧸ P) ∈ img B P := this
          rw [hB1] at h'; exact Finset.mem_singleton.1 h'
        apply hγ'
        rw [hg0]
        refine Finset.mem_add.2 ⟨0, ?_, 0, zero_mem_nsmul' h0 _, add_zero 0⟩
        rw [two_nsmul]
        have hτ' : (0 : C ⧸ P) ∈ img T P := by rw [← hτ0]; exact Finset.mem_image_of_mem _ hτ
        exact Finset.mem_add.2 ⟨0, hτ', 0, hτ', add_zero 0⟩
      have hBc : (img B P).card = 2 := by omega
      have : (n - 3) * 1 ≤ (n - 3) * ((img B P).card - 1) := Nat.mul_le_mul_left _ (by omega)
      have h0 : (0 : C ⧸ P) ∈ img B P := Finset.mem_image_of_mem _ h0B
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show ((img B P).erase 0).card = 1 by
        rw [Finset.card_erase_of_mem h0, hBc])
      have hyB : y ∈ img B P := Finset.mem_of_mem_erase (hy ▸ Finset.mem_singleton_self y)
      have hBy : ∀ z ∈ img B P, z = 0 ∨ z = y := by
        intro z hz
        by_cases hz0 : z = 0
        · exact Or.inl hz0
        · right; have : z ∈ (img B P).erase 0 := Finset.mem_erase.2 ⟨hz0, hz⟩
          rw [hy] at this; exact Finset.mem_singleton.1 this
      obtain ⟨τ, hτ⟩ := hT
      have hτ' : (τ : C ⧸ P) ∈ img T P := Finset.mem_image_of_mem _ hτ
      have hτB : (τ : C ⧸ P) ∈ img B P := Finset.mem_image_of_mem _ (hTB hτ)
      have hmem : ∀ i ≤ n - 3, 2 • (τ : C ⧸ P) + i • y ∈ 2 • img T P + (n - 3) • img B P := by
        intro i hi
        refine Finset.mem_add.2 ⟨2 • (τ : C ⧸ P), ?_, i • y, nsmul_mem_pair h0 hyB (n - 3) i hi, rfl⟩
        rw [two_nsmul, two_nsmul]; exact Finset.mem_add.2 ⟨_, hτ', _, hτ', rfl⟩
      rcases hBy _ hτB with h | h
      · apply hγ'; rw [hg0]
        have := hmem 0 (Nat.zero_le _); rwa [h, smul_zero, zero_smul, add_zero] at this
      · apply hγ'; rw [hg0]
        have := hmem (n - 3) le_rfl
        have hz : P.index • y = 0 := by rw [← hcardQ]; exact card_nsmul_eq_zero'
        rwa [h, ← add_nsmul, show 2 + (n - 3) = P.index by omega, hz] at this
    · exact (hidx P hγP).trans' (by omega)
  have hjP : W.addStab.card ∣ Nat.card P := hLcard ▸ AddSubgroup.card_dvd_of_le hLP
  have hjr : W.addStab.card ≤ B.card := Finset.card_le_card ((stab_sub hW0).trans hWB)
  obtain ⟨hPj, hrP, hmn⟩ := r4_arith hrow hPm hm hjP hjr hj
  have hj2 : 2 ≤ W.addStab.card := by
    have := Nat.sub_le W.addStab.card (B.card % W.addStab.card); split_ifs at hj <;> omega
  have hLeq : L = P := AddSubgroup.eq_of_le_of_card_ge hLP (by rw [hLcard, hPj])
  -- `|B̄| = 3`
  have hle := card_le_img B P
  have hB3 : 3 ≤ (img B P).card := by
    by_contra h; push Not at h
    have hc : B.card = Nat.card P * (img B P).card := by
      interval_cases hc : (img B P).card <;> [omega; omega; omega]
    have hS : (2 • T + (n - 2) • B).Nonempty := (hT.nsmul).add hBne.nsmul
    have hall : ∀ p ∈ P, p = 0 := by
      intro p hp
      have := stab_of_sat (T := T) (k := n - 2) (by omega) hS (fun b hb => sat_of_card hc hb hp)
      rw [hst] at this; exact Finset.mem_singleton.1 this
    have : Nat.card P ≤ 1 := by
      rw [← card_subF]; apply Finset.card_le_one.2
      intro x hx y hy; rw [hall x (mem_subF.1 hx), hall y (mem_subF.1 hy)]
    omega
  have hn6' : n = 6 := by
    rcases hn with ⟨h, -⟩ | h | h
    · exact h
    · subst h; exfalso
      have : 4 * 2 ≤ 4 * ((img B P).card - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    · subst h; exfalso
      have : 5 * 2 ≤ 5 * ((img B P).card - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  subst hn6'
  have hB3' : (img B P).card = 3 := by
    have : 3 * ((img B P).card - 1) ≤ 6 := by omega
    omega
  have hP8 : P.index = 8 := hmn
  refine ⟨rfl, P, hP8, hrP, by omega, fun x hx => hLB x (hLeq ▸ hx), ?_⟩
  -- `2γ̄ = 0`
  have hγ2 : 2 • (γ : C ⧸ P) = 0 := by
    let S := nsmulPre P 2
    have hS : ∀ x, 4 • x ∈ S := fun x => by
      show 2 • (4 • x) ∈ P
      rw [← mul_nsmul', show 2 * 4 = P.index by omega]; exact AddSubgroup.nsmul_index_mem P x
    have hSi := Nat.le_of_dvd (by norm_num) (index_dvd_of_nsmul S 4 hS)
    have hγS : γ ∈ S := by
      by_contra h; have := hidx S h; omega
    have : 2 • γ ∈ P := hγS
    rw [← QuotientAddGroup.mk_nsmul]; exact (QuotientAddGroup.eq_zero_iff _).2 this
  -- `B̄ = {0, b₁, b₂}`, `T = {τ}`
  have h0 : (0 : C ⧸ P) ∈ img B P := Finset.mem_image_of_mem _ h0B
  obtain ⟨b1, b2, h12, hb⟩ := Finset.card_eq_two.1 (show ((img B P).erase 0).card = 2 by
    rw [Finset.card_erase_of_mem h0, hB3'])
  have hb1 : b1 ∈ (img B P).erase 0 := by rw [hb]; simp
  have hb2 : b2 ∈ (img B P).erase 0 := by rw [hb]; simp
  have hBx : ∀ z ∈ img B P, z ≠ 0 → z = b1 ∨ z = b2 := by
    intro z hz hz0
    have : z ∈ (img B P).erase 0 := Finset.mem_erase.2 ⟨hz0, hz⟩
    rw [hb] at this; simpa using this
  obtain ⟨τ, hτ⟩ := Finset.card_eq_one.1 hT1
  have hτT : τ ∈ T := by rw [hτ]; exact Finset.mem_singleton_self τ
  have hτ' : (τ : C ⧸ P) ∈ img T P := Finset.mem_image_of_mem _ hτT
  have hτB : (τ : C ⧸ P) ∈ img B P := Finset.mem_image_of_mem _ (hTB hτT)
  have ht0 : (τ : C ⧸ P) = 0 ∨ (τ : C ⧸ P) = b1 ∨ (τ : C ⧸ P) = b2 := by
    by_cases h : (τ : C ⧸ P) = 0
    · exact Or.inl h
    · exact Or.inr (hBx _ hτB h)
  have hg : ∀ i j : ℕ, i + j ≤ 3 → (γ : C ⧸ P) ≠ 2 • (τ : C ⧸ P) + i • b1 + j • b2 := by
    intro i j hij h
    apply hγ'
    rw [h, add_assoc]
    refine Finset.mem_add.2 ⟨2 • (τ : C ⧸ P), ?_, i • b1 + j • b2,
      nsmul_mem_triple h0 (Finset.mem_of_mem_erase hb1) (Finset.mem_of_mem_erase hb2) 3 i j hij, rfl⟩
    rw [two_nsmul, two_nsmul]; exact Finset.mem_add.2 ⟨_, hτ', _, hτ', rfl⟩
  haveI : IsAddCyclic (C ⧸ P) := isAddCyclic_of_surjective (QuotientAddGroup.mk' P)
    (QuotientAddGroup.mk'_surjective P)
  obtain ⟨hτ0, h4b1, h4b2, -⟩ := z8_cyc (by rw [hcardQ, hP8]) (Finset.ne_of_mem_erase hb1)
    (Finset.ne_of_mem_erase hb2) h12 ht0 hγ2 hg
  refine ⟨?_, hB3', ?_⟩
  · intro x hx
    rw [hτ] at hx; rw [Finset.mem_singleton.1 hx]
    exact (QuotientAddGroup.eq_zero_iff τ).1 hτ0
  · intro x hx hxP
    have hx0 : (x : C ⧸ P) ≠ 0 := fun h => hxP ((QuotientAddGroup.eq_zero_iff x).1 h)
    rcases hBx _ (Finset.mem_image_of_mem _ hx) hx0 with h | h <;> rw [h]
    · exact h4b1
    · exact h4b2

theorem nsmul_card_mem {P : AddSubgroup C} {z : C} (hz : z ∈ P) : Nat.card P • z = 0 := by
  have h := congrArg (fun w : P => (w : C)) (card_nsmul_eq_zero' (G := P) (x := ⟨z, hz⟩))
  simpa only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] using h

theorem filter_mem_eq {B : Finset C} {P : AddSubgroup C} (hPB : ∀ x ∈ P, x ∈ B) :
    B.filter (· ∈ P) = subF P := by
  ext x; simp only [Finset.mem_filter, mem_subF]; exact ⟨fun h => h.2, fun h => ⟨hPB x h, h⟩⟩

theorem card_filter_not_mem {B : Finset C} {P : AddSubgroup C} (hPB : ∀ x ∈ P, x ∈ B) :
    (B.filter (· ∉ P)).card + Nat.card P = B.card := by
  rw [← card_subF, ← filter_mem_eq hPB, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := B) (fun x : C => x ∈ P)

/-- `J = 24`: `γ ∈ 2T + 4B` -/
theorem r4_fin24 {B T : Finset C} {γ : C} {P : AddSubgroup C} (h0B : (0 : C) ∈ B) (hBc : B.card = 6)
    (hP3 : Nat.card P = 3) (hPB : ∀ x ∈ P, x ∈ B) (hTP : ∀ τ ∈ T, τ ∈ P) (hT : T.Nonempty)
    (hB3 : (img B P).card = 3) (h4 : ∀ x ∈ B, x ∉ P → 4 • (x : C ⧸ P) = (γ : C ⧸ P)) :
    γ ∈ 2 • T + 4 • B := by
  have hs0 := card_filter_not_mem hPB
  set s := B.filter (· ∉ P)
  have hs : s.card = 3 := by omega
  have h0 : (0 : C ⧸ P) ∈ img B P := Finset.mem_image_of_mem _ h0B
  have ht : ((img B P).erase 0).card = 2 := by rw [Finset.card_erase_of_mem h0, hB3]
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := s) (t := (img B P).erase 0) (f := fun z : C => (z : C ⧸ P)) (by omega) (by
      intro z hz
      have hz' := Finset.mem_filter.1 hz
      exact Finset.mem_erase.2 ⟨fun h => hz'.2 ((QuotientAddGroup.eq_zero_iff z).1 h),
        Finset.mem_image_of_mem _ hz'.1⟩)
  have hx' := Finset.mem_filter.1 hx
  have hy' := Finset.mem_filter.1 hy
  set l := y - x with hl
  have hlP : l ∈ P := by
    have := (QuotientAddGroup.eq).1 hfxy
    rwa [show -x + y = y - x by abel] at this
  have hl0 : l ≠ 0 := fun h => hxy (by rw [hl, sub_eq_zero] at h; exact h.symm)
  have h3l : 3 • l = 0 := hP3 ▸ nsmul_card_mem hlP
  have hll0 : l + l ≠ 0 := by
    intro h; apply hl0
    have : 3 • l = l + (l + l) := by rw [succ_nsmul, two_nsmul, add_comm]
    rw [h, add_zero] at this; rw [← this, h3l]
  have hllx : l + l ≠ l := fun h => hl0 (by simpa using h)
  have hsubP : subF P = {0, l, l + l} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_subF]
      rcases hz with rfl | rfl | rfl
      · exact P.zero_mem
      · exact hlP
      · exact P.add_mem hlP hlP
    · rw [card_subF, hP3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simpa using hllx.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hl0.symm, hll0.symm⟩
  obtain ⟨τ, hτ⟩ := hT
  have hτP := hTP τ hτ
  have hz : γ - 2 • τ - 4 • x ∈ P := by
    have h1 : (γ : C ⧸ P) = ((4 • x : C) : C ⧸ P) := by
      rw [QuotientAddGroup.mk_nsmul]; exact (h4 x hx'.1 hx'.2).symm
    have h2 := (QuotientAddGroup.eq).1 h1.symm
    have h3 := P.sub_mem h2 (P.nsmul_mem hτP 2)
    rwa [show -(4 • x) + γ - 2 • τ = γ - 2 • τ - 4 • x by abel] at h3
  have hzm : γ - 2 • τ - 4 • x ∈ ({0, l, l + l} : Finset C) := by rw [← hsubP]; exact mem_subF.2 hz
  have h2τ : 2 • τ ∈ 2 • T := by rw [two_nsmul, two_nsmul]; exact Finset.mem_add.2 ⟨τ, hτ, τ, hτ, rfl⟩
  have hw : ∀ i, i ≤ 4 → (4 - i) • x + i • y ∈ 4 • B := fun i hi =>
    nsmul_mem_triple h0B hx'.1 hy'.1 4 (4 - i) i (by omega)
  have hyx : y = x + l := by rw [hl]; abel
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
  rcases hzm with h | h | h
  · refine Finset.mem_add.2 ⟨_, h2τ, _, hw 0 (by norm_num), ?_⟩
    rw [sub_sub, sub_eq_zero] at h; rw [h]; simp only [zero_smul, add_zero]
  · refine Finset.mem_add.2 ⟨_, h2τ, _, hw 1 (by norm_num), ?_⟩
    rw [sub_sub, sub_eq_iff_eq_add] at h; rw [h, hyx]; simp only [one_smul]
    rw [show (4 - 1 : ℕ) = 3 by norm_num, show (4 : ℕ) = 3 + 1 by norm_num, succ_nsmul]; abel
  · refine Finset.mem_add.2 ⟨_, h2τ, _, hw 2 (by norm_num), ?_⟩
    rw [sub_sub, sub_eq_iff_eq_add] at h; rw [h, hyx]
    rw [show (4 - 2 : ℕ) = 2 by norm_num, show (4 : ℕ) = 2 + 2 by norm_num, add_nsmul]
    simp only [two_nsmul]; abel

/-- `J = 16`: `B = {0,p,u,v}`, `T ⊆ {0,p}`, `u+p, v+p ∉ B` -/
theorem r4_fin16 {B T : Finset C} {P : AddSubgroup C} (h0B : (0 : C) ∈ B) (hBc : B.card = 4)
    (hP2 : Nat.card P = 2) (hPB : ∀ x ∈ P, x ∈ B) (hTP : ∀ τ ∈ T, τ ∈ P) (hB3 : (img B P).card = 3) :
    ∃ p u v : C, B = {0, p, u, v} ∧ p ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u ≠ p ∧ v ≠ p ∧
      T ⊆ {0, p} ∧ u + p ∉ B ∧ v + p ∉ B := by
  -- `P = {0, p}`
  have hsP : (subF P).card = 2 := by rw [card_subF, hP2]
  have h0P : (0 : C) ∈ subF P := mem_subF.2 P.zero_mem
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (show ((subF P).erase 0).card = 1 by
    rw [Finset.card_erase_of_mem h0P, hsP])
  have hpe : p ∈ (subF P).erase 0 := by rw [hp]; exact Finset.mem_singleton_self p
  have hp0 : p ≠ 0 := Finset.ne_of_mem_erase hpe
  have hpP : p ∈ P := mem_subF.1 (Finset.mem_of_mem_erase hpe)
  have hP : ∀ z ∈ P, z = 0 ∨ z = p := by
    intro z hz
    by_cases h : z = 0
    · exact Or.inl h
    · right
      have : z ∈ (subF P).erase 0 := Finset.mem_erase.2 ⟨h, mem_subF.2 hz⟩
      rw [hp] at this; exact Finset.mem_singleton.1 this
  -- `B ∖ P = {u, v}`
  have hs0 := card_filter_not_mem hPB
  obtain ⟨u, v, huv, hs⟩ := Finset.card_eq_two.1 (show (B.filter (· ∉ P)).card = 2 by omega)
  have hu : u ∈ B.filter (· ∉ P) := by rw [hs]; simp
  have hv : v ∈ B.filter (· ∉ P) := by rw [hs]; simp
  obtain ⟨huB, huP⟩ := Finset.mem_filter.1 hu
  obtain ⟨hvB, hvP⟩ := Finset.mem_filter.1 hv
  have hBeq : B = {0, p, u, v} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxP : x ∈ P
      · rcases hP x hxP with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have : x ∈ B.filter (· ∉ P) := Finset.mem_filter.2 ⟨hx, hxP⟩
        rw [hs] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact Or.inr (Or.inr this)
    · rintro (rfl | rfl | rfl | rfl)
      · exact h0B
      · exact hPB _ hpP
      · exact huB
      · exact hvB
  have hu0 : u ≠ 0 := fun h => huP (h ▸ P.zero_mem)
  have hv0 : v ≠ 0 := fun h => hvP (h ▸ P.zero_mem)
  have hup : u ≠ p := fun h => huP (h ▸ hpP)
  have hvp : v ≠ p := fun h => hvP (h ▸ hpP)
  have hp' : (p : C ⧸ P) = 0 := (QuotientAddGroup.eq_zero_iff p).2 hpP
  -- `ū ≠ v̄`
  have huv' : (u : C ⧸ P) ≠ (v : C ⧸ P) := by
    intro h
    have : img B P ⊆ {0, (u : C ⧸ P)} := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      rw [hBeq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl hp'
      · exact Or.inr rfl
      · exact Or.inr h.symm
    have := Finset.card_le_card this
    have := Finset.card_insert_le (0 : C ⧸ P) {(u : C ⧸ P)}
    rw [Finset.card_singleton] at this
    omega
  have hnot : ∀ w w' : C, w ∉ P → w + p ∈ B → (w + p = w ∨ w + p = w') → (w : C ⧸ P) ≠ w' → False := by
    intro w w' _ _ h hq
    rcases h with h | h
    · exact hp0 (by simpa using h)
    · apply hq; rw [← h, QuotientAddGroup.mk_add, hp', add_zero]
  have hfil : ∀ w : C, w ∉ P → w + p ∈ B → w + p = u ∨ w + p = v := by
    intro w hwP h
    have hwp : w + p ∉ P := fun h' => hwP (by simpa using P.sub_mem h' hpP)
    have : w + p ∈ B.filter (· ∉ P) := Finset.mem_filter.2 ⟨h, hwp⟩
    rw [hs] at this; simpa using this
  refine ⟨p, u, v, hBeq, hp0, hu0, hv0, huv, hup, hvp, ?_,
    fun h => hnot u v huP h (hfil u huP h) huv', fun h => hnot v u hvP h ((hfil v hvP h).symm) huv'.symm⟩
  intro τ hτ
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact hP τ (hTP τ hτ)

/-- **rank four/six, combinatorial part**: only `(6, 16, 4)` survives, with `B = {0,p,u,v}`, `T ⊆ {0,p}`,
`u+p, v+p ∉ B` -/
theorem rank4_comb [IsAddCyclic C] {n : ℕ} {B T W : Finset C} {γ : C}
    (hrow : (n, Fintype.card C, B.card) ∈ r4list)
    (h0B : (0 : C) ∈ B) (hTB : T ⊆ B) (hT1 : T.card = 1)
    (hγ : γ ∉ 2 • T + (n - 2) • B) (hst : (2 • T + (n - 2) • B).addStab = {0})
    (hidx : ∀ S : AddSubgroup C, γ ∉ S → n + 2 ≤ S.index)
    (hW0 : (0 : C) ∈ W) (hWB : W ⊆ B)
    (hj : (if Fintype.card C = 24 then 3 else 2) ≤ W.addStab.card - B.card % W.addStab.card) :
    n = 6 ∧ Fintype.card C = 16 ∧ ∃ p u v : C, B = {0, p, u, v} ∧ p ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
      u ≠ p ∧ v ≠ p ∧ T ⊆ {0, p} ∧ u + p ∉ B ∧ v + p ∉ B := by
  obtain ⟨rfl, P, hP8, hBP, hP2, hPB, hTP, hB3, h4⟩ :=
    rank4_reduce hrow h0B hTB hT1 hγ hst hidx hW0 hWB hj
  have hJ : Nat.card P * 8 = Fintype.card C := by
    rw [← hP8, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]
  have hT : T.Nonempty := Finset.card_pos.1 (by omega)
  rcases r4list_n hrow with ⟨-, h16 | h24⟩ | h | h
  · refine ⟨rfl, h16, r4_fin16 h0B (by omega) (by omega) hPB hTP hB3⟩
  · exact absurd (r4_fin24 h0B (by omega) (by omega) hPB hTP hT hB3 h4) hγ
  · omega
  · omega

/-- `rank4_comb` for an arbitrary `DecidableEq` instance (e.g. the one of a quotient group) -/
theorem rank4_comb' [IsAddCyclic C] [inst : DecidableEq C] {n : ℕ} {B T W : Finset C} {γ : C}
    (hrow : (n, Fintype.card C, B.card) ∈ r4list)
    (h0B : (0 : C) ∈ B) (hTB : T ⊆ B) (hT1 : T.card = 1)
    (hγ : γ ∉ 2 • T + (n - 2) • B) (hst : (2 • T + (n - 2) • B).addStab = {0})
    (hidx : ∀ S : AddSubgroup C, γ ∉ S → n + 2 ≤ S.index)
    (hW0 : (0 : C) ∈ W) (hWB : W ⊆ B)
    (hj : (if Fintype.card C = 24 then 3 else 2) ≤ W.addStab.card - B.card % W.addStab.card) :
    n = 6 ∧ Fintype.card C = 16 ∧ ∃ p u v : C, B = {0, p, u, v} ∧ p ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
      u ≠ p ∧ v ≠ p ∧ T ⊆ {0, p} ∧ u + p ∉ B ∧ v + p ∉ B := by
  obtain rfl : inst = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  exact rank4_comb hrow h0B hTB hT1 hγ hst hidx hW0 hWB hj

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.rank4_comb'
