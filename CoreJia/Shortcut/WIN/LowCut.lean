module
public import Shortcut.W8LOW.Low.LowI

@[expose] public section


/-! # P7: ℓ-free copies of W8LOW's 8.56 cores (prop:cj-lowcut (i), (ii)), for ordinary window input

Copied (main-session approval, 2026-12-16) from
* `Shortcut.W8LOW.Low.lowcut_i_core`  (CoreJia/Shortcut/W8LOW/Low/LowI.lean),
* `Shortcut.W8LOW.Low.orders_of`, `Shortcut.W8LOW.Low.lowcut_ii_core` (CoreJia/Shortcut/W8LOW/Low/LowII.lean).

The only change: the layered prime `ℓ` and its clauses `hℓ`, `hℓp`, `hvert` are removed, and the prime-power rule
`hpp` (`… ∧ (m.Prime → m = ℓ)`) becomes `… ∧ ¬ m.Prime`. In the originals `ℓ` is used only in the prime branch of
`hpp` (with `hvert`); that branch is now absurd, so the proofs are the originals with that branch deleted.
For ordinary input `¬ m.Prime` holds since every `ν`-avoiding index has a factor `p^e ≥ n+2` with `e ≥ 2`
(`WindowInput.ppow`). Everything else (`select_A`, `L4_bound`, `lowcut_int`, `s8_table`, `rank_two/three/four`, …)
is W8LOW's class-level material, used unchanged. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low

namespace Shortcut.WIN.LowCut

/-- ℓ-free copy of `Shortcut.W8LOW.Low.orders_of` (its non-prime branch). -/
theorem orders_of_free {n I : ℕ} (hn6 : 6 ≤ n) (hn7 : n ≤ 7) (hI0 : 0 < I) (hI24 : I ≤ 24)
    (hpp : ∃ m, m ∣ I ∧ n + 2 ≤ m ∧ IsPrimePow m ∧ ¬ m.Prime) : I ∈ orders n := by
  obtain ⟨m, hmI, hm, hmpp, hmp⟩ := hpp
  have hmle : m ≤ I := Nat.le_of_dvd hI0 hmI
  have h8 := pp_small (by omega) (by omega) hmpp hmp
  unfold orders
  rcases (show n = 6 ∨ n = 7 by omega) with rfl | rfl <;> simp only [if_true, show (7 : ℕ) ≠ 6 by norm_num,
    if_false, List.mem_cons, List.not_mem_nil, or_false] <;>
  rcases h8 with rfl | rfl | rfl <;> omega

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

/-- ℓ-free copy of `Shortcut.W8LOW.Low.lowcut_i_core`. -/
theorem lowcut_i_core_free (C : Clock Ω ν σ a d) [IsAddCyclic Q] {n : ℕ} (hn8 : 8 ≤ n)
    (hnd : (n : ℝ) * d ≤ 1)
    (hgen : AddSubgroup.closure ((At Ω d : Finset Q) : Set Q) = ⊤)
    (hidx : ∀ K : AddSubgroup Q, ν ∉ K → n + 2 ≤ K.index)
    (hf : d / (n + 3) < prefixMass Ω d)
    (hL3 : ∀ U : AddSubgroup Q, σ ∈ U → d / 2 < phi Ω d U 0 →
      n + 3 ≤ (actSet Ω d U).card ∨
        ((n : ℝ) + 1) * (n + 2) < 2 * ((n + 3) * ((actSet Ω d U).card : ℝ) - U.index))
    (hpp : ∀ K : AddSubgroup Q, ν ∉ K → ∃ m, m ∣ K.index ∧ n + 2 ≤ m ∧ IsPrimePow m ∧ ¬ m.Prime)
    (hsel : ∃ U : AddSubgroup Q, ∃ T : Finset (Q ⧸ U), σ ∈ U ∧ T ⊆ actSet Ω d U ∧ T.Nonempty ∧
      (∀ c, HalfFull Ω a d U c → c ∈ T) ∧
      (ν : Q ⧸ U) ∉ 2 • T + (n - 2) • actSet Ω d U ∧
      (2 • T + (n - 2) • actSet Ω d U).addStab = {0} ∧
      (n - 2) * ((actSet Ω d U).card - 1) + 2 * T.card ≤ U.index ∧
      (U.index : ℝ) * prefixMass Ω d ≤ ((actSet Ω d U).card + eD Ω a d U) * d / 2) : False := by
  have hd : 0 < d := C.ha.trans_le C.had
  obtain ⟨U, T, hσU, hTB, hT, hhalf, hγ, hst, hL1, hL2⟩ := hsel
  set B := actSet Ω d U with hBdef
  haveI : IsAddCyclic (Q ⧸ U) := isAddCyclic_of_surjective (QuotientAddGroup.mk' U)
    (QuotientAddGroup.mk'_surjective U)
  have hJc : Fintype.card (Q ⧸ U) = U.index := by
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hJpos : 0 < U.index := Nat.pos_of_ne_zero (AddSubgroup.index_ne_zero_of_finite (H := U))
  have h0B : (0 : Q ⧸ U) ∈ B := mem_actSet.2 (zero_active C)
  -- generation and indices on the quotient
  have hgen' : AddSubgroup.closure (B : Set (Q ⧸ U)) = ⊤ := by
    have hB : B = img (At Ω d) U := actSet_eq_cls C.adm U d
    have : (B : Set (Q ⧸ U)) = (QuotientAddGroup.mk' U) '' ((At Ω d : Finset Q) : Set Q) := by
      rw [hB]; unfold img; rw [Finset.coe_image]; rfl
    rw [this, ← AddMonoidHom.map_closure, hgen]
    exact AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective U)
  have hidx' : ∀ S : AddSubgroup (Q ⧸ U), (ν : Q ⧸ U) ∉ S → n + 2 ≤ S.index := by
    intro S hS
    rw [← AddSubgroup.index_comap_of_surjective S (QuotientAddGroup.mk'_surjective U)]
    exact hidx _ (by simpa using hS)
  set r := B.card with hr
  set J := U.index with hJ
  set t := T.card with ht
  set e := eD Ω a d U with he
  -- `(n-2)B ≠ C`
  have hfull : (n - 2) • B ≠ univ := by
    intro hu
    obtain ⟨τ, hτ⟩ := hT
    apply hγ
    refine Finset.mem_add.2 ⟨2 • τ, ?_, (ν : Q ⧸ U) - 2 • τ, by rw [hu]; exact mem_univ _, by abel⟩
    rw [two_nsmul, two_nsmul]; exact Finset.mem_add.2 ⟨τ, hτ, τ, hτ, rfl⟩
  -- `r ≥ 2`
  have hr2 : 2 ≤ r := by
    by_contra hlt; push Not at hlt
    have hB0 : B = {0} := by
      apply Finset.eq_singleton_iff_unique_mem.2 ⟨h0B, fun x hx => ?_⟩
      exact Finset.card_le_one.1 (by omega) x hx 0 h0B
    have hbot : (⊤ : AddSubgroup (Q ⧸ U)) = ⊥ := by
      rw [← hgen', hB0, Finset.coe_singleton, AddSubgroup.closure_singleton_zero]
    apply hfull
    apply Finset.eq_univ_of_forall
    intro x
    have : x ∈ (⊥ : AddSubgroup (Q ⧸ U)) := hbot ▸ AddSubgroup.mem_top x
    rw [AddSubgroup.mem_bot] at this; rw [this]; exact zero_mem_nsmul' h0B _
  have ht1 : 1 ≤ t := Finset.card_pos.2 hT
  have htr : t ≤ r := Finset.card_le_card hTB
  have he01 : e ≤ 1 := by rw [he]; unfold eD; split_ifs <;> omega
  -- `J d/(n+3) < J F(d)`
  have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJpos
  have hfJ : (J : ℝ) * d / (n + 3) < J * prefixMass Ω d := by
    rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left hf hJr
  -- (L2), strict
  have hL2s : 2 * J < (r + e) * (n + 3) := by
    have h1 : (J : ℝ) * d / (n + 3) < ((r : ℝ) + e) * d / 2 := hfJ.trans_le hL2
    have h2 : (2 * J : ℝ) < ((r : ℝ) + e) * (n + 3) := by
      rw [div_lt_div_iff₀ hn3 (by norm_num)] at h1
      nlinarith
    exact_mod_cast h2
  -- (L3)
  have hL3' : e = 1 → r < n + 3 → (n + 1) * (n + 2) < 2 * ((n + 3) * r - J) := by
    intro h1 hlt
    have hD : HalfFull Ω a d U 0 ∧ d / 2 < phi Ω d U 0 := by
      rw [he] at h1; unfold eD at h1; split_ifs at h1 with h
      · exact h
    rcases hL3 U hσU hD.2 with h | h
    · have : n + 3 ≤ r := h
      omega
    · have h' : ((n + 1) * (n + 2) + 2 * J : ℝ) < 2 * ((n + 3) * r) := by push_cast; linarith
      have h'' : (n + 1) * (n + 2) + 2 * J < 2 * ((n + 3) * r) := by exact_mod_cast h'
      generalize (n + 3) * r = A at h'' ⊢
      generalize (n + 1) * (n + 2) = P at h'' ⊢
      omega
  -- (L4) with `h = h_*`
  have hL4 : 4 * J < (n + 3) * (r + 2 * t + hstar n r J) ∨ 8 * J < (n + 3) * (3 * r + t) := by
    have hh : ∀ X Y : Finset (Q ⧸ U), (0 : Q ⧸ U) ∈ X → (0 : Q ⧸ U) ∈ Y → X + Y ⊆ B →
        (X + Y).addStab.card - B.card % (X + Y).addStab.card ≤ hstar n r J := by
      intro X Y hX hY hXY
      have hW0 : (0 : Q ⧸ U) ∈ X + Y := Finset.mem_add.2 ⟨0, hX, 0, hY, add_zero 0⟩
      have hLB : (X + Y).addStab ⊆ B := (stab_sub hW0).trans hXY
      have := stab_hstar B (X + Y) h0B hgen' ⟨0, hW0⟩ hLB (n := n) (by omega) (by
        intro hu; apply hfull
        apply Finset.eq_univ_of_forall
        intro x
        have hx : x ∈ (X + Y).addStab + (n - 3) • B := by rw [hu]; exact mem_univ _
        rw [show n - 2 = (n - 3) + 1 by omega, succ_nsmul, add_comm]
        exact Finset.add_subset_add_right hLB hx)
      rwa [hJc] at this
    have h4 := L4_bound C hσU T hhalf hh
    have h5 := (div_lt_iff₀ hn3).1 (hfJ.trans_le h4)
    rcases max_cases ((((actSet Ω d U).card : ℝ) + 2 * T.card + (hstar n r J : ℕ)) / 4)
      ((3 * ((actSet Ω d U).card : ℝ) + T.card) / 8) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm] at h5
    · left
      have h6 : (4 * J : ℝ) * d < (((n : ℝ) + 3) * ((r : ℝ) + 2 * t + hstar n r J)) * d := by
        nlinarith
      have h7 := lt_of_mul_lt_mul_right h6 hd.le
      exact_mod_cast h7
    · right
      have h6 : (8 * J : ℝ) * d < (((n : ℝ) + 3) * (3 * (r : ℝ) + t)) * d := by
        nlinarith
      have h7 := lt_of_mul_lt_mul_right h6 hd.le
      exact_mod_cast h7
  have hrow := lowcut_int hn8 he01 hr2 ht1 htr hL1 hL2s hL3' hL4
  -- the rank cases
  have he0' : e = 0 → ¬ (HalfFull Ω a d U 0 ∧ d / 2 < phi Ω d U 0) := by
    intro h0 hD; rw [he] at h0; unfold eD at h0; rw [if_pos hD] at h0; exact one_ne_zero h0
  have k2 : r = 2 → e = 0 → U.index ≤ n + 2 → False := by
    intro hr2' he0 hJle
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show (B.erase 0).card = 1 by
      rw [Finset.card_erase_of_mem h0B]; omega)
    have hB : actSet Ω d U = {0, y} := by
      rw [← hBdef, ← Finset.insert_erase h0B, hy]
    have hgy : ∀ c : Q ⧸ U, c ∈ AddSubgroup.zmultiples y := by
      intro c
      rw [← closure_pair_eq]
      have := hgen'; rw [hBdef, hB] at this
      rw [Finset.coe_insert, Finset.coe_singleton] at this
      rw [this]; exact AddSubgroup.mem_top c
    exact rank_two C hσU le_rfl (by omega) hnd hB hgy T hTB hT hhalf hγ hidx' hJle
      (fun h => absurd h (by omega)) (he0' he0) hfJ
  have k3 : r = 3 → e = 0 → (n, U.index) ∈ r3list → t ≤ 2 → (2 ≤ t → n = 8 ∧ U.index = 16) →
      U.index ≤ 22 → False := by
    intro hr3 he0 hlist ht2 ht16 hJ22
    -- `γ ≠ 0 ⇒ J = 16`
    have hγ16 : (ν : Q ⧸ U) ≠ 0 → U.index = 16 := by
      intro hg
      have hνU : ν ∉ U := fun h => hg ((QuotientAddGroup.eq_zero_iff ν).2 h)
      obtain ⟨m, hmJ, hm, hmpp, hmp⟩ := hpp U hνU
      have hmle : m ≤ U.index := Nat.le_of_dvd hJpos hmJ
      have h8 := pp_small (by omega) (by omega) hmpp hmp
      have h16 : m = 16 := by omega
      subst h16
      omega
    obtain ⟨u, v, huv, huv'⟩ := Finset.card_eq_two.1 (show (B.erase 0).card = 2 by
      rw [Finset.card_erase_of_mem h0B]; omega)
    have hu : u ∈ B.erase 0 := by rw [huv']; simp
    have hv : v ∈ B.erase 0 := by rw [huv']; simp
    have hB : actSet Ω d U = {0, u, v} := by
      rw [← hBdef, ← Finset.insert_erase h0B, huv']
    have hg3 : AddSubgroup.closure ({0, u, v} : Set (Q ⧸ U)) = ⊤ := by
      have := hgen'; rw [hBdef, hB] at this
      rwa [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at this
    exact rank_three C hσU (Finset.ne_of_mem_erase hu) (Finset.ne_of_mem_erase hv) huv hB hg3 T hTB hhalf
      hγ hst hidx' hlist (fun h => by have := ht16 h; rw [this.1, this.2]) ht2 hγ16 (he0' he0) hfJ
  have k4 : (n, U.index, (actSet Ω d U).card) ∈ r4list → t = 1 → (U.index = 16 → e = 0) → False := by
    intro hrow4 ht1' he16
    exact rank_four C hσU hrow4 T hTB ht1' hhalf hγ hst hidx' (fun h16 => he0' (he16 h16)) hfJ
  rcases hrow with ⟨hn12, hrow⟩ | ⟨-, he0, hr2', -, hJle⟩
  · obtain ⟨he0, ⟨hr2', hJle⟩ | ⟨hr3, hl3, ht2, ht16, hJ22⟩ | ⟨hr4, hl4, ht1'⟩⟩ := rowsI hn8 hn12 hrow
    · exact k2 hr2' he0 hJle
    · exact k3 hr3 he0 hl3 ht2 ht16 hJ22
    · exact k4 (by rw [← hJ, ← hBdef, ← hr]; exact hl4) ht1' (fun _ => he0)
  · exact k2 hr2' he0 hJle

/-- ℓ-free copy of `Shortcut.W8LOW.Low.lowcut_ii_core`. -/
theorem lowcut_ii_core_free (C : Clock Ω ν σ a d) [IsAddCyclic Q] {n : ℕ} (hn6 : 6 ≤ n) (hn7 : n ≤ 7)
    (hnd : (n : ℝ) * d ≤ 1)
    (hgen : AddSubgroup.closure ((At Ω d : Finset Q) : Set Q) = ⊤)
    (hidx : ∀ K : AddSubgroup Q, ν ∉ K → n + 2 ≤ K.index)
    (hf : d / (n + 3) < prefixMass Ω d)
    (hL3 : ∀ U : AddSubgroup Q, σ ∈ U → d / 2 < phi Ω d U 0 →
      n + 3 ≤ (actSet Ω d U).card ∨
        ((n : ℝ) + 1) * (n + 2) < 2 * ((n + 3) * ((actSet Ω d U).card : ℝ) - U.index))
    {H : AddSubgroup Q} (hσH : σ ∈ H) (hy : ∃ y, HalfFull Ω a d H y)
    (hmin : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < H.index → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k)
    (hpp : ∃ m, m ∣ H.index ∧ n + 2 ≤ m ∧ IsPrimePow m ∧ ¬ m.Prime) (hI24 : H.index ≤ 24) :
    False := by
  have hd : 0 < d := C.ha.trans_le C.had
  obtain ⟨U, T, hHU, hTB, hT, hhalf, hγ, hst, hL1, hL2, he1⟩ := select_A C (by omega) hnd hσH hy hmin
  have hσU : σ ∈ U := hHU hσH
  set B := actSet Ω d U with hBdef
  haveI : IsAddCyclic (Q ⧸ U) := isAddCyclic_of_surjective (QuotientAddGroup.mk' U)
    (QuotientAddGroup.mk'_surjective U)
  have hJc : Fintype.card (Q ⧸ U) = U.index := by
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hJpos : 0 < U.index := Nat.pos_of_ne_zero (AddSubgroup.index_ne_zero_of_finite (H := U))
  have h0B : (0 : Q ⧸ U) ∈ B := mem_actSet.2 (zero_active C)
  -- generation and indices on the quotient
  have hgen' : AddSubgroup.closure (B : Set (Q ⧸ U)) = ⊤ := by
    have hB : B = img (At Ω d) U := actSet_eq_cls C.adm U d
    have : (B : Set (Q ⧸ U)) = (QuotientAddGroup.mk' U) '' ((At Ω d : Finset Q) : Set Q) := by
      rw [hB]; unfold img; rw [Finset.coe_image]; rfl
    rw [this, ← AddMonoidHom.map_closure, hgen]
    exact AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective U)
  have hidx' : ∀ S : AddSubgroup (Q ⧸ U), (ν : Q ⧸ U) ∉ S → n + 2 ≤ S.index := by
    intro S hS
    rw [← AddSubgroup.index_comap_of_surjective S (QuotientAddGroup.mk'_surjective U)]
    exact hidx _ (by simpa using hS)
  set r := B.card with hr
  set J := U.index with hJ
  set t := T.card with ht
  set e := eD Ω a d U with he
  -- `(n-2)B ≠ C`
  have hfull : (n - 2) • B ≠ univ := by
    intro hu
    obtain ⟨τ, hτ⟩ := hT
    apply hγ
    refine Finset.mem_add.2 ⟨2 • τ, ?_, (ν : Q ⧸ U) - 2 • τ, by rw [hu]; exact mem_univ _, by abel⟩
    rw [two_nsmul, two_nsmul]; exact Finset.mem_add.2 ⟨τ, hτ, τ, hτ, rfl⟩
  -- `r ≥ 2`
  have hr2 : 2 ≤ r := by
    by_contra hlt; push Not at hlt
    have hB0 : B = {0} := by
      apply Finset.eq_singleton_iff_unique_mem.2 ⟨h0B, fun x hx => ?_⟩
      exact Finset.card_le_one.1 (by omega) x hx 0 h0B
    have hbot : (⊤ : AddSubgroup (Q ⧸ U)) = ⊥ := by
      rw [← hgen', hB0, Finset.coe_singleton, AddSubgroup.closure_singleton_zero]
    apply hfull
    apply Finset.eq_univ_of_forall
    intro x
    have : x ∈ (⊥ : AddSubgroup (Q ⧸ U)) := hbot ▸ AddSubgroup.mem_top x
    rw [AddSubgroup.mem_bot] at this; rw [this]; exact zero_mem_nsmul' h0B _
  have ht1 : 1 ≤ t := Finset.card_pos.2 hT
  have htr : t ≤ r := Finset.card_le_card hTB
  have hJI : J ∣ H.index := AddSubgroup.index_dvd_of_le hHU
  have hIpos : 0 < H.index := Nat.pos_of_ne_zero (AddSubgroup.index_ne_zero_of_finite (H := H))
  have hJ24 : J ≤ 24 := (Nat.le_of_dvd hIpos hJI).trans hI24
  have hI : H.index ∈ orders n := orders_of_free hn6 hn7 hIpos hI24 hpp
  have he01 : e ≤ 1 := by rw [he]; unfold eD; split_ifs <;> omega
  -- `J d/(n+3) < J F(d)`
  have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJpos
  have hfJ : (J : ℝ) * d / (n + 3) < J * prefixMass Ω d := by
    rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left hf hJr
  -- (L2), strict
  have hL2s : 2 * J < (r + e) * (n + 3) := by
    have h1 : (J : ℝ) * d / (n + 3) < ((r : ℝ) + e) * d / 2 := hfJ.trans_le hL2
    have h2 : (2 * J : ℝ) < ((r : ℝ) + e) * (n + 3) := by
      rw [div_lt_div_iff₀ hn3 (by norm_num)] at h1
      nlinarith
    exact_mod_cast h2
  -- (L3)
  have hL3' : e = 1 → r < n + 3 → (n + 1) * (n + 2) < 2 * ((n + 3) * r - J) := by
    intro h1 hlt
    have hD : HalfFull Ω a d U 0 ∧ d / 2 < phi Ω d U 0 := by
      rw [he] at h1; unfold eD at h1; split_ifs at h1 with h
      · exact h
    rcases hL3 U hσU hD.2 with h | h
    · have : n + 3 ≤ r := h
      omega
    · have h' : ((n + 1) * (n + 2) + 2 * J : ℝ) < 2 * ((n + 3) * r) := by push_cast; linarith
      have h'' : (n + 1) * (n + 2) + 2 * J < 2 * ((n + 3) * r) := by exact_mod_cast h'
      generalize (n + 3) * r = A at h'' ⊢
      generalize (n + 1) * (n + 2) = P at h'' ⊢
      omega
  -- (L1) with the fixed-point term for `n = 6`
  have hL1' : (n - 2) * (r - 1) + 2 * t + (if n = 6 then Nat.gcd 2 J else 0) ≤ J := by
    split_ifs with h6
    · obtain ⟨x0, hx0⟩ := two_div U (ν := ν) fun K hK => (hidx K hK).trans' (by omega)
      have hk : n - 2 = 2 * 2 := by omega
      rw [hk] at hγ hst
      have := fix_L1 hT ⟨0, h0B⟩ 2 hst hγ hx0
      rw [hJc] at this
      rw [hk]; omega
    · simpa using hL1
  -- (L4) with `h = h_*`
  have hL4 : 4 * J < (n + 3) * (r + 2 * t + hstar n r J) ∨ 8 * J < (n + 3) * (3 * r + t) := by
    have hh : ∀ X Y : Finset (Q ⧸ U), (0 : Q ⧸ U) ∈ X → (0 : Q ⧸ U) ∈ Y → X + Y ⊆ B →
        (X + Y).addStab.card - B.card % (X + Y).addStab.card ≤ hstar n r J := by
      intro X Y hX hY hXY
      have hW0 : (0 : Q ⧸ U) ∈ X + Y := Finset.mem_add.2 ⟨0, hX, 0, hY, add_zero 0⟩
      have hLB : (X + Y).addStab ⊆ B := (stab_sub hW0).trans hXY
      have := stab_hstar B (X + Y) h0B hgen' ⟨0, hW0⟩ hLB (n := n) (by omega) (by
        intro hu; apply hfull
        apply Finset.eq_univ_of_forall
        intro x
        have hx : x ∈ (X + Y).addStab + (n - 3) • B := by rw [hu]; exact mem_univ _
        rw [show n - 2 = (n - 3) + 1 by omega, succ_nsmul, add_comm]
        exact Finset.add_subset_add_right hLB hx)
      rwa [hJc] at this
    have h4 := L4_bound C hσU T hhalf hh
    have h5 := (div_lt_iff₀ hn3).1 (hfJ.trans_le h4)
    rcases max_cases ((((actSet Ω d U).card : ℝ) + 2 * T.card + (hstar n r J : ℕ)) / 4)
      ((3 * ((actSet Ω d U).card : ℝ) + T.card) / 8) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm] at h5
    · left
      have h6 : (4 * J : ℝ) * d < (((n : ℝ) + 3) * ((r : ℝ) + 2 * t + hstar n r J)) * d := by
        nlinarith
      have h7 := lt_of_mul_lt_mul_right h6 hd.le
      exact_mod_cast h7
    · right
      have h6 : (8 * J : ℝ) * d < (((n : ℝ) + 3) * (3 * (r : ℝ) + t)) * d := by
        nlinarith
      have h7 := lt_of_mul_lt_mul_right h6 hd.le
      exact_mod_cast h7
  -- the integer screen
  have hr18 : r ≤ 18 := by
    have : 4 * (r - 1) ≤ (n - 2) * (r - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hord : (n = 6 ∨ n = 7) → ∃ I ∈ orders n, J ∣ I ∧ (e = 1 → I = J) :=
    fun _ => ⟨H.index, hI, hJI, fun h => by rw [hJ, he1 h]⟩
  have hc : candB n e r J t = true := by
    unfold candB; simp only [decide_eq_true_eq]
    exact ⟨he01, hr2, hr18, ht1, htr, hL1', hL2s, hL3', hord, hL4⟩
  have hrow := s8_table hn6 (by omega) hc
  -- the rank cases
  have he0' : e = 0 → ¬ (HalfFull Ω a d U 0 ∧ d / 2 < phi Ω d U 0) := by
    intro h0 hD; rw [he] at h0; unfold eD at h0; rw [if_pos hD] at h0; exact one_ne_zero h0
  have k2 : r = 2 → e = 0 → U.index ≤ n + 2 → (n = 6 → U.index = 8) → False := by
    intro hr2' he0 hJle hJ6
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show (B.erase 0).card = 1 by
      rw [Finset.card_erase_of_mem h0B]; omega)
    have hB : actSet Ω d U = {0, y} := by
      rw [← hBdef, ← Finset.insert_erase h0B, hy]
    have hgy : ∀ c : Q ⧸ U, c ∈ AddSubgroup.zmultiples y := by
      intro c
      rw [← closure_pair_eq]
      have := hgen'; rw [hBdef, hB] at this
      rw [Finset.coe_insert, Finset.coe_singleton] at this
      rw [this]; exact AddSubgroup.mem_top c
    exact rank_two C hσH hHU hn6 hnd hB hgy T hTB hT hhalf hγ hidx' hJle hJ6 (he0' he0) hfJ
  have k3 : r = 3 → e = 0 → t = 1 → (n, U.index) ∈ r3list → ((ν : Q ⧸ U) ≠ 0 → U.index = 16) → False := by
    intro hr3 he0 ht1' hlist hγ16
    obtain ⟨u, v, huv, huv'⟩ := Finset.card_eq_two.1 (show (B.erase 0).card = 2 by
      rw [Finset.card_erase_of_mem h0B]; omega)
    have hu : u ∈ B.erase 0 := by rw [huv']; simp
    have hv : v ∈ B.erase 0 := by rw [huv']; simp
    have hB : actSet Ω d U = {0, u, v} := by
      rw [← hBdef, ← Finset.insert_erase h0B, huv']
    have hg3 : AddSubgroup.closure ({0, u, v} : Set (Q ⧸ U)) = ⊤ := by
      have := hgen'; rw [hBdef, hB] at this
      rwa [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at this
    exact rank_three C hσU (Finset.ne_of_mem_erase hu) (Finset.ne_of_mem_erase hv) huv hB hg3 T hTB hhalf
      hγ hst hidx' hlist (fun h => by omega) (by omega) hγ16 (he0' he0) hfJ
  have k4 : (n, U.index, (actSet Ω d U).card) ∈ r4list → t = 1 → (U.index = 16 → e = 0) → False := by
    intro hrow4 ht1' he16
    exact rank_four C hσU hrow4 T hTB ht1' hhalf hγ hst hidx' (fun h16 => he0' (he16 h16)) hfJ
  have hγ12 : n = 6 → U.index = 12 → (ν : Q ⧸ U) = 0 := by
    intro h6 h12
    apply gamma_twelve (by rw [Nat.card_eq_fintype_card, hJc]; exact h12)
    intro S hS; have := hidx' S hS; omega
  rcases (show n = 6 ∨ n = 7 by omega) with h6 | h7
  · subst h6
    simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hrow
    rcases hrow with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact k2 h2 h1 (by omega) (fun _ => h3)
    · exact k3 h2 h1 h4 (by rw [← hJ, h3]; simp [r3list]) (fun h => absurd (hγ12 rfl h3) h)
    · exact k4 (by rw [← hJ, ← hBdef, ← hr, h3, h2]; simp [r4list]) h4 (fun _ => h1)
    · exact k4 (by rw [← hJ, ← hBdef, ← hr, h3, h2]; simp [r4list]) h4 (fun h => by omega)
    · omega
    · omega
    · exact k4 (by rw [← hJ, ← hBdef, ← hr, h3, h2]; simp [r4list]) h4 (fun h => by omega)
    · omega
    · omega
  · subst h7
    simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hrow
    rcases hrow with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩
    · exact k2 h2 h1 (by omega) (by omega)
    · exact k2 h2 h1 (by omega) (by omega)
    · exact k2 h2 h1 (by omega) (by omega)
    · exact k4 (by rw [← hJ, ← hBdef, ← hr, h3, h2]; simp [r4list]) h4 (fun h => by omega)
    · omega

end Shortcut.WIN.LowCut

#print axioms Shortcut.WIN.LowCut.lowcut_i_core_free
#print axioms Shortcut.WIN.LowCut.lowcut_ii_core_free
