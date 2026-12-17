module
public import Shortcut.W8LOW.Low.Rank3Aux
public import Shortcut.W8LOW.Low.Growth
public import Shortcut.W8LOW.Low.Rank2Aux

@[expose] public section

-- Shortcut.W8LOW.Low.Rank3Both
section
/-! # W8LOW: rank three, both non-zero classes half-full (`(n,J) = (8,16)`), combinatorial part

`B = {0,u,v}`, `T = {u,v}`, `|C| = 16`, `γ ∉ 2T + 6B`, `Stab(2T+6B) = 0`, `2γ = 0`, `B` generates `C`
⇒ contradiction (Kneser forces `|2B| ≤ 5`, and each coincidence among `0,u,v,2u,u+v,2v` is excluded). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset

namespace Shortcut.W8LOW.Low

variable {C : Type*} [AddCommGroup C] [Fintype C] [DecidableEq C]

theorem two_B_card {u v : C} (h1 : u ≠ 0) (h2 : v ≠ 0) (h3 : u ≠ v) (h4 : 2 • u ≠ 0) (h5 : 2 • v ≠ 0)
    (c1 : u + v ≠ 0) (c2 : u ≠ 2 • v) (c3 : v ≠ 2 • u) (c4 : 2 • u ≠ 2 • v) :
    6 ≤ (({0, u, v} : Finset C) + {0, u, v}).card := by
  simp only [two_nsmul] at h4 h5 c2 c3 c4
  set L : List C := [0, u, v, u + u, u + v, v + v]
  have hsub : L.toFinset ⊆ ({0, u, v} : Finset C) + {0, u, v} := by
    intro x hx
    simp only [L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [Finset.mem_add]
    rcases hx with h | h | h | h | h | h <;> rw [h]
    · exact ⟨0, by simp, 0, by simp, by simp⟩
    · exact ⟨u, by simp, 0, by simp, by simp⟩
    · exact ⟨v, by simp, 0, by simp, by simp⟩
    · exact ⟨u, by simp, u, by simp, rfl⟩
    · exact ⟨u, by simp, v, by simp, rfl⟩
    · exact ⟨v, by simp, v, by simp, rfl⟩
  have n1 : u + u ≠ u := fun h => h1 (by simpa using h)
  have n2 : u + v ≠ u := fun h => h2 (by simpa using h)
  have n3 : u + v ≠ v := fun h => h1 (by simpa using h)
  have n4 : v + v ≠ v := fun h => h2 (by simpa using h)
  have n5 : u + u ≠ u + v := fun h => h3 (by simpa using h)
  have n6 : u + v ≠ v + v := fun h => h3 (by simpa using h)
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    refine ⟨⟨Ne.symm h1, Ne.symm h2, Ne.symm h4, Ne.symm c1, Ne.symm h5⟩, ⟨h3, Ne.symm n1, Ne.symm n2, c2⟩,
      ⟨c3, Ne.symm n3, Ne.symm n4⟩, ⟨n5, c4⟩, n6, by simp⟩
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at this
  simpa [L] using this

theorem rank3_both {u v : C} (h1 : u ≠ 0) (h2 : v ≠ 0) (h3 : u ≠ v) (h4 : 2 • u ≠ 0) (h5 : 2 • v ≠ 0)
    (h16 : Fintype.card C = 16) (hgen : AddSubgroup.closure ({0, u, v} : Set C) = ⊤) {γ : C}
    (hγ2 : 2 • γ = 0) (hγ : γ ∉ 2 • ({u, v} : Finset C) + 6 • ({0, u, v} : Finset C))
    (hst : (2 • ({u, v} : Finset C) + 6 • ({0, u, v} : Finset C)).addStab = {0}) : False := by
  set B : Finset C := {0, u, v}
  set T : Finset C := {u, v}
  set S := 2 • T + 6 • B
  have h0B : (0 : C) ∈ B := by simp [B]
  have huB : u ∈ B := by simp [B]
  have hvB : v ∈ B := by simp [B]
  have huT : u ∈ T := by simp [T]
  have hvT : v ∈ T := by simp [T]
  have hmem : ∀ c ∈ T, ∀ c' ∈ T, ∀ i j, i + j ≤ 6 → c + c' + (i • u + j • v) ∈ S := fun c hc c' hc' i j hij =>
    Finset.mem_add.2 ⟨c + c', by rw [two_nsmul]; exact Finset.mem_add.2 ⟨c, hc, c', hc', rfl⟩, _,
      nsmul_mem_triple h0B huB hvB 6 i j hij, rfl⟩
  have hcard : Nat.card C = 16 := by rw [Nat.card_eq_fintype_card, h16]
  -- `|2B| ≤ 5` by Kneser
  have hTne : T.Nonempty := ⟨u, huT⟩
  have hBne : B.Nonempty := ⟨0, h0B⟩
  have h2B : (B + B).card ≤ 5 := by
    have hK := kneserL [2 • T, B + B, B + B, B + B] (by simp) (by
      intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl | rfl
      · exact hTne.nsmul
      all_goals exact hBne.add hBne)
    have hsum : [2 • T, B + B, B + B, B + B].sum = S := by
      simp only [List.sum_cons, List.sum_nil, add_zero, S]
      rw [show (6 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 by rfl]
      simp only [add_nsmul, one_nsmul]; abel
    rw [hsum, hst] at hK
    have e0 : ∀ X : Finset C, X + {0} = X := fun X => by ext x; simp [Finset.mem_add]
    simp only [e0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
      List.length_nil, Finset.card_singleton] at hK
    have hS : S.card < 16 := by
      rw [← h16]; exact Finset.card_lt_univ_of_notMem hγ
    have hT1 : 1 ≤ (2 • T).card := Finset.card_pos.2 hTne.nsmul
    omega
  -- some coincidence
  by_cases c1 : u + v = 0
  · -- `v = -u`, `u` generates
    have hv : v = -u := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact c1
    have hg := zmultiples_top_of_closure (by rw [hv]; exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples u)) hgen
    rcases two_torsion_sixteen hg hcard hγ2 with h | h
    · apply hγ; rw [h]; have := hmem u huT v hvT 0 0 (by norm_num); simpa [c1] using this
    · apply hγ; rw [h]; have := hmem u huT u huT 6 0 (by norm_num)
      rw [← two_nsmul, zero_nsmul, add_zero, ← add_nsmul] at this; exact this
  by_cases c3 : v = 2 • u
  · have hg := zmultiples_top_of_closure (by rw [c3]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples u) 2) hgen
    have hord : addOrderOf u = 16 := by rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, hcard]
    rcases two_torsion_sixteen hg hcard hγ2 with h | h
    · apply hγ; rw [h]; have := hmem v hvT v hvT 0 6 (by norm_num)
      rw [zero_nsmul, zero_add, ← two_nsmul, ← add_nsmul, c3, ← mul_nsmul'] at this
      rwa [show 8 * 2 = 16 by rfl, ← hord, addOrderOf_nsmul_eq_zero] at this
    · apply hγ; rw [h]; have := hmem u huT u huT 6 0 (by norm_num)
      rw [← two_nsmul, zero_nsmul, add_zero, ← add_nsmul] at this; exact this
  by_cases c2 : u = 2 • v
  · have hgen' : AddSubgroup.closure ({0, v, u} : Set C) = ⊤ := by rw [Set.pair_comm]; exact hgen
    have hg := zmultiples_top_of_closure (by rw [c2]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples v) 2) hgen'
    have hord : addOrderOf v = 16 := by rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, hcard]
    rcases two_torsion_sixteen hg hcard hγ2 with h | h
    · apply hγ; rw [h]; have := hmem u huT u huT 6 0 (by norm_num)
      rw [zero_nsmul, add_zero, ← two_nsmul, ← add_nsmul, c2, ← mul_nsmul'] at this
      rwa [show 8 * 2 = 16 by rfl, ← hord, addOrderOf_nsmul_eq_zero] at this
    · apply hγ; rw [h]; have := hmem v hvT v hvT 0 6 (by norm_num)
      rw [← two_nsmul, zero_nsmul, zero_add, ← add_nsmul] at this; exact this
  by_cases c4 : 2 • u = 2 • v
  · -- `δ = v - u` is a period of `T`, hence of `2T + 6B`
    set δ := v - u
    have hδ0 : δ ≠ 0 := sub_ne_zero.2 (Ne.symm h3)
    have hδ2 : δ + δ = 0 := by
      simp only [δ]; rw [two_nsmul, two_nsmul] at c4
      rw [show v - u + (v - u) = (v + v) - (u + u) by abel, ← c4, sub_self]
    have hTδ : ∀ c ∈ T, δ + c ∈ T := by
      intro c hc
      simp only [T, mem_insert, mem_singleton] at hc ⊢
      rcases hc with h | h <;> rw [h]
      · right; simp only [δ]; abel
      · left; simp only [δ]; rw [two_nsmul, two_nsmul] at c4
        rw [show v - u + v = (v + v) - u by abel, ← c4]; abel
    have hstδ : δ ∈ S.addStab := by
      rw [Finset.mem_addStab (hTne.nsmul.add hBne.nsmul)]
      have hsub : ∀ w : C, (∀ c ∈ T, w + c ∈ T) → w +ᵥ S ⊆ S := by
        intro w hw x hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_vadd_finset.1 hx
        obtain ⟨p, hp, b, hb, rfl⟩ := Finset.mem_add.1 hs
        rw [two_nsmul] at hp
        obtain ⟨c, hc, c', hc', rfl⟩ := Finset.mem_add.1 hp
        refine Finset.mem_add.2 ⟨(w + c) + c', ?_, b, hb, by simp only [vadd_eq_add]; abel⟩
        rw [two_nsmul]; exact Finset.mem_add.2 ⟨w + c, hw c hc, c', hc', rfl⟩
      apply Finset.Subset.antisymm (hsub δ hTδ)
      intro x hx
      have hx' : δ + x ∈ S := hsub δ hTδ (Finset.vadd_mem_vadd_finset hx)
      have : x = δ + (δ + x) := by rw [← add_assoc, hδ2, zero_add]
      rw [this]; exact Finset.vadd_mem_vadd_finset hx'
    rw [hst] at hstδ; exact hδ0 (mem_singleton.1 hstδ)
  have := two_B_card h1 h2 h3 h4 h5 c1 c2 c3 c4
  change 6 ≤ (B + B).card at this
  omega

end Shortcut.W8LOW.Low
end

-- Shortcut.W8LOW.Low.Rank2
section
/-! # W8LOW: the rank-two case of prop:cj-lowcut (class level)

`rank_two`: on the final quotient `C = Q/U` with `B = {0,y}`, `y` generating `C`, `γ ∉ 2T + (n-2)B`, every
`γ`-avoiding subgroup of `C` of index `≥ n+2`, `[Q:U] ≤ n+2` (`= 8` if `n = 6`), `e = 0` and `f > d/(n+3)`:
contradiction.  (Paper: sec/08 "秩二", with W2's fix `J ≥ n+1`.) -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Set Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

theorem rank_two (C : Clock Ω ν σ a d) {H U : AddSubgroup Q} (hσH : σ ∈ H) (hHU : H ≤ U)
    {n : ℕ} (hn6 : 6 ≤ n) (hnd : (n : ℝ) * d ≤ 1)
    {y : Q ⧸ U} (hB : actSet Ω d U = {0, y}) (hgen : ∀ c : Q ⧸ U, c ∈ AddSubgroup.zmultiples y)
    (T : Finset (Q ⧸ U)) (hTB : T ⊆ actSet Ω d U) (hT : T.Nonempty)
    (hhalf : ∀ c, HalfFull Ω a d U c → c ∈ T)
    (hγ : (ν : Q ⧸ U) ∉ 2 • T + (n - 2) • actSet Ω d U)
    (hidx : ∀ S : AddSubgroup (Q ⧸ U), (ν : Q ⧸ U) ∉ S → n + 2 ≤ S.index)
    (hJle : U.index ≤ n + 2) (hJ6 : n = 6 → U.index = 8)
    (he0 : ¬ (HalfFull Ω a d U 0 ∧ d / 2 < phi Ω d U 0))
    (hf : (U.index : ℝ) * d / (n + 3) < U.index * prefixMass Ω d) : False := by
  have hd : 0 < d := C.ha.trans_le C.had
  have ha := C.ha
  have hσU : σ ∈ U := hHU hσH
  set B := actSet Ω d U with hBdef
  set k := n - 2 with hk
  set γ : Q ⧸ U := (ν : Q ⧸ U)
  have h0B : (0 : Q ⧸ U) ∈ B := by rw [hB]; simp
  have hyB : y ∈ B := by rw [hB]; simp
  have hJcard : Nat.card (Q ⧸ U) = U.index := (AddSubgroup.index_eq_card U).symm
  have hord : addOrderOf y = U.index := by rw [addOrderOf_eq_card_of_forall_mem_zmultiples hgen, hJcard]
  -- words in `2T + kB`
  have hmem : ∀ c ∈ T, ∀ c' ∈ T, ∀ j ≤ k, c + c' + j • y ∈ 2 • T + k • B := fun c hc c' hc' j hj =>
    Finset.mem_add.2 ⟨c + c', by rw [two_nsmul]; exact Finset.mem_add.2 ⟨c, hc, c', hc', rfl⟩, j • y,
      nsmul_mem_pair h0B hyB k j hj, rfl⟩
  have hT0 : 0 ∈ T → γ ≠ 0 := fun h0 hg => hγ (by
    have := hmem 0 h0 0 h0 0 (Nat.zero_le _); rwa [zero_nsmul, add_zero, add_zero, ← hg] at this)
  -- `y ≠ 0`
  have hy0 : y ≠ 0 := by
    intro hy
    obtain ⟨c, hc⟩ := hT
    have hc0 : c = 0 := by
      have := hTB hc; rw [hB, hy] at this; simpa using this
    have : γ = 0 := by
      have := hgen γ; rw [hy] at this; simpa using this
    exact hT0 (hc0 ▸ hc) this
  -- `J ≥ n + 1`
  have hJ1 : n + 1 ≤ U.index := by
    by_cases hg0 : γ = 0
    · have hyT : y ∈ T := by
        obtain ⟨c, hc⟩ := hT
        have := hTB hc; rw [hB] at this
        rcases Finset.mem_insert.1 this with rfl | h
        · exact absurd hg0 (hT0 hc)
        · rwa [Finset.mem_singleton.1 h] at hc
      by_contra hlt; push Not at hlt
      have hJ2 : 2 ≤ U.index := by
        rw [← hord]
        have := addOrderOf_pos y
        have : addOrderOf y ≠ 1 := fun h => hy0 (AddMonoid.addOrderOf_eq_one_iff.1 h)
        omega
      have := hmem y hyT y hyT (U.index - 2) (by omega)
      have e : y + y + (U.index - 2) • y = U.index • y := by
        rw [← two_nsmul, ← add_nsmul]; congr 1; omega
      rw [e, ← hord, addOrderOf_nsmul_eq_zero, ← hg0] at this
      exact hγ this
    · have := hidx ⊥ (by simpa using hg0)
      rw [AddSubgroup.index_bot, hJcard] at this; omega
  -- `2y ∉ B`, so `β_y ≥ d/2`
  have h2y : y + y ∉ B := by
    rw [hB]; intro h
    rcases Finset.mem_insert.1 h with h | h
    · have : addOrderOf y ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.2 (by rw [two_nsmul]; exact h)
      have := Nat.le_of_dvd (by norm_num) this; omega
    · have := Finset.mem_singleton.1 h; exact hy0 (by simpa using this)
  have hβ : d ≤ 2 * birth Ω d U y := by
    have := rows_e C y y (fun hact => h2y (mem_actSet.2 hact)); linarith
  -- `J f = φ_0 + φ_y`
  have hJf : (U.index : ℝ) * prefixMass Ω d = phi Ω d U 0 + phi Ω d U y := by
    rw [pm_eq_sum U, ← hBdef, hB, Finset.sum_pair (Ne.symm hy0)]
  have hφ0 : phi Ω d U 0 ≤ d / 2 := by
    by_cases hz : HalfFull Ω a d U 0
    · by_contra h; exact he0 ⟨hz, lt_of_not_ge h⟩
    · have := (rows_d C hσU 0 hz).1; linarith
  have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hJ1' : ((n : ℝ) + 1) ≤ U.index := by exact_mod_cast hJ1
  have hfJ : (U.index : ℝ) * d / (n + 3) < phi Ω d U 0 + phi Ω d U y := hJf ▸ hf
  -- `n = 6`: `γ ∈ {0, 4y}`
  have hcyc : IsAddCyclic (Q ⧸ U) := ⟨⟨y, hgen⟩⟩
  have h48 : n = 6 → γ = 0 ∨ γ = 4 • y := by
    intro h6
    have hJ8 := hJ6 h6
    let S := nsmulPre (⊥ : AddSubgroup (Q ⧸ U)) 2
    have hS : ∀ x, 4 • x ∈ S := fun x => by
      show 2 • (4 • x) ∈ (⊥ : AddSubgroup (Q ⧸ U))
      rw [← mul_nsmul', AddSubgroup.mem_bot]
      have : addOrderOf x ∣ 8 := by
        rw [← hJ8, ← hJcard]; exact addOrderOf_dvd_natCard x
      exact addOrderOf_dvd_iff_nsmul_eq_zero.1 this
    have hSi := Nat.le_of_dvd (by norm_num) (index_dvd_of_nsmul S 4 hS)
    have hγS : γ ∈ S := by
      by_contra h; have := hidx S h; omega
    have h2 : 2 • γ = 0 := hγS
    exact two_torsion_eight hgen (by rw [hJcard, hJ8]) h2
  by_cases hyh : HalfFull Ω a d U y
  · -- (B) `y` half-full
    have hyT := hhalf y hyh
    obtain ⟨m, hm, hmγ⟩ := Finset.mem_image.1 (mem_zmultiples_iff_mem_range_addOrderOf.1 (hgen γ))
    rw [hord, Finset.mem_range] at hm
    set l := if 2 ≤ m then m - 2 else m + U.index - 2 with hl
    have hlγ : γ = (2 + l) • y := by
      rw [← hmγ]
      by_cases h2 : 2 ≤ m
      · rw [hl, if_pos h2, show 2 + (m - 2) = m by omega]
      · rw [hl, if_neg h2, show 2 + (m + U.index - 2) = m + U.index by omega, add_nsmul, ← hord,
          addOrderOf_nsmul_eq_zero, add_zero]
    have hlJ : l + 1 ≤ U.index := by
      rw [hl]; split_ifs <;> omega
    have hlk : k + 1 ≤ l := by
      by_contra h; push Not at h
      apply hγ
      have := hmem y hyT y hyT l (by omega)
      rwa [← two_nsmul, ← add_nsmul, ← hlγ] at this
    have hl4 : 4 ≤ l := by omega
    set φ := phi Ω d U y
    set β := birth Ω d U y
    have hβφ : β ≤ d - φ := by have := (rows_a3 C y).2; linarith
    have hφlb : (U.index : ℝ) * d / (n + 3) - d / 2 < φ := by linarith
    have hφq : d / 4 < φ := by
      have : (U.index : ℝ) * d / (n + 3) ≥ 7 * d / 9 := by
        rw [ge_iff_le, le_div_iff₀ hn3]
        have : (6 : ℝ) ≤ n := by exact_mod_cast hn6
        nlinarith
      linarith
    -- the word bound, `δ → 0`
    have hword : 1 + a ≤ 6 * d + ((l : ℝ) - 4) * β - 4 * φ := by
      apply le_of_forall_pos_le_add
      intro ε hε
      set δ := min ((β + 2 * φ - d) / 2) (ε / 2)
      have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ1 : δ ≤ (β + 2 * φ - d) / 2 := min_le_left _ _
      have hδ2 : δ ≤ ε / 2 := min_le_right _ _
      have := rank2_word C hσH hHU hyh (by omega : 2 ≤ l) hlγ (τ := 2 * d - β - 2 * φ + δ)
        (by linarith) (by linarith) (by linarith)
      have hl2 : ((l : ℝ) - 2) = ((l : ℝ) - 4) + 2 := by ring
      push_cast at this
      nlinarith
    have hl4' : (4 : ℝ) ≤ l := by exact_mod_cast hl4
    have hmain : 1 + a ≤ 2 * d + l * (d - φ) := by nlinarith
    have h1a : 1 < 1 + a := by linarith
    rcases Nat.lt_or_ge n 7 with h6 | h7
    · -- `n = 6`, `J = 8`, `γ = 0`, `l = 6`
      have h6' : n = 6 := by omega
      have hJ8 := hJ6 h6'
      have hγ0 : γ = 0 := by
        rcases h48 h6' with h | h
        · exact h
        · exfalso; apply hγ
          have := hmem y hyT y hyT 2 (by omega)
          rw [← two_nsmul, ← add_nsmul] at this
          rw [h]; exact this
      have hm0 : m = 0 := by
        by_contra hm0
        have : addOrderOf y ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.2 (by rw [hmγ, hγ0])
        have := Nat.le_of_dvd (by omega) this; omega
      have hl6 : l = 6 := by rw [hl, if_neg (by omega), hm0, hJ8]
      rw [hl6] at hmain
      have hJ8' : (U.index : ℝ) = 8 := by exact_mod_cast hJ8
      rw [hJ8'] at hφlb
      have : (n : ℝ) = 6 := by exact_mod_cast h6'
      rw [this] at hφlb hnd
      push_cast at hmain
      nlinarith
    · have hJ : U.index = n + 1 ∨ U.index = n + 2 := by omega
      have har := r2_arith h7 hJ hlJ
      have hφd : d - φ < d * (3 / 2 - U.index / ((n : ℝ) + 3)) := by
        have : (U.index : ℝ) * d / (n + 3) = d * (U.index / ((n : ℝ) + 3)) := by ring
        linarith
      have hlpos : (0 : ℝ) < l := by linarith
      have : 2 * d + l * (d - φ) < d * (2 + l * (3 / 2 - U.index / ((n : ℝ) + 3))) := by nlinarith
      nlinarith
  · -- (A) `y` not half-full
    have hφy := phi_nonhalf C hyh
    by_cases hz : HalfFull Ω a d U 0
    · have hγ0 : γ ≠ 0 := hT0 (hhalf 0 hz)
      have hJ2 : U.index = n + 2 := by
        have := hidx ⊥ (by simpa using hγ0)
        rw [AddSubgroup.index_bot, hJcard] at this; omega
      have hφy2 : phi Ω d U y ≤ d - a := by
        have := (rows_a3 C y).2; have := le_birth C y (H := U); linarith
      rcases Nat.lt_or_ge n 7 with h6 | h7
      · have h6' : n = 6 := by omega
        rcases h48 h6' with h | h
        · exact hγ0 h
        · apply hγ
          have := hmem 0 (hhalf 0 hz) 0 (hhalf 0 hz) 4 (by omega)
          rwa [add_zero, zero_add, ← h] at this
      · have hJ' : (U.index : ℝ) = n + 2 := by exact_mod_cast hJ2
        rw [hJ'] at hfJ
        have h7' : (7 : ℝ) ≤ n := by exact_mod_cast h7
        have : (n + 2 : ℝ) * d / (n + 3) ≥ 9 * d / 10 := by
          rw [ge_iff_le, div_le_div_iff₀ (by norm_num) hn3]; nlinarith
        linarith
    · have := (rows_d C hσU 0 hz).1
      have : (U.index : ℝ) * d / (n + 3) ≥ 3 * d / 4 + d / 100 := by
        rw [ge_iff_le, le_div_iff₀ hn3]
        have : (6 : ℝ) ≤ n := by exact_mod_cast hn6
        nlinarith
      linarith

end Shortcut.W8LOW.Low
end

-- Shortcut.W8LOW.Low.Rank3
section
/-! # W8LOW: the rank-three case of prop:cj-lowcut (class level)

`rank_three`: `B = {0,u,v}` generating the cyclic quotient `C = Q/U`, `(n,J)` in the rank-three survivor list,
`γ ∉ 2T + (n-2)B` with trivial stabiliser, `γ`-avoiding subgroups of index `≥ n+2`, `γ ≠ 0 ⇒ J = 16`, `|T| ≤ 2`
(`= 1` unless `(n,J) = (8,16)`), `e = 0`, `f > d/(n+3)` ⇒ contradiction (paper: "秩三"). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Set Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

/-- the rank-three survivors `(n, J)` -/
def r3list : List (ℕ × ℕ) :=
  [(6, 12), (8, 14), (8, 15), (8, 16), (9, 16), (9, 17), (10, 18), (10, 19), (11, 20), (12, 22)]

theorem r3list_facts {n J : ℕ} (h : (n, J) ∈ r3list) :
    6 ≤ n ∧ 12 ≤ J ∧ 5 * (n + 3) ≤ 4 * J ∧ ((n, J) ≠ (8, 14) → 4 * (n + 3) ≤ 3 * J) ∧
      (J = 16 → 8 ≤ n) ∧ ((n, J) = (8, 16) → 16 * (n + 3) > 0) := by
  simp only [r3list, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

/-- the analytic core with one half-full non-zero class `u` -/
theorem rank3_one_core {d a φ0 φu φv βu βv J m : ℝ} (hd : 0 < d) (ha : 0 < a) (hm : 0 < m)
    (hφu : φu ≤ d - βu) (hφv : φv ≤ (d - βv) / 2 + a / 4) (hsum : d ≤ βu + βv) (hβa : a ≤ βu)
    (hβ3 : d ≤ 3 * βu) (hf : J * d / m < φ0 + φu + φv)
    (hcase : (φ0 ≤ d / 2 ∧ 17 * m ≤ 12 * J) ∨ (φ0 ≤ d / 2 - a / 4 ∧ (4 * m ≤ 3 * J ∨ (d ≤ 2 * βu ∧
      5 * m ≤ 4 * J)))) : False := by
  have hJd : J * d / m * m = J * d := by field_simp
  rcases hcase with ⟨h0, hJ⟩ | ⟨h0, hJ | ⟨hβ2, hJ⟩⟩
  · -- `Jf ≤ 17d/12`
    have h1 : φ0 + φu + φv ≤ 17 * d / 12 := by linarith
    have := mul_lt_mul_of_pos_right (hf.trans_le h1) hm
    nlinarith
  · have h1 : φ0 + φu + φv ≤ 4 * d / 3 := by linarith
    have := mul_lt_mul_of_pos_right (hf.trans_le h1) hm
    nlinarith
  · have h1 : φ0 + φu + φv ≤ 5 * d / 4 := by linarith
    have := mul_lt_mul_of_pos_right (hf.trans_le h1) hm
    nlinarith

theorem rank_three (C : Clock Ω ν σ a d) {U : AddSubgroup Q} (hσU : σ ∈ U) [IsAddCyclic (Q ⧸ U)]
    {n : ℕ} {u v : Q ⧸ U} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) (hB : actSet Ω d U = {0, u, v})
    (hgen : AddSubgroup.closure ({0, u, v} : Set (Q ⧸ U)) = ⊤)
    (T : Finset (Q ⧸ U)) (hTB : T ⊆ actSet Ω d U) (hhalf : ∀ c, HalfFull Ω a d U c → c ∈ T)
    (hγ : (ν : Q ⧸ U) ∉ 2 • T + (n - 2) • actSet Ω d U)
    (hst : (2 • T + (n - 2) • actSet Ω d U).addStab = {0})
    (hidx : ∀ S : AddSubgroup (Q ⧸ U), (ν : Q ⧸ U) ∉ S → n + 2 ≤ S.index)
    (hlist : (n, U.index) ∈ r3list) (ht : 2 ≤ T.card → (n, U.index) = (8, 16)) (ht2 : T.card ≤ 2)
    (hγ16 : (ν : Q ⧸ U) ≠ 0 → U.index = 16)
    (he0 : ¬ (HalfFull Ω a d U 0 ∧ d / 2 < phi Ω d U 0))
    (hf : (U.index : ℝ) * d / (n + 3) < U.index * prefixMass Ω d) : False := by
  obtain ⟨hn6, hJ12, h45, h34, h16n, -⟩ := r3list_facts hlist
  have hd : 0 < d := C.ha.trans_le C.had
  have ha := C.ha
  set B := actSet Ω d U with hBdef
  set k := n - 2 with hk
  set γ : Q ⧸ U := (ν : Q ⧸ U)
  have h0B : (0 : Q ⧸ U) ∈ B := by rw [hB]; simp
  have huB : u ∈ B := by rw [hB]; simp
  have hvB : v ∈ B := by rw [hB]; simp
  have hJcard : Nat.card (Q ⧸ U) = U.index := (AddSubgroup.index_eq_card U).symm
  have hJx : ∀ x : Q ⧸ U, U.index • x = 0 := fun x => by rw [← hJcard]; exact card_nsmul_eq_zero'
  have hmem : ∀ c ∈ T, ∀ c' ∈ T, ∀ i j, i + j ≤ k → c + c' + (i • u + j • v) ∈ 2 • T + k • B :=
    fun c hc c' hc' i j hij => Finset.mem_add.2 ⟨c + c', by rw [two_nsmul]; exact Finset.mem_add.2 ⟨c, hc, c', hc', rfl⟩,
      _, nsmul_mem_triple h0B huB hvB k i j hij, rfl⟩
  -- `γ ≠ 0 ⇒ 2γ = 0`
  have hγ2 : γ ≠ 0 → 2 • γ = 0 := by
    intro hg
    have hJ := hγ16 hg
    let S := nsmulPre (⊥ : AddSubgroup (Q ⧸ U)) 2
    have hS : ∀ x, 8 • x ∈ S := fun x => by
      show 2 • (8 • x) ∈ (⊥ : AddSubgroup (Q ⧸ U))
      rw [← mul_nsmul', AddSubgroup.mem_bot, show 2 * 8 = U.index by omega]; exact hJx x
    have hSi := Nat.le_of_dvd (by norm_num) (index_dvd_of_nsmul S 8 hS)
    by_contra h
    have := hidx S h; have := h16n hJ; omega
  -- orders of elements of `T`
  have hwk : ∀ w ∈ B, w ≠ 0 → w ∈ k • B := by
    intro w hw hw0
    rw [hB] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h
    · exact absurd h hw0
    · have := nsmul_mem_triple h0B huB hvB k 1 0 (by omega); simpa [h] using this
    · have := nsmul_mem_triple h0B huB hvB k 0 1 (by omega); simpa [h] using this
  have hT23 : ∀ w ∈ T, w ≠ 0 → 2 • w ≠ 0 ∧ 3 • w ≠ 0 := by
    intro w hw hw0
    have hwkB := hwk w (hTB hw) hw0
    have hmw : ∀ x ∈ k • B, w + w + x ∈ 2 • T + k • B := fun x hx =>
      Finset.mem_add.2 ⟨w + w, by rw [two_nsmul]; exact Finset.mem_add.2 ⟨w, hw, w, hw, rfl⟩, x, hx, rfl⟩
    have e3 : w + w + w = 3 • w := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, succ_nsmul, two_nsmul]
    by_cases hg : γ = 0
    · constructor
      · intro h2; apply hγ; rw [hg]
        have := hmw 0 (by have := nsmul_mem_triple h0B huB hvB k 0 0 (by omega); simpa using this)
        rwa [add_zero, ← two_nsmul, h2] at this
      · intro h3; apply hγ; rw [hg]
        have := hmw w hwkB
        rwa [e3, h3] at this
    · have hJ := hγ16 hg
      have hg2 := hγ2 hg
      constructor
      · intro h2
        have hwγ := two_torsion_unique h2 hg2 hw0 hg
        apply hγ
        have := hmw w hwkB
        rwa [← two_nsmul, h2, zero_add, hwγ] at this
      · intro h3
        have h1 : addOrderOf w ∣ 3 := addOrderOf_dvd_iff_nsmul_eq_zero.2 h3
        have h2 : addOrderOf w ∣ 16 := by
          rw [← hJ, ← hJcard]; exact addOrderOf_dvd_natCard w
        have h := Nat.dvd_gcd h1 h2
        have e : Nat.gcd 3 16 = 1 := by norm_num
        rw [e, Nat.dvd_one] at h
        exact hw0 (AddMonoid.addOrderOf_eq_one_iff.1 h)
  -- (R3.1) `β_u + β_v ≥ d`
  have hsum : d ≤ birth Ω d U u + birth Ω d U v := by
    by_cases huvB : u + v ∈ B
    · rw [hB] at huvB
      simp only [Finset.mem_insert, Finset.mem_singleton] at huvB
      rcases huvB with h | h | h
      · have hv : v = -u := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h
        have hvm : v ∈ AddSubgroup.zmultiples u := by
          rw [hv]; exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples u)
        have hg := zmultiples_top_of_closure hvm hgen
        have hord : addOrderOf u = U.index := by rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, hJcard]
        have hsmall : ∀ m, 1 ≤ m → m ≤ 3 → m • u ≠ 0 := by
          intro m hm1 hm3 h
          have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_iff_nsmul_eq_zero.2 h); omega
        have hnu : u + u ∉ B := by
          rw [hB]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => hsmall 2 (by norm_num) (by norm_num) (by rwa [two_nsmul]), fun h => hu0 (by simpa using h),
            fun h => hsmall 3 (by norm_num) (by norm_num) ?_⟩
          rw [show (3 : ℕ) = 2 + 1 by rfl, succ_nsmul, two_nsmul, h, hv, neg_add_cancel]
        have hnv : v + v ∉ B := by
          rw [hB]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => hsmall 2 (by norm_num) (by norm_num) ?_, fun h => hsmall 3 (by norm_num) (by norm_num) ?_,
            fun h => hv0 (by simpa using h)⟩
          · rw [two_nsmul]; rw [hv] at h; have := congrArg Neg.neg h; simpa [neg_add] using this
          · rw [hv] at h
            have : u + u + u = 0 := by
              rw [show u + u + u = u - (-u + -u) by abel, h, sub_self]
            rw [show (3 : ℕ) = 2 + 1 by rfl, succ_nsmul, two_nsmul]; exact this
        have h1 := rows_e C u u (fun hact => hnu (mem_actSet.2 hact))
        have h2 := rows_e C v v (fun hact => hnv (mem_actSet.2 hact))
        linarith
      · exact absurd (by simpa using h) hv0
      · exact absurd (by simpa using h) hu0
    · exact rows_e C u v (fun hact => huvB (mem_actSet.2 hact))
  -- the score
  have hJf : (U.index : ℝ) * prefixMass Ω d = phi Ω d U 0 + phi Ω d U u + phi Ω d U v := by
    rw [pm_eq_sum U, ← hBdef, hB, Finset.sum_insert (by simp [Ne.symm hu0, Ne.symm hv0]),
      Finset.sum_pair huv, add_assoc]
  have hφ0 : phi Ω d U 0 ≤ d / 2 := by
    by_cases hz : HalfFull Ω a d U 0
    · by_contra h; exact he0 ⟨hz, lt_of_not_ge h⟩
    · have := (rows_d C hσU 0 hz).1; linarith
  have hm : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hfJ : (U.index : ℝ) * d / (n + 3) < phi Ω d U 0 + phi Ω d U u + phi Ω d U v := hJf ▸ hf
  have h45' : 5 * ((n : ℝ) + 3) ≤ 4 * U.index := by exact_mod_cast h45
  -- the case of one half-full class
  have hone : ∀ p w : Q ⧸ U, p ≠ 0 → w ≠ 0 → p ≠ w → actSet Ω d U = {0, p, w} →
      d ≤ birth Ω d U p + birth Ω d U w →
      (U.index : ℝ) * d / (n + 3) < phi Ω d U 0 + phi Ω d U p + phi Ω d U w →
      HalfFull Ω a d U p → ¬ HalfFull Ω a d U w → False := by
    intro p w hp0 hw0 hpw hBp hs hf' hp hw
    have hpT := hhalf p hp
    obtain ⟨h2p, h3p⟩ := hT23 p hpT hp0
    have hβ3 := beta_third C hBp hp0 h2p h3p
    have hβa := le_birth C p (H := U)
    have hφp := (rows_a3 C p).2
    have hφw := phi_nonhalf C hw
    refine rank3_one_core hd ha hm hφp hφw hs hβa hβ3 hf' ?_
    by_cases hz : HalfFull Ω a d U 0
    · left
      have h0T := hhalf 0 hz
      have hc : 2 ≤ T.card := by
        have := Finset.card_le_card (show ({0, p} : Finset (Q ⧸ U)) ⊆ T by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h <;> rw [h]; exacts [h0T, hpT])
        rwa [Finset.card_pair (Ne.symm hp0)] at this
      have h816 := ht hc
      simp only [Prod.mk.injEq] at h816
      refine ⟨hφ0, ?_⟩
      rw [h816.1, h816.2]; norm_num
    · right
      refine ⟨(rows_d C hσU 0 hz).1, ?_⟩
      by_cases h814 : (n, U.index) = (8, 14)
      · right
        simp only [Prod.mk.injEq] at h814
        refine ⟨?_, by rw [h814.1, h814.2]; norm_num⟩
        -- `γ = 0` and `2p ∉ B`
        have hg0 : γ = 0 := by
          by_contra hg; have := hγ16 hg; omega
        have hn2p : p + p ∉ B := by
          intro h2B
          rw [hBdef, hBp] at h2B
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2B
          rcases h2B with h | h | h
          · exact h2p (by rw [two_nsmul]; exact h)
          · exact hp0 (by simpa using h)
          · have hfin : ({0, p, w} : Finset (Q ⧸ U)) = {0, u, v} := hBp.symm.trans hB
            have hgen' : AddSubgroup.closure ({0, p, w} : Set (Q ⧸ U)) = ⊤ := by
              have : ({0, p, w} : Set (Q ⧸ U)) = ↑({0, p, w} : Finset (Q ⧸ U)) := by simp
              rw [this, hfin]; simpa using hgen
            have hwm : w ∈ AddSubgroup.zmultiples p := by
              rw [← h, ← two_nsmul]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples p) 2
            have hg := zmultiples_top_of_closure hwm hgen'
            have hord : addOrderOf p = 14 := by
              rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, hJcard, h814.2]
            apply hγ
            have h6w : 6 • w ∈ k • B := by
              rw [hk, h814.1]
              have hwB : w ∈ B := by rw [hBdef, hBp]; simp
              have := nsmul_mem_pair h0B hwB 6 6 le_rfl; exact this
            have hpp : p + p ∈ 2 • T := by rw [two_nsmul]; exact Finset.mem_add.2 ⟨p, hpT, p, hpT, rfl⟩
            have := Finset.mem_add.2 ⟨p + p, hpp, 6 • w, h6w, rfl⟩
            rw [← h, ← two_nsmul, ← mul_nsmul', ← add_nsmul, show 2 + 6 * 2 = 14 by rfl, ← hord,
              addOrderOf_nsmul_eq_zero] at this
            rwa [hg0]
        have := rows_e C p p (fun hact => hn2p (mem_actSet.2 hact))
        linarith
      · left
        have := h34 h814
        exact_mod_cast this
  by_cases hu : HalfFull Ω a d U u
  · by_cases hv : HalfFull Ω a d U v
    · -- both half-full: `(8,16)`, `T = {u,v}`
      have huT := hhalf u hu
      have hvT := hhalf v hv
      have hc : 2 ≤ T.card := by
        have := Finset.card_le_card (show ({u, v} : Finset (Q ⧸ U)) ⊆ T by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h <;> rw [h]; exacts [huT, hvT])
        rwa [Finset.card_pair huv] at this
      have h816 := ht hc
      simp only [Prod.mk.injEq] at h816
      have hTe : T = {u, v} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h <;> rw [h]; exacts [huT, hvT]
        · rw [Finset.card_pair huv]; exact ht2
      have hk6 : k = 6 := by rw [hk, h816.1]
      have hγ2' : 2 • γ = 0 := by
        by_cases hg : γ = 0
        · rw [hg, smul_zero]
        · exact hγ2 hg
      refine rank3_both hu0 hv0 huv (hT23 u huT hu0).1 (hT23 v hvT hv0).1
        (by rw [← Nat.card_eq_fintype_card, hJcard, h816.2]) hgen hγ2' ?_ ?_
      · rw [← hB, ← hTe, ← hk6]; exact hγ
      · rw [← hB, ← hTe, ← hk6]; exact hst
    · exact hone u v hu0 hv0 huv hB hsum hfJ hu hv
  · by_cases hv : HalfFull Ω a d U v
    · refine hone v u hv0 hu0 (Ne.symm huv) (hB.trans (by rw [Finset.pair_comm])) (by linarith) (by linarith) hv hu
    · -- neither half-full: `Jf ≤ 5d/4`
      have h1 := phi_nonhalf C hu
      have h2 := phi_nonhalf C hv
      have hb1 := le_birth C u (H := U)
      have hb2 := le_birth C v (H := U)
      have h3 : phi Ω d U u + phi Ω d U v ≤ 3 * d / 4 := by linarith
      have := mul_lt_mul_of_pos_right (hfJ.trans_le (by linarith : phi Ω d U 0 + phi Ω d U u + phi Ω d U v ≤ 5 * d / 4)) hm
      have e : (U.index : ℝ) * d / (n + 3) * (n + 3) = U.index * d := by field_simp
      nlinarith

end Shortcut.W8LOW.Low
end
