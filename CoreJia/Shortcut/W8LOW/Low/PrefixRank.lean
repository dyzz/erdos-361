module
public import Shortcut.W8LOW.Low.IndexRank
public import Shortcut.W8LOW.Low.CostInt

@[expose] public section


/-! # W8LOW: lem:cj-prefix-rank (prefix rank over an arbitrary quotient)

Level `d` here is the paper's `v` (`0 < v ≤ d_model`, `3v ≤ 1 + 2a`); `H` is the paper's `J ∋ σ` with `ν ∉ J`,
`m = [Q:J]`; `I` is a lower bound for the indices of half-full subgroups `K ⊇ J` avoiding `ν` (hypothesis
`hmin`: every such `K` of index `< I` is not half-full at level `v`). Conclusion:
`R/m ≥ 2μ(v)/v - (1 - 2a/v)^+/I`, `μ(v) = Σ_y sc_J(y;v)`, `R` = number of classes active at `v`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Pointwise

namespace Shortcut.W8LOW.Low

open Erdos361.Final

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {H : AddSubgroup Q}

open scoped Classical

theorem dfc_ge (C : Clock Ω ν σ a d) (y : Q ⧸ H) : a / d ≤ dfc Ω d H y := by
  have hd : 0 < d := C.ha.trans_le C.had
  have h := classarea_i_a C.least H y d
  rw [max_eq_right (by linarith [C.had])] at h
  unfold dfc
  have h' : (H.index : ℝ) * sc Ω H y d / d ≤ (d - a) / d := div_le_div_of_nonneg_right h hd.le
  have e : (d - a) / d = 1 - a / d := by field_simp
  linarith

theorem dfc_le_one (y : Q ⧸ H) (hd : 0 < d) : dfc Ω d H y ≤ 1 := by
  unfold dfc
  have := mul_nonneg (index_pos H).le (sc_nonneg (Ω := Ω) H y d)
  have : 0 ≤ (H.index : ℝ) * sc Ω H y d / d := div_nonneg this hd.le
  linarith

/-- `Σ_A def = R - I Σ_y sc / d` -/
theorem sum_dfc_act (C : Clock Ω ν σ a d) :
    ∑ y ∈ actSet Ω d H, dfc Ω d H y = (actSet Ω d H).card - (H.index * ∑ y : Q ⧸ H, sc Ω H y d) / d := by
  have hscore : ∑ y : Q ⧸ H, sc Ω H y d = ∑ y ∈ actSet Ω d H, sc Ω H y d := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (Active Ω d H)]
    have : ∑ y ∈ Finset.univ.filter (fun y => ¬ Active Ω d H y), sc Ω H y d = 0 :=
      Finset.sum_eq_zero fun y hy => sc_inactive (Finset.mem_filter.1 hy).2
    rw [this, add_zero]; rfl
  rw [hscore]
  unfold dfc
  rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  simp

/-- **the pair bound** for `0 < s ≤ 1/2` (proof of lem:cj-prefix-rank): unless the total deficiency is
`≥ R/2`, `|C(s)| + |C(1-s)| ≤ R + (m/I if a/v < s, else 1)`. -/
theorem pr_pair (C : Clock Ω ν σ a d) (hσH : σ ∈ H) (h3 : 3 * d ≤ 1 + 2 * a) (I : ℕ) (hI1 : 1 ≤ I)
    (hIm : I ≤ H.index)
    (hmin : ∀ K : AddSubgroup Q, H ≤ K → ν ∉ K → K.index < I → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k)
    (hD : ∑ y ∈ actSet Ω d H, dfc Ω d H y < ((actSet Ω d H).card : ℝ) / 2)
    (s : ℝ) (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    ((Cset (actSet Ω d H) (dfc Ω d H) s).card : ℝ) + (Cset (actSet Ω d H) (dfc Ω d H) (1 - s)).card ≤
      (actSet Ω d H).card + (if a / d < s then (H.index : ℝ) / I else 1) := by
  have hd : 0 < d := C.ha.trans_le C.had
  set A := actSet Ω d H
  set V := Cset A (dfc Ω d H) s
  set U := Cset A (dfc Ω d H) (1 - s)
  set W := V + U
  have h0V : (0 : Q ⧸ H) ∈ V := Finset.mem_insert_self _ _
  have h0U : (0 : Q ⧸ H) ∈ U := Finset.mem_insert_self _ _
  have hWA : W ⊆ A := cost_a C s (1 - s) hs (by linarith) (by linarith)
  have hWne : W.Nonempty := ⟨0, Finset.mem_add.2 ⟨0, h0V, 0, h0U, add_zero 0⟩⟩
  have hUW : U ⊆ W := fun u hu => Finset.mem_add.2 ⟨0, h0V, u, hu, zero_add u⟩
  have hWR : W.card ≤ A.card := Finset.card_le_card hWA
  have hUR : U.card ≤ A.card := (Finset.card_le_card hUW).trans hWR
  have hI : (1 : ℝ) ≤ (H.index : ℝ) / I := by
    rw [le_div_iff₀ (by exact_mod_cast hI1)]; simpa using (show (I : ℝ) ≤ H.index by exact_mod_cast hIm)
  split_ifs with has
  · -- `a/v < s`
    by_cases hst : W.addStab = {0}
    · have hk := Finset.add_kneser V U
      rw [hst] at hk
      have e0 : ∀ X : Finset (Q ⧸ H), X + {0} = X := fun X => by ext; simp [Finset.mem_add]
      rw [e0, e0, Finset.card_singleton] at hk
      have : (V.card : ℝ) + U.card ≤ W.card + 1 := by exact_mod_cast hk
      have : (W.card : ℝ) ≤ A.card := by exact_mod_cast hWR
      linarith
    by_cases hνP : (ν : Q ⧸ H) ∈ W.addStab
    · have hk := stab_in C hσH h3 s (1 - s) hs (by linarith) (by linarith) (by linarith) hνP
      have : (V.card : ℝ) + U.card ≤ W.card + 1 := by exact_mod_cast hk
      have : (W.card : ℝ) ≤ A.card := by exact_mod_cast hWR
      linarith
    have hνK : ν ∉ stabPre W := by rw [mem_stabPre hWne]; exact hνP
    have hidx := stabPre_index hWne
    by_cases hKI : (stabPre W).index < I
    · -- a smaller-index `K`: not half-full, so the deficiency is at least `R/2`
      exfalso
      have hK := hmin _ (le_stabPre hWne) hνK hKI
      have hsW := sum_dfc_of_slide C W (union_slide C (le_stabPre hWne) W hWne (stabPre_per hWne) hK)
      have hout : ∀ y ∈ A \ W, (1 : ℝ) / 2 ≤ dfc Ω d H y := by
        intro y hy
        obtain ⟨hyA, hyW⟩ := Finset.mem_sdiff.1 hy
        have hy0 : y ≠ 0 := fun h => hyW (h ▸ Finset.mem_add.2 ⟨0, h0V, 0, h0U, add_zero 0⟩)
        have hyV : y ∉ V := fun h => hyW (Finset.mem_add.2 ⟨y, h, 0, h0U, add_zero y⟩)
        have hyU : y ∉ U := fun h => hyW (hUW h)
        have h1 : ¬ dfc Ω d H y < s := fun h => hyV (Finset.mem_insert_of_mem
          (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hy0, hyA⟩, h⟩))
        have h2 : ¬ dfc Ω d H y < 1 - s := fun h => hyU (Finset.mem_insert_of_mem
          (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hy0, hyA⟩, h⟩))
        push Not at h1 h2
        linarith
      have hsplit : ∑ y ∈ A, dfc Ω d H y = ∑ y ∈ W, dfc Ω d H y + ∑ y ∈ A \ W, dfc Ω d H y := by
        rw [← Finset.sum_sdiff hWA, add_comm]
      have h2 : ((A \ W).card : ℝ) * (1 / 2) ≤ ∑ y ∈ A \ W, dfc Ω d H y := by
        have := Finset.sum_le_sum hout; simpa [mul_comm] using this
      have hc : ((A \ W).card : ℝ) = A.card - W.card := by
        rw [Finset.card_sdiff_of_subset hWA]; push_cast [hWR]; ring
      have hxa : 0 ≤ a / d / 4 := div_nonneg (div_nonneg C.ha.le hd.le) (by norm_num)
      have : (W.card : ℝ) * (1 / 2) ≤ W.card * (1 / 2 + a / d / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      rw [hc] at h2
      linarith
    · -- index `≥ I`: `|P| ≤ m/I`, Kneser
      push Not at hKI
      have hk : (V + W.addStab).card + (U + W.addStab).card ≤ W.card + W.addStab.card := Finset.add_kneser V U
      have h0P : (0 : Q ⧸ H) ∈ W.addStab := hWne.zero_mem_addStab
      have hc1 : V.card ≤ (V + W.addStab).card :=
        Finset.card_le_card (fun x hx => Finset.mem_add.2 ⟨x, hx, 0, h0P, add_zero x⟩)
      have hc2 : U.card ≤ (U + W.addStab).card :=
        Finset.card_le_card (fun x hx => Finset.mem_add.2 ⟨x, hx, 0, h0P, add_zero x⟩)
      have hP : (W.addStab.card : ℝ) ≤ H.index / I := by
        rw [le_div_iff₀ (by exact_mod_cast hI1)]
        have : (W.addStab.card : ℝ) * I ≤ W.addStab.card * (stabPre W).index := by
          apply mul_le_mul_of_nonneg_left (by exact_mod_cast hKI) (Nat.cast_nonneg _)
        have e : ((W.addStab.card : ℝ) * (stabPre W).index) = H.index := by
          rw [mul_comm]; exact_mod_cast hidx
        linarith
      have : (V.card : ℝ) + U.card ≤ W.card + W.addStab.card := by exact_mod_cast (by omega : _)
      have : (W.card : ℝ) ≤ A.card := by exact_mod_cast hWR
      linarith
  · -- `s ≤ a/v`: `C(s) = {0}`
    push Not at has
    have hV : V.card = 1 := by
      rw [card_Cset, Nat.add_eq_right, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy
      have := dfc_ge C y
      linarith
    rw [hV]
    have : (U.card : ℝ) ≤ A.card := by exact_mod_cast hUR
    push_cast; linarith

/-- the integrated form: main case `2a < v`, `I ≤ m` of lem:cj-prefix-rank -/
theorem prefix_rank_main (C : Clock Ω ν σ a d) (hσH : σ ∈ H) (h3 : 3 * d ≤ 1 + 2 * a) (h2a : 2 * a < d)
    (I : ℕ) (hI1 : 1 ≤ I) (hIm : I ≤ H.index)
    (hmin : ∀ K : AddSubgroup Q, H ≤ K → ν ∉ K → K.index < I → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k) :
    2 * (∑ y : Q ⧸ H, sc Ω H y d) / d - (1 - 2 * a / d) / I ≤ (actSet Ω d H).card / (H.index : ℝ) := by
  have hd : 0 < d := C.ha.trans_le C.had
  set A := actSet Ω d H
  set R : ℝ := (A.card : ℝ)
  set m : ℝ := (H.index : ℝ)
  have hm : 0 < m := index_pos H
  have hIr : (0 : ℝ) < I := by exact_mod_cast hI1
  set μ := ∑ y : Q ⧸ H, sc Ω H y d
  set D := ∑ y ∈ A, dfc Ω d H y
  have hDμ : D = R - m * μ / d := sum_dfc_act C
  have hδ : a / d < 1 / 2 := by rw [div_lt_iff₀ hd]; linarith
  have hδ0 : 0 ≤ a / d := div_nonneg C.ha.le hd.le
  have h12 : 0 ≤ 1 - 2 * a / d := by
    have : 2 * a / d = 2 * (a / d) := by ring
    linarith
  by_cases hD2 : R / 2 ≤ D
  · -- `m μ/v ≤ R/2`
    have h1 : m * μ / d ≤ R / 2 := by linarith
    have h2 : 2 * μ / d ≤ R / m := by
      rw [le_div_iff₀ hm]
      have : m * μ / d * 2 = 2 * μ / d * m := by ring
      linarith
    have : 0 ≤ (1 - 2 * a / d) / I := div_nonneg h12 hIr.le
    linarith
  push Not at hD2
  -- the integral over `s ∈ (0,1)`
  set E := A.erase 0
  have h0A : (0 : Q ⧸ H) ∈ A := mem_actSet.2 (zero_active C)
  have hE : (E.card : ℝ) = R - 1 := by
    rw [Finset.card_erase_of_mem h0A]; push_cast [Finset.card_pos.2 ⟨0, h0A⟩]; ring
  have hlam : 0 ≤ m / I - 1 := by
    rw [sub_nonneg, le_div_iff₀ hIr, one_mul]; show (I : ℝ) ≤ (H.index : ℝ); exact_mod_cast hIm
  have hint := cost_integral E (dfc Ω d H) (fun y _ => dfc_nonneg C y) (fun y _ => dfc_le_one y hd) (a / d)
    (m / I - 1) hδ0 hδ.le hlam (by
      intro s hs0 hs1
      -- reduce to `s ≤ 1/2`
      have key : ∀ t, 0 < t → t ≤ 1 / 2 →
          ((E.filter fun y => dfc Ω d H y < t).card : ℝ) + (E.filter fun y => dfc Ω d H y < 1 - t).card ≤
            E.card + (if a / d < t then m / I - 1 else 0) := by
        intro t ht0 ht2
        have hp := pr_pair C hσH h3 I hI1 hIm hmin hD2 t ht0 ht2
        rw [card_Cset, card_Cset] at hp
        push_cast at hp
        rw [hE]
        split_ifs at hp ⊢ <;> linarith
      by_cases hs2 : s ≤ 1 / 2
      · have := key s hs0 hs2
        have hc : (a / d < s ∧ s < 1 - a / d) ↔ a / d < s := ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩
        simp only [hc]; exact this
      · push Not at hs2
        have := key (1 - s) (by linarith) (by linarith)
        rw [show 1 - (1 - s) = s by ring] at this
        have hc : (a / d < s ∧ s < 1 - a / d) ↔ a / d < 1 - s := ⟨fun h => by linarith, fun h => ⟨by linarith, by linarith⟩⟩
        simp only [hc]; linarith)
  -- `Σ_E (1 - def) = (R - D) - 1 + def(0)`
  have hsumE : ∑ y ∈ E, (1 - dfc Ω d H y) = R - D - 1 + dfc Ω d H 0 := by
    have h1 : ∑ y ∈ E, (1 - dfc Ω d H y) + (1 - dfc Ω d H 0) = ∑ y ∈ A, (1 - dfc Ω d H y) :=
      Finset.sum_erase_add A (fun y => 1 - dfc Ω d H y) h0A
    have h2 : ∑ y ∈ A, (1 - dfc Ω d H y) = R - D := by
      rw [Finset.sum_sub_distrib]; simp [R, D]
    linarith
  have h0 := dfc_ge C (0 : Q ⧸ H)
  rw [hsumE, hE] at hint
  -- `2(R - D) ≤ R + (m/I)(1 - 2a/v)`
  have hmain : 2 * (m * μ / d) ≤ R + m / I * (1 - 2 * a / d) := by
    have e : 2 * a / d = 2 * (a / d) := by ring
    rw [hDμ] at hint
    nlinarith
  rw [le_div_iff₀ hm]
  have : (2 * μ / d - (1 - 2 * a / d) / I) * m = 2 * (m * μ / d) - m / I * (1 - 2 * a / d) := by ring
  linarith

/-- the score is carried by the active classes; a class bound `I·sc ≤ B` gives `I·μ ≤ R·B` -/
theorem score_le_rank {v B : ℝ} (hB : ∀ y ∈ actSet Ω v H, (H.index : ℝ) * sc Ω H y v ≤ B) :
    (H.index : ℝ) * ∑ y : Q ⧸ H, sc Ω H y v ≤ (actSet Ω v H).card * B := by
  have hscore : ∑ y : Q ⧸ H, sc Ω H y v = ∑ y ∈ actSet Ω v H, sc Ω H y v := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (Active Ω v H)]
    have : ∑ y ∈ Finset.univ.filter (fun y => ¬ Active Ω v H y), sc Ω H y v = 0 :=
      Finset.sum_eq_zero fun y hy => sc_inactive (Finset.mem_filter.1 hy).2
    rw [this, add_zero]; rfl
  rw [hscore, Finset.mul_sum]
  have := Finset.sum_le_sum hB
  simpa [mul_comm] using this

/-- **lem:cj-prefix-rank**. `Ω` target-admissible with first clock `(a,σ)`; `0 < v`, `3v ≤ 1 + 2a`;
`σ ∈ J`, `ν ∉ J`, `m = [Q:J]`; every `K ⊇ J` avoiding `ν` of index `< I` is not half-full at level `v`
(`I ≥ 1`; "`I ≥ Q_0`" form). With `R` the number of `J`-classes active at `v` and `μ(v) = Σ sc_J(·;v)`:
`2μ(v)/v - (1 - 2a/v)^+/I ≤ R/m`. -/
theorem prefix_rank (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) {v : ℝ} (hv : 0 < v) (h3 : 3 * v ≤ 1 + 2 * a)
    (hσJ : σ ∈ H) (hνJ : ν ∉ H) (I : ℕ) (hI1 : 1 ≤ I)
    (hmin : ∀ K : AddSubgroup Q, H ≤ K → ν ∉ K → K.index < I → ∀ k : Q ⧸ K, ¬ HalfFull Ω a v K k) :
    2 * (∑ y : Q ⧸ H, sc Ω H y v) / v - max 0 (1 - 2 * a / v) / I ≤
      (actSet Ω v H).card / (H.index : ℝ) := by
  have hm := index_pos H
  have hIr : (0 : ℝ) < I := by exact_mod_cast hI1
  have hR : (0 : ℝ) ≤ (actSet Ω v H).card := Nat.cast_nonneg _
  have hmax0 : 0 ≤ max 0 (1 - 2 * a / v) / I := div_nonneg (le_max_left _ _) hIr.le
  -- reduce `2μ/v ≤ R/m` from a class bound `I·sc ≤ v/2`
  have from_half : (∀ y ∈ actSet Ω v H, (H.index : ℝ) * sc Ω H y v ≤ v / 2) →
      2 * (∑ y : Q ⧸ H, sc Ω H y v) / v - max 0 (1 - 2 * a / v) / I ≤ (actSet Ω v H).card / (H.index : ℝ) := by
    intro hB
    have h1 := score_le_rank hB
    have h2 : 2 * (∑ y : Q ⧸ H, sc Ω H y v) / v ≤ (actSet Ω v H).card / (H.index : ℝ) := by
      rw [div_le_div_iff₀ hv hm]; nlinarith
    linarith
  rcases le_or_gt v a with hva | hva
  · -- `v ≤ a`: no mass
    apply from_half
    intro y _
    have := classarea_i_a hleast H y v
    rw [max_eq_left (by linarith)] at this
    linarith
  have C : Clock Ω ν σ a v := ⟨hΩ, ha, hva.le, hσ, hleast⟩
  rcases le_or_gt v (2 * a) with hv2 | hv2
  · -- `a < v ≤ 2a`
    apply from_half
    intro y _
    have := classarea_i_a hleast H y v
    rw [max_eq_right (by linarith)] at this
    linarith
  rcases lt_or_ge H.index I with hmI | hmI
  · -- `m < I`: `J` itself is not half-full
    apply from_half
    intro y _
    have hy := hmin H le_rfl hνJ hmI y
    have hs : ∀ u, 0 < u → u ≤ v → str Ω a H y u ≤ a / (2 * H.index) := by
      intro u h0 hu; by_contra hc; push Not at hc; exact hy ⟨u, h0, hu, hc⟩
    have := classarea_iii' hΩ ha hleast H y hva.le hs
    linarith
  · -- main case
    have hmain := prefix_rank_main C hσJ h3 hv2 I hI1 hmI hmin
    rwa [max_eq_right (by rw [sub_nonneg, div_le_one hv]; linarith)]

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.prefix_rank
