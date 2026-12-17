module
public import Mathlib.Tactic
public import Shortcut.W8T.Model.TRows
public import Shortcut.W8T.Model.Group2p
public import Shortcut.W8T.Model.Sorted
public import Shortcut.W8T.R8Full.Closed

@[expose] public section


/-!
# `lem:cj-doubleprime`, scalar level

`doubleprime_scalar`: for `p ∈ {7,11}`, the class rows `TRows` on `ZMod (2p)` with an even target `c`, a nonempty
half-full set injecting modulo `p`, and the budget rows `B ≥ 1-h/4`, `pB ≥ j - j(j-1)h/(2(p-1))` imply `S ≤ 2p·B`.
The proof sorts the truncated costs and the births (Kneser growth, reflection, late births) and applies the closed-form
scalar core `R8Full.doubleprime_core`.
-/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Classical
open Finset

namespace Shortcut.W8T.Model
open Shortcut.W8LOW.W8 Shortcut.W8T.R8Full

theorem min_sub {a b c Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hY : 0 ≤ Y) (h : c ≤ a + b) :
    min c Y ≤ min a Y + min b Y := by
  rcases le_total a Y with h1 | h1 <;> rcases le_total b Y with h2 | h2 <;>
    simp only [min_eq_left h1, min_eq_left h2, min_eq_right h1, min_eq_right h2]
  · exact (min_le_left _ _).trans h
  all_goals exact (min_le_right _ _).trans (by linarith)

theorem doubleprime_scalar {p : ℕ} [NeZero (2 * p)] (hp : p = 7 ∨ p = 11) {c s : ZMod (2 * p)}
    (hc : c = 2 • s) {h x S B : ℝ} {A Z K L : Finset (ZMod (2 * p))} {w u : ZMod (2 * p) → ℝ}
    (T : TRows (2 * p) c h x S A Z K L w u) (hZ : Z.Nonempty)
    (hinj : ∀ z ∈ Z, ∀ z' ∈ Z, z.val % p = z'.val % p → z = z') (hB1 : 1 - h / 4 ≤ B)
    (hB2 : ∀ j : ℕ, 1 ≤ j → j < p → (j : ℝ) - j * (j - 1) * h / (2 * (p - 1)) ≤ p * B) :
    S ≤ (2 * p : ℕ) * B := by
  have hpp : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have hp2 : p % 2 = 1 := by rcases hp with rfl | rfl <;> norm_num
  have hp7 : 7 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have h3 := T.h3
  have hx0 := T.x0
  have hx1 := T.x1
  have hB0 : 0 ≤ B := by
    have := hB2 1 le_rfl (by omega)
    have h2 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    norm_num at this
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hcardU : (Finset.univ : Finset (ZMod (2 * p))).card = 2 * p := by rw [Finset.card_univ, ZMod.card]
  -- average loss and the class with the smallest half time
  set t := Z.card with ht
  have ht1 : 1 ≤ t := Finset.card_pos.2 hZ
  have htR : (0 : ℝ) < t := by exact_mod_cast ht1
  set v := (∑ z ∈ Z, (1 - u z)) / t with hv
  have hsumu : ∑ z ∈ Z, u z = t * (1 - v) := by
    rw [hv, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← ht]; field_simp; ring
  have hv0 : 0 ≤ v := div_nonneg (Finset.sum_nonneg fun z hz => by linarith [T.u1 z hz]) htR.le
  obtain ⟨z0, hz0, hzmin⟩ := Finset.exists_min_image Z u hZ
  have huz0 : u z0 ≤ 1 - v := by
    have : (t : ℝ) * u z0 ≤ t * (1 - v) := by
      rw [← hsumu, ht, ← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ hzmin
    exact le_of_mul_le_mul_left this htR
  set Y := h + x - 2 + 2 * v with hY
  have hY0 : 0 < Y := by simp only [hY]; linarith
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    by_cases hi : i = 0
    · rw [hi, T.w0]
    · exact hx0.le.trans (T.wx i hi)
  -- truncated costs
  set W : ZMod (2 * p) → ℝ := fun i => min (w i) Y with hW
  have hW00 : W 0 = 0 := by simp only [hW, T.w0]; exact min_eq_left hY0.le
  have hWnn : ∀ i, 0 ≤ W i := fun i => le_min (hw0 i) hY0.le
  have hWY : ∀ i, W i ≤ Y := fun i => min_le_right _ _
  have hWsub : ∀ i j, W (i + j) ≤ W i + W j := fun i j => min_sub (hw0 i) (hw0 j) hY0.le (T.wsub i j)
  have hWlt : ∀ i, ∀ α, W i ≤ α → α < Y → w i ≤ α := fun i α h1 h2 => by
    rcases min_le_iff.1 h1 with h | h
    · exact h
    · linarith
  obtain ⟨ws, hws⟩ := exists_sorted (Finset.univ : Finset (ZMod (2 * p))) W
  obtain ⟨us, hus⟩ := exists_sorted Z u
  obtain ⟨bs, hbs⟩ := exists_sorted L (bv x w)
  set l := L.card with hl
  set k := K.card with hk
  have hwsnn : ∀ i, i < 2 * p → 0 ≤ ws i := fun i hi => hws.ge (fun x _ => hWnn x) (by rw [hcardU]; exact hi)
  have hwsY : ∀ i, i < 2 * p → ws i ≤ Y := fun i hi => hws.le (fun x _ => hWY x) (by rw [hcardU]; exact hi)
  -- sublevel sets
  set P : ℕ → Finset (ZMod (2 * p)) := fun i => Finset.univ.filter fun g => W g ≤ ws i with hP
  have hPcard : ∀ i, i < 2 * p → i + 1 ≤ (P i).card := fun i hi => hws.count (by rw [hcardU]; exact hi)
  have hP0 : ∀ i, i < 2 * p → (0 : ZMod (2 * p)) ∈ P i := fun i hi => by
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, hW00]; exact hwsnn i hi
  have hPadd : ∀ i j, ∀ g ∈ P i + P j, W g ≤ ws i + ws j := fun i j g hg => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hg
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact (hWsub a b).trans (add_le_add ha hb)
  have hZL : Z ⊆ L := T.ZK.trans T.KL
  have hzz : c - z0 - z0 = 2 • (s - z0) := by rw [hc, smul_sub, two_nsmul z0]; abel
  -- Kneser growth of the sorted costs
  have growth : ∀ i j, i < 2 * p → j < 2 * p → i + j - (i % 2) * (j % 2) < 2 * p →
      ws (i + j - (i % 2) * (j % 2)) ≤ ws i + ws j := by
    intro i j hi hj hij
    rcases le_or_gt Y (ws i + ws j) with hc1 | hc1
    · exact (hwsY _ hij).trans hc1
    have hnot : 2 • (s - z0) ∉ P i + P j := by
      intro hmem
      have h1 := hWlt _ _ (hPadd i j _ hmem) hc1
      have h2 := T.uz z0 hz0 z0 hz0
      rw [hzz] at h2
      simp only [hY] at hc1
      linarith
    have hg := pair_growth hpp (hP0 i hi) (hP0 j hj) hnot (hPcard i hi) (hPcard j hj)
    rw [hws.le_iff _ (by rw [hcardU]; exact hij)]
    refine lt_of_lt_of_le ?_ (hg.trans (card_le_card fun g hgm => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hPadd i j g hgm))
    have : (i % 2) * (j % 2) ≤ i + j := by
      rcases Nat.mod_two_eq_zero_or_one i with e | e <;> rcases Nat.mod_two_eq_zero_or_one j with e' | e' <;>
        rw [e, e'] <;> omega
    omega
  -- reflection of the sorted costs
  have refl : ∀ i j, i + j + t = 2 * p → Y ≤ ws i + ws j := by
    intro i j hij
    by_contra hc1
    push Not at hc1
    have hi : i < 2 * p := by omega
    have hj : j < 2 * p := by omega
    have hone : ∀ r ∈ range t, h + x ≤ us r + us (t - 1 - r) + (ws i + ws j) := by
      intro r hr
      rw [mem_range] at hr
      have hr' : t - 1 - r < t := by omega
      have hmem := four_full hpp hp2 (Z := Z) (Z1 := Z.filter fun z => u z ≤ us r)
        (Z2 := Z.filter fun z => u z ≤ us (t - 1 - r)) (Finset.filter_subset _ _) (Finset.filter_subset _ _) hinj
        (z := z0) (Finset.mem_filter.2 ⟨hz0, hus.ge hzmin hr⟩) (Finset.mem_filter.2 ⟨hz0, hus.ge hzmin hr'⟩)
        (hP0 i hi) (hP0 j hj) ht1 (by have := hus.count hr; have := hus.count hr'; omega)
        (hPcard i hi) (hPcard j hj) hij hc
      rw [add_assoc] at hmem
      obtain ⟨y, hy, g, hg, hyg⟩ := Finset.mem_add.1 hmem
      obtain ⟨z1, hz1, z2, hz2, rfl⟩ := Finset.mem_add.1 hy
      obtain ⟨hz1, hu1⟩ := Finset.mem_filter.1 hz1
      obtain ⟨hz2, hu2⟩ := Finset.mem_filter.1 hz2
      have h1 := hWlt _ _ (hPadd i j _ hg) hc1
      have h2 := T.uz z1 hz1 z2 hz2
      rw [show c - z1 - z2 = g by rw [← hyg]; abel] at h2
      linarith
    have hs := Finset.sum_le_sum hone
    simp only [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul] at hs
    rw [Finset.sum_range_reflect us t, ht, hus.sum, ← ht, hsumu] at hs
    simp only [hY] at hc1
    nlinarith
  -- late births
  have big : ∀ i, 2 * p + 2 ≤ i + k + l → i < l → h + x - 3 + v ≤ bs i := by
    intro i hi1 hi2
    by_contra hc1
    push Not at hc1
    have hcnt := hbs.lt_count hi2 hc1
    set E := (Finset.univ : Finset (ZMod (2 * p))).filter fun g => w g < h + x - 3 + v
    have hsub : (L.filter fun g => bv x w g < h + x - 3 + v) ⊆ E := by
      intro g hg
      obtain ⟨_, hg2⟩ := Finset.mem_filter.1 hg
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      unfold bv at hg2
      split_ifs at hg2 with h0
      · rw [h0, T.w0]; linarith
      · exact hg2
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) hcnt)
    have hE : i + 1 ≤ E.card := hcnt.trans (card_le_card hsub)
    have hkl3 : 2 * p + 3 ≤ K.card + L.card + E.card := by omega
    have hmem := four_big hpp hp2 (T.ZK hz0) (hZL hz0)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [T.w0]; linarith⟩ : (0 : ZMod (2 * p)) ∈ E)
      hkl3 (Finset.mem_filter.1 hy).1 (hsub hy) hc
    obtain ⟨y1, hy1, g, hg, hyg⟩ := Finset.mem_add.1 hmem
    obtain ⟨y2, hy2, j, hj, rfl⟩ := Finset.mem_add.1 hy1
    obtain ⟨z1, hz1, i', hi', rfl⟩ := Finset.mem_add.1 hy2
    rw [Finset.mem_singleton] at hz1
    subst hz1
    have h1 := T.wk z1 hz0 i' hi' j hj
    rw [show c - z1 - i' - j = g by rw [← hyg]; abel] at h1
    have h2 := (Finset.mem_filter.1 hg).2
    linarith
  -- cardinalities
  have hktl : t ≤ k ∧ k ≤ l := ⟨card_le_card T.ZK, card_le_card T.KL⟩
  have hA : A.card + 2 * t ≤ 2 * p + 1 := by
    have hcZ : c ∉ Z + Z := fun hm => by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.1 hm
      exact T.av2 a ha b hb [] (by simp) (by simp; linarith) (by simpa using hab)
    have hd := double_card hpp hinj hZ hc hcZ
    have hdis : Disjoint A ((Z + Z).image fun g => c - g) := by
      rw [Finset.disjoint_left]
      intro a ha hm
      obtain ⟨g, hg, hga⟩ := Finset.mem_image.1 hm
      obtain ⟨z1, hz1, z2, hz2, rfl⟩ := Finset.mem_add.1 hg
      exact T.av2 z1 hz1 z2 hz2 [a] (by simpa using ha) (by simp; linarith) (by simp [← hga])
    have hcd := (Finset.card_union_of_disjoint hdis).symm.trans_le (Finset.card_le_univ _)
    rw [ZMod.card, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)] at hcd
    omega
  have hlA : l ≤ A.card := card_le_card T.LA
  have hkl : k + l ≤ 2 * p := by
    have hdis : Disjoint K (L.image fun g => c - z0 - g) := by
      rw [Finset.disjoint_left]
      intro a ha hm
      obtain ⟨g, hg, hga⟩ := Finset.mem_image.1 hm
      exact T.avk z0 hz0 a ha g hg [] (by simp) (by simp; linarith) (by rw [← hga, List.sum_nil]; abel)
    have hcd := (Finset.card_union_of_disjoint hdis).symm.trans_le (Finset.card_le_univ _)
    rwa [ZMod.card, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)] at hcd
  -- the births
  have hbnn : ∀ i ∈ L, x ≤ bv x w i := fun i _ => by
    unfold bv; split_ifs with h0
    · exact le_rfl
    · exact T.wx i h0
  have hWb : ∀ i ∈ L, W i ≤ bv x w i := fun i _ => by
    unfold bv; split_ifs with h0
    · rw [h0, hW00]; exact hx0.le
    · exact min_le_left _ _
  have hws0 : ws 0 = 0 := by
    refine le_antisymm ?_ (hwsnn 0 (by omega))
    rw [hws.le_iff 0 (by rw [hcardU]; omega)]
    exact Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hW00.le⟩⟩
  have C : Costs (2 * p - t) (h + x - 2 + 2 * v) ws :=
    { Y0 := hY0.le
      zero := hws0
      mono := fun i j hij hj => hws.mono i j hij (by rw [hcardU]; omega)
      step := fun i j hij => growth i j (by omega) (by omega) (by omega)
      refl := fun i j hij => refl i j (by omega) }
  have dsum : ∑ i ∈ range t, bs i ≤ t * (1 - v - x / 2) := by
    have e2 := hbs.sum_le hZL
    have e3 : ∑ z ∈ Z, bv x w z ≤ ∑ z ∈ Z, (u z - x / 2) :=
      Finset.sum_le_sum fun z hz => by linarith [T.ub z hz]
    rw [Finset.sum_sub_distrib, hsumu, Finset.sum_const, nsmul_eq_mul, ← ht] at e3
    linarith
  have hcore := doubleprime_core hp ht1 hktl.1 hktl.2 (by omega) hkl h3 hx0.le hv0 C
    (fun i hi => hbs.ge hbnn hi) (fun i hi => hws.le_of_subset hbs (Finset.subset_univ _) hWb hi)
    (fun i hi1 hi2 => big i (by omega) hi2) dsum hB1 hB2
  -- the score
  have hscore := T.score
  have eK : ∑ i ∈ K, (1 - bv x w i) ≤ k - ∑ i ∈ range k, bs i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have := hbs.sum_le T.KL
    linarith
  have eL : ∑ i ∈ L, (1 - bv x w i) = l - ∑ i ∈ range l, bs i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hbs.sum]
  have eZ : ∑ z ∈ Z, (1 - u z) = t * v := by rw [hv]; field_simp
  push_cast
  have hAr : (A.card : ℝ) + 2 * t ≤ 2 * p + 1 := by exact_mod_cast hA
  have hAx := mul_le_mul_of_nonneg_right hAr hx0.le
  rw [eL, eZ] at hscore
  nlinarith

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.doubleprime_scalar
