module
-- W8T: verbatim copy of CoreJia/Shortcut/G62/PartG/ScreenSound.lean (only the namespace/module prefix renamed to
-- Shortcut.W8T.PG), so that W8T does not depend on G62 modules of the removal list.
public import Shortcut.W8T.PG.CheckSound

@[expose] public section


/-! # Part G: soundness of the screening (`screen1`) and of `checkZ`. -/

set_option autoImplicit false
noncomputable section
open Finset

namespace Shortcut.W8T.PG.ScreenSound

open Shortcut.W8T.PG Core Chk Bridge CheckSound

variable {n c m : ℕ}

/-- the code of an element: 2 in `K`, 1 in `L \ K`, 0 outside `L` -/
def cd (K L : Finset ℕ) (y : ℕ) : ℕ := if y ∈ K then 2 else if y ∈ L then 1 else 0

def cdj (K L : Finset ℕ) (i j : ℕ) : ℕ := if j = i then 0 else cd K L j

theorem mem_kp {i j a b y : ℕ} : y ∈ kp i j a b ↔ (y = i ∧ a = 2) ∨ (y = j ∧ j ≠ i ∧ b = 2) := by
  unfold kp
  by_cases ha : a = 2 <;> by_cases hb : (j ≠ i ∧ b = 2) <;> simp [ha, hb] <;> tauto

theorem mem_lp {i j a b y : ℕ} : y ∈ Chk.lp i j a b ↔ (y = i ∧ 1 ≤ a) ∨ (y = j ∧ j ≠ i ∧ 1 ≤ b) := by
  unfold Chk.lp
  by_cases ha : 1 ≤ a <;> by_cases hb : (j ≠ i ∧ 1 ≤ b) <;> simp [ha, hb] <;> tauto

theorem cd_two {K L : Finset ℕ} {y : ℕ} : cd K L y = 2 ↔ y ∈ K := by
  unfold cd; split_ifs <;> simp_all

theorem cd_one {K L : Finset ℕ} (hKL : K ⊆ L) {y : ℕ} : 1 ≤ cd K L y ↔ y ∈ L := by
  unfold cd; split_ifs with h1 h2 <;> simp_all
  exact hKL h1

theorem kp_sel {K L : Finset ℕ} {i j y : ℕ} :
    y ∈ kp i j (cd K L i) (cdj K L i j) ↔ (y = i ∨ (y = j ∧ j ≠ i)) ∧ y ∈ K := by
  rw [mem_kp]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, hji, h⟩)
    · exact ⟨Or.inl rfl, cd_two.mp h⟩
    · simp only [cdj, hji, if_false] at h
      exact ⟨Or.inr ⟨rfl, hji⟩, cd_two.mp h⟩
  · rintro ⟨rfl | ⟨rfl, hji⟩, hy⟩
    · exact Or.inl ⟨rfl, cd_two.mpr hy⟩
    · exact Or.inr ⟨rfl, hji, by simp only [cdj, hji, if_false]; exact cd_two.mpr hy⟩

theorem lp_sel {K L : Finset ℕ} (hKL : K ⊆ L) {i j y : ℕ} :
    y ∈ Chk.lp i j (cd K L i) (cdj K L i j) ↔ (y = i ∨ (y = j ∧ j ≠ i)) ∧ y ∈ L := by
  rw [mem_lp]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, hji, h⟩)
    · exact ⟨Or.inl rfl, (cd_one hKL).mp h⟩
    · simp only [cdj, hji, if_false] at h
      exact ⟨Or.inr ⟨rfl, hji⟩, (cd_one hKL).mp h⟩
  · rintro ⟨rfl | ⟨rfl, hji⟩, hy⟩
    · exact Or.inl ⟨rfl, (cd_one hKL).mpr hy⟩
    · exact Or.inr ⟨rfl, hji, by simp only [cdj, hji, if_false]; exact (cd_one hKL).mpr hy⟩

theorem cd_le (K L : Finset ℕ) (y : ℕ) : cd K L y ≤ 2 := by unfold cd; split_ifs <;> omega

theorem mem_codes (K L : Finset ℕ) (i j : ℕ) : (cd K L i, cdj K L i j) ∈ codes i j := by
  have h1 := cd_le K L i
  have h2 := cd_le K L j
  unfold codes cdj
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    interval_cases (cd K L i) <;> simp
  · simp only [hij, if_false, Ne.symm hij]
    interval_cases (cd K L i) <;> interval_cases (cd K L j) <;> simp

theorem bad_false (D : Data n c m) {K L : Finset ℕ} (hv : Valid D K L) {Zl : List ℕ} (hZ : Rep Zl D.Z)
    {k l : ℕ} (hk : k ∈ K) (hl : l ∈ L) : bad n c Zl k l = false := by
  unfold bad
  rw [List.any_eq_false]
  intro a ha
  simp only [beq_iff_eq]
  exact hv.avoid a ((rep_iff hZ a).mp ha) k hk l hl

theorem opt_mem (D : Data n c m) {K L : Finset ℕ} (hv : Valid D K L) {Zl : List ℕ} (hZ : Rep Zl D.Z)
    (z i : ℕ) : (cd K L i, cdj K L i (pj n c z i)) ∈ opts n c z Zl (Dset n c Zl) i := by
  unfold opts
  rw [List.mem_filter]
  refine ⟨mem_codes K L i _, ?_⟩
  simp only [optOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨_, hyL⟩ := (lp_sel hv.KL).mp hy
    have hyA := hv.LA hyL
    refine mem_Dset.mpr ⟨Finset.mem_range.mp (D.hA hyA), fun a ha a' ha' => ?_⟩
    exact D.hole y hyA a ((rep_iff hZ a).mp ha) a' ((rep_iff hZ a').mp ha')
  · intro y hy
    rw [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hz : Zl.contains y = true
    · right
      have hyK := hv.ZK ((hZ y).mp hz)
      rw [List.contains_iff_mem, kp_sel]
      refine ⟨?_, hyK⟩
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact Or.inl rfl
      · by_cases hji : pj n c z i = i
        · exact Or.inl hji
        · exact Or.inr ⟨rfl, hji⟩
    · left; simpa using hz
  · unfold badL
    rw [List.any_eq_false]
    intro k hk
    rw [Bool.not_eq_true, List.any_eq_false]
    intro l hl
    rw [Bool.not_eq_true]
    exact bad_false D hv hZ ((kp_sel).mp hk).2 ((lp_sel hv.KL).mp hl).2

theorem getD_range_map {α : Type} (f : ℕ → α) (d : α) {y : ℕ} (hy : y < n) :
    ((Array.range n).map f).getD y d = f y := by
  simp [Array.getD_eq_getD_getElem?, hy]

/-- the per-element screening contribution -/
def FF (K L : Finset ℕ) (p : Row) (k : ICorner) (y : ℕ) : ℤ :=
  (if y ∈ K then fI p.1 p.2 k y else 0) + (if y ∈ L then gI p.1 p.2 k y else 0)

theorem scI_cd {K L : Finset ℕ} (hKL : K ⊆ L) (p : Row) (k : ICorner) {y : ℕ} (hy : y < n) :
    scI ((Array.range n).map (fI p.1 p.2 k)) ((Array.range n).map (gI p.1 p.2 k)) y (cd K L y) =
      FF K L p k y := by
  unfold scI cd FF
  rw [getD_range_map _ _ hy, getD_range_map _ _ hy]
  by_cases hK : y ∈ K
  · simp [hK, hKL hK]
  · by_cases hL : y ∈ L <;> simp [hK, hL]

theorem score_sel {K L : Finset ℕ} (hKL : K ⊆ L) (p : Row) (k : ICorner) {i j : ℕ} (hi : i < n) (hj : j < n) :
    scoreI ((Array.range n).map (fI p.1 p.2 k)) ((Array.range n).map (gI p.1 p.2 k)) i j (cd K L i)
      (cdj K L i j) = FF K L p k i + (if j ≠ i then FF K L p k j else 0) := by
  unfold scoreI cdj
  by_cases hji : j = i
  · simp [hji, scI_cd hKL p k hi]
  · simp only [hji, if_false, ne_eq, not_false_eq_true, if_true]
    rw [scI_cd hKL p k hi, scI_cd hKL p k hj]

theorem pjOK_spec (h : pjOK n c = true) : 0 < n ∧ ∀ z < n, ∀ i < n, pj n c z (pj n c z i) = i := by
  unfold pjOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact ⟨h.1, h.2⟩

theorem pj_lt (hn : 0 < n) (z i : ℕ) : pj n c z i < n := Nat.mod_lt _ hn


theorem sum_map_sub' {α : Type} (l : List α) (f g : α → ℤ) :
    (l.map fun i => f i - g i).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

/-- `screen1` on the orbit list, with the `let`s and the `zip` unfolded -/
def scoF (n c z : ℕ) (p : Row) (k : ICorner) (i : ℕ) (ab : ℕ × ℕ) : ℤ :=
  scoreI ((Array.range n).map (fI (↑p.1) p.2 k)) ((Array.range n).map (gI (↑p.1) p.2 k)) i (pj n c z i) ab.1 ab.2

def topF (n c z : ℕ) (Z D : List ℕ) (p : Row) (k : ICorner) (i : ℕ) : ℤ :=
  maxL ((opts n c z Z D i).map (scoF n c z p k i))

def slotF (n c z : ℕ) (Z D : List ℕ) (p : Row) (k : ICorner) (i : ℕ) (ab : ℕ × ℕ) : ℤ × List ℕ × List ℕ :=
  (topF n c z Z D p k i - scoF n c z p k i ab, kp i (pj n c z i) ab.1 ab.2, Chk.lp i (pj n c z i) ab.1 ab.2)

theorem screen1_eq (Z D : List ℕ) (z : ℕ) (tab : List Row) (p : Row) (k : ICorner) :
    screen1 n c m Z D z tab (orbs n c z Z D) p k =
      (decide (constI n Z D (↑p.1) k + ((reps n c z).map (topF n c z Z D p k)).sum ≤ 0) ||
        dfs n c Z (priceOK n c m Z D z tab)
          ((reps n c z).map fun i => (opts n c z Z D i).map (slotF n c z Z D p k i))
          (constI n Z D (↑p.1) k + ((reps n c z).map (topF n c z Z D p k)).sum) [] []) := by
  unfold screen1 orbs slotF topF scoF
  simp only [List.zip_map', List.map_map, Function.comp_def]


theorem screen_leaf (D : Data n c m) {K L : Finset ℕ} (hv : Valid D K L) {Zl : List ℕ} (hZ : Rep Zl D.Z)
    (hpj : pjOK n c = true) {tab : List Row} {p : Row} {k : ICorner}
    (h : screen1 n c m Zl (Dset n c Zl) D.z tab (orbs n c D.z Zl (Dset n c Zl)) p k = true)
    (hpos : 0 < constI n Zl (Dset n c Zl) p.1 k + ∑ i ∈ range n, FF K L p k i) :
    ∃ Kl Ll, Rep Kl K ∧ Rep Ll L ∧ priceOK n c m Zl (Dset n c Zl) D.z tab Kl Ll = true := by
  obtain ⟨hn, hinv⟩ := pjOK_spec hpj
  have hz : D.z < n := Finset.mem_range.mp (D.hA (D.hZA D.hzZ))
  have hinv' : ∀ i < n, pj n c D.z (pj n c D.z i) = i := hinv D.z hz
  rw [screen1_eq] at h
  have hRmem : ∀ i ∈ reps n c D.z, i < n := by
    intro i hi; unfold reps at hi; exact List.mem_range.mp (List.mem_filter.mp hi).1
  have hle : ∀ i ∈ reps n c D.z, scoF n c D.z p k i (cd K L i, cdj K L i (pj n c D.z i)) ≤ topF n c D.z Zl (Dset n c Zl) p k i := fun i _ =>
    le_maxL (List.mem_map_of_mem (opt_mem D hv hZ D.z i))
  -- the orbit sum
  have hsc : ((reps n c D.z).map fun i => scoF n c D.z p k i (cd K L i, cdj K L i (pj n c D.z i))).sum = ∑ i ∈ range n, FF K L p k i := by
    unfold reps
    rw [list_filter_sum]
    rw [Finset.sum_congr rfl (g := fun i => FF K L p k i + if pj n c D.z i ≠ i then FF K L p k (pj n c D.z i) else 0)]
    · have := sum_orbits (n := n) (fun i => pj n c D.z i) (fun i _ => pj_lt hn D.z i) hinv' (FF K L p k)
      simpa using this
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact score_sel hv.KL p k hi.1 (pj_lt hn D.z i)
  have htops : ((reps n c D.z).map fun i => scoF n c D.z p k i (cd K L i, cdj K L i (pj n c D.z i))).sum ≤ ((reps n c D.z).map (topF n c D.z Zl (Dset n c Zl) p k)).sum :=
    List.sum_le_sum (fun i hi => hle i hi)
  have hr : ¬ (constI n Zl (Dset n c Zl) (↑p.1) k + ((reps n c D.z).map (topF n c D.z Zl (Dset n c Zl) p k)).sum ≤ 0) := by
    rw [hsc] at htops; omega
  rw [Bool.or_eq_true, decide_eq_true_eq] at h
  have hd := h.resolve_left hr
  have hsel : ∃ sel, sel = (reps n c D.z).map fun i => slotF n c D.z Zl (Dset n c Zl) p k i (cd K L i, cdj K L i (pj n c D.z i)) := ⟨_, rfl⟩
  obtain ⟨sel, hsel⟩ := hsel
  have hF : List.Forall₂ (fun e o => e ∈ o) sel ((reps n c D.z).map fun i => (opts n c D.z Zl (Dset n c Zl) i).map (slotF n c D.z Zl (Dset n c Zl) p k i)) := by
    rw [hsel, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply List.forall₂_same.mpr
    intro i _
    exact List.mem_map_of_mem (f := slotF n c D.z Zl (Dset n c Zl) p k i) (opt_mem D hv hZ D.z i)
  have hnn : ∀ e ∈ sel, 0 ≤ e.1 := by
    intro e he
    rw [hsel] at he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    simp only [slotF]
    linarith [hle i hi]
  have hsum : (sel.map (·.1)).sum < constI n Zl (Dset n c Zl) (↑p.1) k + ((reps n c D.z).map (topF n c D.z Zl (Dset n c Zl) p k)).sum := by
    rw [hsel, List.map_map]
    simp only [Function.comp_def, slotF]
    rw [sum_map_sub']
    linarith [hsc, hpos]
  have hbad : ∀ k' ∈ [] ++ sel.flatMap (·.2.1), ∀ l ∈ [] ++ sel.flatMap (·.2.2), bad n c Zl k' l = false := by
    intro k' hk l hl
    simp only [List.nil_append, List.mem_flatMap, hsel, List.mem_map, slotF] at hk hl
    obtain ⟨_, ⟨i, _, rfl⟩, hk⟩ := hk
    obtain ⟨_, ⟨i', _, rfl⟩, hl⟩ := hl
    exact bad_false D hv hZ (kp_sel.mp hk).2 ((lp_sel hv.KL).mp hl).2
  have hleaf := dfs_sound Zl (priceOK n c m Zl (Dset n c Zl) D.z tab) _ sel _ [] [] hF hnn hsum hbad hd
  simp only [List.nil_append] at hleaf
  have hrepr : ∀ y < n, ∃ i ∈ reps n c D.z, y = i ∨ (y = pj n c D.z i ∧ pj n c D.z i ≠ i) := by
    intro y hyn
    by_cases hyle : y ≤ pj n c D.z y
    · refine ⟨y, ?_, Or.inl rfl⟩
      unfold reps
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hyn, by simpa using hyle⟩
    · have hi : pj n c D.z (pj n c D.z y) = y := hinv' y hyn
      refine ⟨pj n c D.z y, ?_, Or.inr ⟨hi.symm, by omega⟩⟩
      unfold reps
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (pj_lt hn D.z y), by rw [hi]; simp; omega⟩
  refine ⟨_, _, ?_, ?_, hleaf⟩
  · intro y
    rw [List.contains_iff_mem, List.mem_flatMap]
    constructor
    · rintro ⟨e, he, hy⟩
      rw [hsel] at he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact (kp_sel.mp hy).2
    · intro hy
      have hyn : y < n := Finset.mem_range.mp (D.hA (hv.LA (hv.KL hy)))
      obtain ⟨i, hi, hyi⟩ := hrepr y hyn
      exact ⟨_, hsel ▸ List.mem_map_of_mem hi, kp_sel.mpr ⟨hyi, hy⟩⟩
  · intro y
    rw [List.contains_iff_mem, List.mem_flatMap]
    constructor
    · rintro ⟨e, he, hy⟩
      rw [hsel] at he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact ((lp_sel hv.KL).mp hy).2
    · intro hy
      have hyn : y < n := Finset.mem_range.mp (D.hA (hv.LA hy))
      obtain ⟨i, hi, hyi⟩ := hrepr y hyn
      exact ⟨_, hsel ▸ List.mem_map_of_mem hi, (lp_sel hv.KL).mpr ⟨hyi, hy⟩⟩


theorem rowOK_spec {p : Row} (h : rowOK n p = true) :
    0 < p.1 ∧ (∀ i < n, 0 ≤ p.2.getD i 0) ∧ 2 * ∑ i ∈ range n, p.2.getD i 0 ≤ n * (p.1 : ℤ) := by
  unfold rowOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  unfold sumZ at h3
  have e := list_filter_sum (n := n) (fun _ => true) (fun i => p.2.getD i 0)
  simp only [List.filter_true] at e
  rw [e] at h3
  simpa using h3




end Shortcut.W8T.PG.ScreenSound
