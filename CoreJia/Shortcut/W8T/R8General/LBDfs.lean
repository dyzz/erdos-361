module
public import Shortcut.W8T.R8General.LBConf
public import Shortcut.W8T.PG.ScreenSound

@[expose] public section


/-! # W8T: soundness of the orbit branch and bound (`screenG`), generic in the score arrays

Adapted from G62 `ScreenSound.screen_leaf` (which is stated for G62's own score arrays and `Data`): if the
total score `r0 + Σ_i FF_i` of a valid `(K, L)` is positive, the search reaches the leaf `(K, L)`. -/

set_option autoImplicit false
noncomputable section
open Finset

namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.PG Chk CheckSound ScreenSound

variable {n c : ℕ}

theorem bad_false' {Zl : List ℕ} {K L : Finset ℕ} (hav : ∀ a ∈ Zl, ∀ k ∈ K, ∀ l ∈ L, (a + k + l) % n ≠ c)
    {k l : ℕ} (hk : k ∈ K) (hl : l ∈ L) : bad n c Zl k l = false := by
  unfold bad
  rw [List.any_eq_false]
  intro a ha
  simp only [beq_iff_eq]
  exact hav a ha k hk l hl

theorem opt_mem' {Zl Dl : List ℕ} {K L : Finset ℕ} (hKL : K ⊆ L) (hLD : ∀ y ∈ L, Dl.contains y = true)
    (hZK : ∀ y ∈ Zl, y ∈ K) (hav : ∀ a ∈ Zl, ∀ k ∈ K, ∀ l ∈ L, (a + k + l) % n ≠ c) (z i : ℕ) :
    (cd K L i, cdj K L i (pj n c z i)) ∈ opts n c z Zl Dl i := by
  unfold opts
  rw [List.mem_filter]
  refine ⟨mem_codes K L i _, ?_⟩
  simp only [optOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨_, hyL⟩ := (lp_sel hKL).mp hy
    exact hLD y hyL
  · intro y hy
    rw [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hz : Zl.contains y = true
    · right
      have hyK := hZK y (by simpa using hz)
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
    exact bad_false' hav ((kp_sel).mp hk).2 ((lp_sel hKL).mp hl).2

/-- the per-element score of a selection -/
def FFg (fa ga : Array ℤ) (K L : Finset ℕ) (y : ℕ) : ℤ :=
  (if y ∈ K then fa.getD y 0 else 0) + (if y ∈ L then ga.getD y 0 else 0)

theorem scI_cd' {K L : Finset ℕ} (hKL : K ⊆ L) (fa ga : Array ℤ) (y : ℕ) :
    scI fa ga y (cd K L y) = FFg fa ga K L y := by
  unfold scI cd FFg
  by_cases hK : y ∈ K
  · simp [hK, hKL hK]
  · by_cases hL : y ∈ L <;> simp [hK, hL]

theorem score_sel' {K L : Finset ℕ} (hKL : K ⊆ L) (fa ga : Array ℤ) (i j : ℕ) :
    scoreI fa ga i j (cd K L i) (cdj K L i j) = FFg fa ga K L i + (if j ≠ i then FFg fa ga K L j else 0) := by
  unfold scoreI cdj
  by_cases hji : j = i
  · simp [hji, scI_cd' hKL]
  · simp only [hji, if_false, ne_eq, not_false_eq_true, if_true]
    rw [scI_cd' hKL, scI_cd' hKL]

def scoF (n c z : ℕ) (fa ga : Array ℤ) (i : ℕ) (ab : ℕ × ℕ) : ℤ :=
  scoreI fa ga i (pj n c z i) ab.1 ab.2

def topF (n c z : ℕ) (Z D : List ℕ) (fa ga : Array ℤ) (i : ℕ) : ℤ :=
  maxL ((opts n c z Z D i).map (scoF n c z fa ga i))

def slotF (n c z : ℕ) (Z D : List ℕ) (fa ga : Array ℤ) (i : ℕ) (ab : ℕ × ℕ) : ℤ × List ℕ × List ℕ :=
  (topF n c z Z D fa ga i - scoF n c z fa ga i ab, kp i (pj n c z i) ab.1 ab.2, Chk.lp i (pj n c z i) ab.1 ab.2)

theorem screenG_eq (Z D : List ℕ) (z : ℕ) (leaf : List ℕ → List ℕ → Bool) (fa ga : Array ℤ) (r0 : ℤ) :
    screenG n c Z leaf (orbs n c z Z D) fa ga r0 =
      (decide (r0 + ((reps n c z).map (topF n c z Z D fa ga)).sum ≤ 0) ||
        dfs n c Z leaf ((reps n c z).map fun i => (opts n c z Z D i).map (slotF n c z Z D fa ga i))
          (r0 + ((reps n c z).map (topF n c z Z D fa ga)).sum) [] []) := by
  unfold screenG orbs slotF topF scoF
  simp only [List.zip_map', List.map_map, Function.comp_def]

theorem screen_leaf' {Zl Dl : List ℕ} {z : ℕ} (hz : z < n) {K L : Finset ℕ} (hKL : K ⊆ L)
    (hLD : ∀ y ∈ L, Dl.contains y = true) (hZK : ∀ y ∈ Zl, y ∈ K)
    (hav : ∀ a ∈ Zl, ∀ k ∈ K, ∀ l ∈ L, (a + k + l) % n ≠ c) (hLr : L ⊆ range n)
    (hpj : pjOK n c = true) {leaf : List ℕ → List ℕ → Bool} {fa ga : Array ℤ} {r0 : ℤ}
    (h : screenG n c Zl leaf (orbs n c z Zl Dl) fa ga r0 = true)
    (hpos : 0 < r0 + ∑ i ∈ range n, FFg fa ga K L i) :
    ∃ Kl Ll, Rep Kl K ∧ Rep Ll L ∧ leaf Kl Ll = true := by
  obtain ⟨hn, hinv⟩ := pjOK_spec hpj
  have hinv' : ∀ i < n, pj n c z (pj n c z i) = i := hinv z hz
  rw [screenG_eq] at h
  have hle : ∀ i ∈ reps n c z, scoF n c z fa ga i (cd K L i, cdj K L i (pj n c z i)) ≤ topF n c z Zl Dl fa ga i :=
    fun i _ => le_maxL (List.mem_map_of_mem (opt_mem' hKL hLD hZK hav z i))
  have hsc : ((reps n c z).map fun i => scoF n c z fa ga i (cd K L i, cdj K L i (pj n c z i))).sum =
      ∑ i ∈ range n, FFg fa ga K L i := by
    unfold reps
    rw [list_filter_sum]
    rw [Finset.sum_congr rfl (g := fun i => FFg fa ga K L i + if pj n c z i ≠ i then FFg fa ga K L (pj n c z i) else 0)]
    · have := sum_orbits (n := n) (fun i => pj n c z i) (fun i _ => pj_lt hn z i) hinv' (FFg fa ga K L)
      simpa using this
    · intro i _
      exact score_sel' hKL fa ga i (pj n c z i)
  have htops : ((reps n c z).map fun i => scoF n c z fa ga i (cd K L i, cdj K L i (pj n c z i))).sum ≤
      ((reps n c z).map (topF n c z Zl Dl fa ga)).sum :=
    List.sum_le_sum (fun i hi => hle i hi)
  have hr : ¬ (r0 + ((reps n c z).map (topF n c z Zl Dl fa ga)).sum ≤ 0) := by
    rw [hsc] at htops; omega
  rw [Bool.or_eq_true, decide_eq_true_eq] at h
  have hd := h.resolve_left hr
  have hsel : ∃ sel, sel = (reps n c z).map fun i => slotF n c z Zl Dl fa ga i (cd K L i, cdj K L i (pj n c z i)) :=
    ⟨_, rfl⟩
  obtain ⟨sel, hsel⟩ := hsel
  have hF : List.Forall₂ (fun e o => e ∈ o) sel
      ((reps n c z).map fun i => (opts n c z Zl Dl i).map (slotF n c z Zl Dl fa ga i)) := by
    rw [hsel, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply List.forall₂_same.mpr
    intro i _
    exact List.mem_map_of_mem (f := slotF n c z Zl Dl fa ga i) (opt_mem' hKL hLD hZK hav z i)
  have hnn : ∀ e ∈ sel, 0 ≤ e.1 := by
    intro e he
    rw [hsel] at he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    simp only [slotF]
    linarith [hle i hi]
  have hsum : (sel.map (·.1)).sum < r0 + ((reps n c z).map (topF n c z Zl Dl fa ga)).sum := by
    rw [hsel, List.map_map]
    simp only [Function.comp_def, slotF]
    rw [sum_map_sub']
    linarith [hsc, hpos]
  have hbad : ∀ k' ∈ [] ++ sel.flatMap (·.2.1), ∀ l ∈ [] ++ sel.flatMap (·.2.2), bad n c Zl k' l = false := by
    intro k' hk l hl
    simp only [List.nil_append, List.mem_flatMap, hsel, List.mem_map, slotF] at hk hl
    obtain ⟨_, ⟨i, _, rfl⟩, hk⟩ := hk
    obtain ⟨_, ⟨i', _, rfl⟩, hl⟩ := hl
    exact bad_false' hav (kp_sel.mp hk).2 ((lp_sel hKL).mp hl).2
  have hleaf := dfs_sound Zl leaf _ sel _ [] [] hF hnn hsum hbad hd
  simp only [List.nil_append] at hleaf
  have hrepr : ∀ y < n, ∃ i ∈ reps n c z, y = i ∨ (y = pj n c z i ∧ pj n c z i ≠ i) := by
    intro y hyn
    by_cases hyle : y ≤ pj n c z y
    · refine ⟨y, ?_, Or.inl rfl⟩
      unfold reps
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hyn, by simpa using hyle⟩
    · have hi : pj n c z (pj n c z y) = y := hinv' y hyn
      refine ⟨pj n c z y, ?_, Or.inr ⟨hi.symm, by omega⟩⟩
      unfold reps
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (pj_lt hn z y), by rw [hi]; simp; omega⟩
  refine ⟨_, _, ?_, ?_, hleaf⟩
  · intro y
    rw [List.contains_iff_mem, List.mem_flatMap]
    constructor
    · rintro ⟨e, he, hy⟩
      rw [hsel] at he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact (kp_sel.mp hy).2
    · intro hy
      have hyn : y < n := Finset.mem_range.mp (hLr (hKL hy))
      obtain ⟨i, hi, hyi⟩ := hrepr y hyn
      exact ⟨_, hsel ▸ List.mem_map_of_mem hi, kp_sel.mpr ⟨hyi, hy⟩⟩
  · intro y
    rw [List.contains_iff_mem, List.mem_flatMap]
    constructor
    · rintro ⟨e, he, hy⟩
      rw [hsel] at he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact ((lp_sel hKL).mp hy).2
    · intro hy
      have hyn : y < n := Finset.mem_range.mp (hLr hy)
      obtain ⟨i, hi, hyi⟩ := hrepr y hyn
      exact ⟨_, hsel ▸ List.mem_map_of_mem hi, (lp_sel hKL).mpr ⟨hyi, hy⟩⟩

end Shortcut.W8T.R8General.LB
