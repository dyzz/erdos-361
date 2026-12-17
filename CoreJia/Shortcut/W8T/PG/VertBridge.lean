module
-- W8T: verbatim copy of CoreJia/Shortcut/G62/PartG/VertBridge.lean (only the namespace/module prefix renamed to
-- Shortcut.W8T.PG), so that W8T does not depend on G62 modules of the removal list.
public import Shortcut.W8T.PG.VertSound
public import Shortcut.W8T.PG.Row

@[expose] public section


/-! # Part G: from the vertex enumeration to symmetric subadditive costs on `ℤ/n`.

`covers_of_labelOK`: if the (decidable) label shape check passes, every symmetric subadditive
`π` (`SymSub n τ π`) is dominated, for every linear objective, by a row of `vtab n τ`. -/

set_option autoImplicit false
noncomputable section
open Finset

namespace Shortcut.W8T.PG.Bridge

open Shortcut.W8T.PG.Poly Shortcut.W8T.PG.Calc Shortcut.W8T.PG.VertSound

/-- symmetric subadditive costs on `ℤ/n` (elements as naturals `< n`) with reflection centre `τ` -/
structure SymSub (n τ : ℕ) (π : ℕ → ℝ) : Prop where
  zero : π 0 = 0
  nonneg : ∀ i < n, 0 ≤ π i
  le_one : ∀ i < n, π i ≤ 1
  refl : ∀ i < n, π i + π ((τ + n - i) % n) = 1
  sub : ∀ i < n, ∀ j < n, π ((i + j) % n) ≤ π i + π j

/-- vertex rows `(2 p₀, (dot (label i) p)_i)`, i.e. `π_i = dot/(2p₀)` -/
def vtab (n τ : ℕ) : List Chk.Row :=
  (vertices n τ).V.map fun p =>
    ((2 * p.getD 0 0).toNat, ((List.range n).map fun i => dot (ids n τ).length (label n τ i) p).toArray)

def isForm (q : ℕ) (g : Array ℤ) (c0 : ℤ) (k : ℕ) (ck : ℤ) : Bool :=
  g.getD 0 0 == c0 && (List.range q).all fun k' => g.getD (k'+1) 0 == (if k' = k then ck else 0)

def labelOK (n τ : ℕ) : Bool :=
  (List.range n).all fun i =>
    let j := (τ + n - i) % n
    let I := ids n τ
    let q := I.length
    let g := label n τ i
    let ki := I.idxOf i
    let kj := I.idxOf j
    (i == j && isForm q g 1 q 0) ||
    (decide (ki < q) && I.getD ki 0 == i && isForm q g 0 ki 2) ||
    (decide (kj < q) && I.getD kj 0 == j && isForm q g 2 kj (-2)) ||
    (i == 0 && isForm q g 0 q 0) ||
    (j == 0 && isForm q g 2 q 0)

theorem ev_isForm {q : ℕ} {g : Array ℤ} {c0 : ℤ} {k : ℕ} {ck : ℤ} (h : isForm q g c0 k ck = true)
    (y : Fin q → ℝ) : ev g y = c0 + (if hk : k < q then (ck : ℝ) * y ⟨k, hk⟩ else 0) := by
  simp only [isForm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨h0, hk⟩ := h
  unfold ev
  rw [h0]
  congr 1
  rw [Finset.sum_congr rfl (fun k' _ => by rw [hk k' k'.2])]
  split_ifs with hkq
  · rw [Finset.sum_eq_single ⟨k, hkq⟩]
    · simp
    · intro b _ hb
      have : (b:ℕ) ≠ k := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have : (b:ℕ) ≠ k := by omega
    simp [this]

theorem ids_getD_lt (n τ k : ℕ) (hk : k < (ids n τ).length) : (ids n τ).getD k 0 < n := by
  rw [List.getD_eq_getElem _ _ hk]
  have h := List.getElem_mem hk
  unfold ids at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

/-- free coordinates of `π` -/
def yOf (n τ : ℕ) (π : ℕ → ℝ) : Fin (ids n τ).length → ℝ := fun k => π ((ids n τ).getD k 0)

theorem ev_label {n τ : ℕ} {π : ℕ → ℝ} (hπ : SymSub n τ π) (hl : labelOK n τ = true) {i : ℕ} (hi : i < n) :
    ev (label n τ i) (yOf n τ π) = 2 * π i := by
  unfold labelOK at hl
  have h := List.all_eq_true.mp hl i (List.mem_range.mpr hi)
  have hr := hπ.refl i hi
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (((⟨hij, hf⟩ | ⟨⟨hk, hg⟩, hf⟩) | ⟨⟨hk, hg⟩, hf⟩) | ⟨h0, hf⟩) | ⟨h0, hf⟩
  · rw [ev_isForm hf, dite_eq_right (lt_irrefl _)]
    rw [← hij] at hr
    push_cast; linarith
  · rw [ev_isForm hf, dite_eq_left hk]
    simp only [yOf, hg]; push_cast; ring
  · rw [ev_isForm hf, dite_eq_left hk]
    simp only [yOf, hg]; push_cast; linarith
  · rw [ev_isForm hf, dite_eq_right (lt_irrefl _), h0, hπ.zero]; simp
  · rw [ev_isForm hf, dite_eq_right (lt_irrefl _)]
    rw [h0, hπ.zero] at hr
    push_cast; linarith

theorem step_cons (q : ℕ) (s : St) (h : Array ℤ) : (step q s h).cons = s.cons ++ [h] := by
  unfold step; split <;> rfl

theorem foldl_cons (q : ℕ) (l : List (Array ℤ)) (s : St) : (l.foldl (step q) s).cons = s.cons ++ l := by
  induction l generalizing s with
  | nil => simp
  | cons h l ih => simp [List.foldl_cons, ih, step_cons]

theorem vertices_cons (n τ : ℕ) : (vertices n τ).cons = boxCons (ids n τ).length ++ cuts n τ := by
  unfold vertices; rw [foldl_cons]

theorem getD_mapRange (m k : ℕ) (f : ℕ → ℤ) (hk : k < m) :
    ((List.range m).map f).toArray.getD k 0 = f k := by
  simp [Array.getD_eq_getD_getElem?, List.getElem?_map, List.getElem?_range hk]

theorem ev_cutForm (n τ i j : ℕ) (y : Fin (ids n τ).length → ℝ) :
    ev (cutForm n τ i j) y = ev (label n τ i) y + ev (label n τ j) y - ev (label n τ ((i+j) % n)) y := by
  unfold ev cutForm
  simp only []
  rw [getD_mapRange _ _ _ (by omega)]
  rw [Finset.sum_congr rfl (fun k _ => by rw [getD_mapRange _ _ _ (by omega)])]
  push_cast
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem feas_yOf {n τ : ℕ} {π : ℕ → ℝ} (hπ : SymSub n τ π) (hl : labelOK n τ = true) :
    Feas (vertices n τ).cons (yOf n τ π) := by
  intro g hg
  rw [vertices_cons, List.mem_append] at hg
  rcases hg with hg | hg
  · obtain ⟨k, hk, hg⟩ := mem_boxCons.mp hg
    have hk' := ids_getD_lt n τ k hk
    rcases hg with rfl | rfl
    · rw [show k = ((⟨k, hk⟩ : Fin _) : ℕ) from rfl, ev_boxLo]
      exact hπ.nonneg _ hk'
    · rw [show k = ((⟨k, hk⟩ : Fin _) : ℕ) from rfl, ev_boxHi]
      have := hπ.le_one _ hk'
      simp only [yOf]; linarith
  · have hg' := mem_of_mem_sortDedup hg
    unfold cutsRaw at hg'
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hg'
    obtain ⟨i, hi, j, hj, he⟩ := hg'
    split_ifs at he with h1 h2
    cases he
    rw [ev_cutForm, ev_label hπ hl hi, ev_label hπ hl hj, ev_label hπ hl (Nat.mod_lt _ (by omega))]
    have := hπ.sub i hi j hj
    linarith

theorem covers_of_labelOK (n τ : ℕ) (hl : labelOK n τ = true) {π : ℕ → ℝ} (hπ : SymSub n τ π)
    (d : ℕ → ℝ) :
    ∃ p ∈ vtab n τ, ∑ i ∈ range n, d i * ((Chk.rowVal p i : ℚ) : ℝ) ≤ ∑ i ∈ range n, d i * π i := by
  set q := (ids n τ).length
  let α : Fin q → ℝ := fun k => ∑ i ∈ range n, d i * ((label n τ i).getD (k+1) 0 : ℝ) / 2
  let C : ℝ := ∑ i ∈ range n, d i * ((label n τ i).getD 0 0 : ℝ) / 2
  have key : ∀ z : Fin q → ℝ, ∑ i ∈ range n, d i * (ev (label n τ i) z / 2) = C + ∑ k, α k * z k := by
    intro z
    simp only [ev, C, α, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have e : ∀ (A S : ℝ), d i * ((A + S) / 2) = d i * A / 2 + d i * S / 2 := fun A S => by ring
    rw [e, Finset.mul_sum, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  obtain ⟨p, hp, hle⟩ := vertices_min n τ (feas_yOf hπ hl) α
  have hpos := (vertices_inv n τ).pos p hp
  refine ⟨_, List.mem_map_of_mem hp, ?_⟩
  have hL : ∑ i ∈ range n, d i * ((Chk.rowVal ((2 * p.getD 0 0).toNat,
      ((List.range n).map fun i => dot q (label n τ i) p).toArray) i : ℚ) : ℝ) =
      ∑ i ∈ range n, d i * (ev (label n τ i) (pt q p) / 2) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    rw [ev_pt _ _ hpos]
    simp only [Chk.rowVal]
    rw [show (((List.range n).map fun i => dot q (label n τ i) p).toArray).getD i 0 =
        dot q (label n τ i) p from by
      simp [Array.getD_eq_getD_getElem?, List.getElem?_map, List.getElem?_range (Finset.mem_range.mp hi)]]
    have h2 : (((2 * p.getD 0 0).toNat : ℕ) : ℚ) = ((2 * p.getD 0 0 : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [h2]
    push_cast
    field_simp
  have hR : ∑ i ∈ range n, d i * π i = ∑ i ∈ range n, d i * (ev (label n τ i) (yOf n τ π) / 2) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ev_label hπ hl (Finset.mem_range.mp hi)]
    ring
  rw [hL, hR, key, key]
  linarith

/-- every symmetric subadditive `π` is dominated by a row of `tab` for every linear objective -/
def Covers (n τ : ℕ) (tab : List Chk.Row) : Prop :=
  ∀ π : ℕ → ℝ, SymSub n τ π → ∀ d : ℕ → ℝ,
    ∃ p ∈ tab, ∑ i ∈ range n, d i * ((Chk.rowVal p i : ℚ) : ℝ) ≤ ∑ i ∈ range n, d i * π i

theorem covers_vtab (n τ : ℕ) (hl : labelOK n τ = true) : Covers n τ (vtab n τ) :=
  fun _ hπ d => covers_of_labelOK n τ hl hπ d

end Shortcut.W8T.PG.Bridge
