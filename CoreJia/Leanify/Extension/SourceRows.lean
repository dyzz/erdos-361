module
public import Leanify.Extension.Rows
public import CoreJiaR7DenseRows

@[expose] public section


/-!
# The rows of `ExtRows` for actual counted layers, on the whole window `[1/3, 1/2]`

Two new source rows, both relative to `B5Cap H` only (never B5 on `G`):

* `half_gen` — HALF on the whole window: the moving source of `CoreJiaR7Counted.half_row`
  (same construction), with the moved B5 envelope maximised over `τ ∈ (1-d, 1]` instead of
  only on `W*`: `L_s ≤ H(d) = max(d/3, 11d/10 - 3/10, 3d/4 - 3/20)`.
* `cut_weak` — CUT without the `V_r` term and without the guard `2r > R`:
  `k L_s ≤ (k+1) d - 1` for `k = 3,4,5`, from `CoreJiaR7Counted.cut_source_bound` (which has
  no window restriction) and `limit_le`.

`extRows_actual` then collects every field of `ExtRows` (BM, safeBM, PAIR, WORD2, WORDk,
`V_m = 0`, HALF, CUT, …) for a relative source in the dense regime `L_0 > T ≥ d/2`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open Erdos361.W0Contract

namespace Leanify.Extension
open CoreJiaR7Counted

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {M : G → Set ℝ} {η : G} {d : ℝ}

/-- `H(d) = max(d/3, 11d/10 - 3/10, 3d/4 - 3/20)`. -/
def Hgen (d : ℝ) : ℝ := max (d / 3) (max (11 * d / 10 - 3 / 10) (3 * d / 4 - 3 / 20))

/-- **HALF on `[1/3, 1/2]`** (relative to `B5Cap H`): `r + 2s ≥ p-1`, `V_r > 0` ⟹
`L_s ≤ H(d)`. -/
theorem half_gen (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (B5c : B5Cap H)
    (hd3 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) {r s : ℕ} (hV : 0 < V π M η d r)
    (htop : Nat.card π.ker - 1 ≤ r + 2 * s) : L π M d s ≤ Hgen d := by
  have hd0 : 0 ≤ d := by linarith
  obtain ⟨h0, t, ht, ht0, htd, htV⟩ := near_bottom hV hd0 (half_pos hV)
  have htlt : t < d := by
    have : t ≤ d - V π M η d r + V π M η d r / 2 := htV
    linarith
  set τ := 1 - t with hτdef
  have hτ : 0 < τ := by linarith
  set c := Nat.card π.ker - 1 - r
  have hN : Moving (halfSource π M s c d) τ (π η - h0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h x hx
      rcases hx with (hx0 | hxS) | hxC
      · exact le_of_eq (mem_zeroPiece.mp hx0).2.symm
      · exact hxS.2.1
      · exact layer_nonneg π hM.nonneg hxC
    · intro h
      exact ((zeroPiece_closed h).union ((layer_closed π hM.closed s h).inter isClosed_Icc)).union
        (layer_closed π hM.closed c h)
    · exact Or.inl (Or.inl (mem_zeroPiece.mpr ⟨rfl, rfl⟩))
    · intro g g' x y hx hy
      rcases hx with (hx0 | hxS) | hxC
      · obtain ⟨rfl, rfl⟩ := mem_zeroPiece.mp hx0
        simpa using hy
      rcases hy with (hy0 | hyS) | hyC
      · obtain ⟨rfl, rfl⟩ := mem_zeroPiece.mp hy0
        rw [add_zero, add_zero]
        exact Or.inl (Or.inr hxS)
      · exact Or.inr (layer_anti π M (by omega) _ (layer_add π hp hM.additive hxS.1 hyS.1))
      · exact Or.inr (layer_anti π M (by omega) _ (layer_add π hp hM.additive hxS.1 hyC))
      rcases hy with (hy0 | hyS) | hyC
      · obtain ⟨rfl, rfl⟩ := mem_zeroPiece.mp hy0
        rw [add_zero, add_zero]
        exact Or.inr hxC
      · exact Or.inr (layer_anti π M (by omega) _ (layer_add π hp hM.additive hxC hyS.1))
      · exact Or.inr (layer_anti π M (by omega) _ (layer_add π hp hM.additive hxC hyC))
    · rintro ((hx0 | hxS) | hxC)
      · have := (mem_zeroPiece.mp hx0).2
        linarith
      · linarith [hxS.2.2]
      · exact inclusion π M η ht hxC
  have hLs : L π M d s ≤ prefixMass (halfSource π M s c d) d := by
    unfold L
    rw [← prefixMass_inter_Icc]
    exact prefixMass_mono_set (fun h x hx => Or.inl (Or.inr hx)) d
  have hA : d / 3 ≤ Hgen d := le_max_left _ _
  have hB : 11 * d / 10 - 3 / 10 ≤ Hgen d := (le_max_left _ _).trans (le_max_right _ _)
  have hC : 3 * d / 4 - 3 / 20 ≤ Hgen d := (le_max_right _ _).trans (le_max_right _ _)
  rcases le_total d (τ / 2) with hcase | hcase
  · have hb := hN.bound_low B5c hτ (by linarith) hcase
    exact hLs.trans (hb.trans (max_le (by linarith) (max_le (by linarith) (by linarith))))
  · have hb := hN.bound_high B5c hτ hcase (by linarith)
    have hmax : max ((τ - d) / 5) (max ((2 * (τ - d) - τ / 4) / 5) ((τ - d) - τ / 3)) ≤
        Hgen d - d + τ / 2 :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith

/-- `H(d) ≤ (5d-1)/6` on `[1/3, 1/2]` (the chord of the convex `H`). -/
theorem Hgen_le_chord (hd3 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) : Hgen d ≤ (5 * d - 1) / 6 :=
  max_le (by linarith) (max_le (by linarith) (by linarith))

/-- `H(d) = 11d/10 - 3/10` on `[3/7, 1/2]`. -/
theorem Hgen_le_upper (hd : 3 / 7 ≤ d) : Hgen d ≤ 11 * d / 10 - 3 / 10 :=
  max_le (by linarith) (max_le le_rfl (by linarith))

/-- **Weak CUT on `[1/3, 1/2]`** (relative to `B5Cap H`): `r + k s ≥ p-1`, `V_r > 0`,
`k ∈ {3,4,5}` ⟹ `k L_s ≤ (k+1) d - 1`. -/
theorem cut_weak (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (B5c : B5Cap H)
    (hd3 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) {r k s : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5)
    (htop : Nat.card π.ker - 1 ≤ r + k * s) (hV : 0 < V π M η d r) :
    (k : ℝ) * L π M d s ≤ ((k : ℝ) + 1) * d - 1 := by
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  obtain ⟨h0, t, ht, ht0, htd⟩ := exists_point_of_pos hV
  set τ := 1 - t with hτdef
  set κ : ℝ := (k : ℝ) - 1 with hκdef
  have hκ : 0 < κ := by linarith
  have hτ : 0 < τ := by linarith
  set c := min d (τ / κ)
  have hc0 : 0 < c := lt_min (by linarith) (by positivity)
  have hall : ∀ u, 0 < u → u < c → (k : ℝ) * L π M d s ≤ k * d - κ * u := by
    intro u hu0 huc
    have hud : u ≤ d := (huc.trans_le (min_le_left _ _)).le
    have hku : κ * u < τ := by
      have := huc.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ hκ] at this
      linarith
    exact cut_source_bound hM hp B5c hk3 hk5 htop ht hu0 hud hku
  have hlim := limit_le hκ hc0 hall
  rcases min_cases d (τ / κ) with ⟨hcd, _⟩ | ⟨hcd, _⟩
  · have : c = d := hcd
    rw [this] at hlim
    nlinarith
  · have : c = τ / κ := hcd
    rw [this] at hlim
    have e : κ * (τ / κ) = τ := by field_simp
    rw [e] at hlim
    linarith

/-- Every field of `ExtRows` for the actual counted layers of a dense relative source. -/
theorem extRows_actual (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime)
    (B5c : B5Cap H) {lo hi T Hh : ℝ} (hlo : 1 / 3 ≤ lo) (hhi : hi ≤ 1 / 2)
    (hw1 : lo ≤ d) (hw2 : d ≤ hi) (hT : d / 2 ≤ T) (hdense : T < L π M d 0)
    (hHh : Hgen d ≤ Hh) {I R : ℕ} (hI : I ≤ Nat.card π.ker - 1)
    (L_zero : ∀ i, I < i → L π M d i = 0) (V_zero : ∀ r, R < r → V π M η d r = 0)
    (hLI : 0 < L π M d I) (hVR : 0 < V π M η d R) :
    ExtRows (Nat.card π.ker) lo hi T Hh d (L π M d) (V π M η d) I R := by
  have hd3 : 1 / 3 ≤ d := by linarith
  have hd2 : d ≤ 1 / 2 := by linarith
  have hd0 : 0 < d := by linarith
  have hdense' : d / 2 < L π M d 0 := lt_of_le_of_lt hT hdense
  have hLpos : ∀ i, i ≤ I → 0 < L π M d i := fun i hi => lt_of_lt_of_le hLI (L_anti hi)
  have hVpos : ∀ r, r ≤ R → 0 < V π M η d r := fun r hr => lt_of_lt_of_le hVR (V_anti hr)
  have hRm : R < Nat.card π.ker - 1 := by
    by_contra hn
    have h1 := V_anti (π := π) (M := M) (η := η) (d := d) (show Nat.card π.ker - 1 ≤ R by omega)
    have h2 := V_top_zero (η := η) hM hp hd0 hd2 hdense'
    linarith
  have hRI : R ≤ I := by
    by_contra hn
    push Not at hn
    have h1 := L_zero R hn
    have h2 := contain (π := π) (M := M) (η := η) (d := d) R
    linarith
  exact
    { w1 := hw1
      w2 := hw2
      hI := hI
      hRm := hRm
      hRI := hRI
      L_nonneg := L_nonneg
      V_nonneg := V_nonneg
      L_zero := L_zero
      V_zero := V_zero
      Lmon := Lmon
      Vmon := Vmon
      contain := contain
      dense := hdense.le
      boxL := boxL hd0.le
      boxV := boxV hd0.le
      bm := fun i j => bm hM hp hd0.le i j
      safeBM := fun r s => safeBM hM hp hd0.le r s
      pair := fun r s hr hs htop =>
        pair_row hM hp hd0 hd2 hdense' (hVpos r hr) (hLpos s hs) htop
      word2 := by
        intro r i j hr hi hj' htop
        have hw := word_row hM hp hd0 hdense' (hVpos r hr) [i, j]
          (by
            intro x hx
            simp at hx
            rcases hx with rfl | rfl
            · exact hLpos _ hi
            · exact hLpos _ hj')
          (by simp only [List.sum_cons, List.sum_nil]; omega)
        have e1 : ([i, j].map (L π M d)).sum = L π M d i + L π M d j := by simp
        have e2 : ((([i, j].length + 1 : ℕ)) : ℝ) = 3 := by norm_num
        rw [e1, e2, max_eq_right (by linarith)] at hw
        linarith
      wordk := by
        intro r k s hr hs hk3 hk7 htop
        have hw := word_row hM hp hd0 hdense' (hVpos r hr) (List.replicate k s)
          (by intro x hx; rw [List.eq_of_mem_replicate hx]; exact hLpos s hs)
          (by rw [List.sum_replicate, smul_eq_mul]; exact htop)
        have e1 : ((List.replicate k s).map (L π M d)).sum = (k : ℝ) * L π M d s := by
          rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
        have e2 : (((List.replicate k s).length + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
          rw [List.length_replicate]; push_cast; ring
        have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
        have hpos : 0 ≤ ((k : ℝ) + 1) * d - 1 := by nlinarith
        rw [e1, e2, max_eq_right hpos] at hw
        linarith
      half := fun r s hr htop => (half_gen hM hp B5c hd3 hd2 (hVpos r hr) htop).trans hHh
      cut := fun r k s hr hk3 hk5 htop => cut_weak hM hp B5c hd3 hd2 hk3 hk5 htop (hVpos r hr) }

end Leanify.Extension
