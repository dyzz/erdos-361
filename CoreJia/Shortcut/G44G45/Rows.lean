module
public import Leanify.Extension.SourceRows
public import Leanify.UpperStab.SourceRows
public import Leanify.UpperStab.Systems
public import Leanify.Lift7.Rows

@[expose] public section


/-!
# G44G45 shortcut: the dense and sparse row systems for actual sources

Verbatim copies (renamed into `Shortcut.G44G45`) of
* `Leanify.UpperStab.Hgen_le_Hfun`, `Leanify.UpperStab.sys_dense` (from `Leanify/UpperStab/Dense.lean`,
  which imports the removal module `Leanify.Lift7.Lift`), and
* `Leanify.UpperStab.word_cond`, `Leanify.UpperStab.sys_sparse` (from the merged removal module
  `Leanify/UpperStab/P11_Mg0.lean`, section `Leanify.UpperStab.Sparse`).
Only the imports changed; every row comes from the non-certificate source modules.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open Erdos361.W0Contract

namespace Shortcut.G44G45
open CoreJiaR7Counted Leanify.UpperStab

theorem Hgen_le_Hfun (d : ℝ) : Leanify.Extension.Hgen d ≤ Hfun d := by
  unfold Leanify.Extension.Hgen Hfun
  refine max_le (le_max_left _ _) (max_le ?_ ?_)
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {M : G → Set ℝ} {η : G} {d : ℝ}

/-- The actual counted layers of a dense relative source satisfy the dense row system. -/
theorem sys_dense (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (B5c : B5Cap H)
    (hd3 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) (hdense : d / 2 < L π M d 0) {I R : ℕ}
    (hI : I ≤ Nat.card π.ker - 1)
    (L_zero : ∀ i, I < i → L π M d i = 0) (V_zero : ∀ r, R < r → V π M η d r = 0)
    (hLI : 0 < L π M d I) (hVR : 0 < V π M η d R) :
    Sys denseMode (Nat.card π.ker - 1) d (L π M d) (V π M η d) I R ∧
      R < Nat.card π.ker - 1 ∧ R ≤ I := by
  have hd0 : 0 < d := by linarith
  have rows := Leanify.Extension.extRows_actual (η := η) hM hp B5c (lo := 1 / 3) (hi := 1 / 2)
    le_rfl le_rfl hd3 hd2 (le_refl (d / 2)) hdense (le_refl _) hI L_zero V_zero hLI hVR
  have hVpos : ∀ r, r ≤ R → 0 < V π M η d r := fun r hr => lt_of_lt_of_le hVR (V_anti hr)
  refine ⟨?_, rows.hRm, rows.hRI⟩
  exact
    { L_nonneg := rows.L_nonneg
      V_nonneg := rows.V_nonneg
      L_zero := L_zero
      V_zero := V_zero
      Lmon := rows.Lmon
      Vmon := rows.Vmon
      contain := rows.contain
      boxL := rows.boxL
      mode := by
        have := rows.dense
        simp only [denseMode]
        norm_num
        linarith
      bm := rows.bm
      safeBM := rows.safeBM
      pair := by
        intro r s hr hs htop
        have := rows.pair r s hr hs htop
        simp only [denseMode]
        norm_num
        linarith
      word2 := by
        intro r i j hr hi hj htop
        have := rows.word2 r i j hr hi hj htop
        simp only [denseMode]
        norm_num
        linarith
      wordk := by
        intro r k s hr hs hk3 hk7 htop
        have := rows.wordk r k s hr hs hk3 hk7 htop
        simp only [denseMode]
        norm_num
        linarith
      half := fun r s hr htop => (rows.half r s hr htop).trans (Hgen_le_Hfun d)
      cutw := fun r k s hr hk3 hk5 htop => rows.cut r k s hr hk3 hk5 htop
      cuts := fun r k s hr h2r hk3 hk5 htop hg =>
        cut_strong hM hp B5c hd0 hd2 V_zero rows.hRm hr h2r hk3 hk5 hg htop (hVpos r hr) }

/-- **WORD with an arbitrary conductor** `[T, ∞) × H ⊆ C_0`, `T ≥ d`:
`b + V_r + Σ L_i ≤ T + max 0 ((n+1)d - 1)`. -/
theorem word_cond (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (hd0 : 0 < d)
    {T : ℝ} (hTd : d ≤ T) (hcond : ∀ h, Ici T ⊆ layer π M 0 h)
    {r : ℕ} (hV : 0 < V π M η d r) (w : List ℕ)
    (hw : ∀ i ∈ w, 0 < L π M d i) (htop : Nat.card π.ker - 1 ≤ r + w.sum) :
    L π M d 0 + (V π M η d r + (w.map (L π M d)).sum) ≤
      T + max 0 (((w.length + 1 : ℕ) : ℝ) * d - 1) := by
  obtain ⟨hg, _⟩ := word_growth hM hp hd0.le r hV w hw
  rw [min_eq_right htop] at hg
  have hb := top_word_bound (d := T) (η := η) hM (T := T)
    (U := ((w.length + 1 : ℕ) : ℝ) * d) le_rfl (by linarith) hcond
    (W := fun h => layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1) h ∩
      Icc 0 (((w.length + 1 : ℕ) : ℝ) * d))
    (fun h => (layer_measurable π (safe_measurable hM) _ h).inter measurableSet_Icc)
    (fun _ => inter_subset_left) (fun _ => inter_subset_right)
  have e : CoreJia.RealFiniteGrowth.mass (fun h => layer π (CoreJiaR7.safe M η)
      (Nat.card π.ker - 1) h ∩ Icc 0 (((w.length + 1 : ℕ) : ℝ) * d)) =
      prefixMass (layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1))
        (((w.length + 1 : ℕ) : ℝ) * d) := rfl
  rw [e] at hb
  have hmono : L π M d 0 ≤ L π M T 0 := Erdos361.W0Foundations.prefixMass_mono _ hTd
  linarith

/-- The actual counted layers of a sparse relative source in the residue satisfy the sparse
row system. -/
theorem sys_sparse (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (B5c : B5Cap H)
    (hH6 : Nat.Coprime (Fintype.card H) 6)
    (hd3 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) (hsp : L π M d 0 ≤ d / 2)
    (hb5 : 2 * d / 5 < L π M d 0) (hb6 : 1 / 6 < L π M d 0)
    (hTd1 : 11 * d - 10 * L π M d 0 < 3) {I R : ℕ}
    (L_zero : ∀ i, I < i → L π M d i = 0) (V_zero : ∀ r, R < r → V π M η d r = 0)
    (hLI : 0 < L π M d I) (hVR : 0 < V π M η d R) :
    Sys sparseMode (Nat.card π.ker - 1) d (L π M d) (V π M η d) I R ∧
      R < Nat.card π.ker - 1 ∧ R ≤ I := by
  have hd0 : 0 < d := by linarith
  have hcond := Leanify.Lift7.sparse_conductor_full hM hp B5c hsp hb5
  have hLpos : ∀ i, i ≤ I → 0 < L π M d i := fun i hi => lt_of_lt_of_le hLI (L_anti hi)
  have hVpos : ∀ r, r ≤ R → 0 < V π M η d r := fun r hr => lt_of_lt_of_le hVR (V_anti hr)
  have hVtop := V_top_zero_of_cond (η := η) (d := d) hcond (by linarith)
  have hRm : R < Nat.card π.ker - 1 := by
    by_contra hn
    have := V_anti (π := π) (M := M) (η := η) (d := d) (show Nat.card π.ker - 1 ≤ R by omega)
    linarith
  have hRI : R ≤ I := by
    by_contra hn
    have h1 := L_zero R (not_le.mp hn)
    have h2 := contain (π := π) (M := M) (η := η) (d := d) R
    linarith
  have hTd : d ≤ (8 * d - 10 * L π M d 0) / 3 := by linarith
  refine ⟨?_, hRm, hRI⟩
  exact
    { L_nonneg := L_nonneg
      V_nonneg := V_nonneg
      L_zero := L_zero
      V_zero := V_zero
      Lmon := Lmon
      Vmon := Vmon
      contain := contain
      boxL := boxL hd0.le
      mode := by
        simp only [sparseMode]
        norm_num
        linarith
      bm := fun i j => bm hM hp hd0.le i j
      safeBM := fun r s => safeBM hM hp hd0.le r s
      pair := by
        intro r s hr hs htop
        have := Leanify.Lift7.global_pair_full hM hp hH6 hsp hb5 hb6 hTd1 hcond
          (hVpos r hr) (hLpos s hs) htop
        simp only [sparseMode]
        norm_num
        linarith
      word2 := by
        intro r i j hr hi hj' htop
        have hw := word_cond hM hp hd0 hTd hcond (hVpos r hr) [i, j]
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
        simp only [sparseMode]
        norm_num
        linarith
      wordk := by
        intro r k s hr hs hk3 hk7 htop
        have hw := word_cond hM hp hd0 hTd hcond (hVpos r hr) (List.replicate k s)
          (by intro x hx; rw [List.eq_of_mem_replicate hx]; exact hLpos s hs)
          (by rw [List.sum_replicate, smul_eq_mul]; exact htop)
        have e1 : ((List.replicate k s).map (L π M d)).sum = (k : ℝ) * L π M d s := by
          rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
        have e2 : (((List.replicate k s).length + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
          rw [List.length_replicate]; push_cast; ring
        have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
        have hpos : 0 ≤ ((k : ℝ) + 1) * d - 1 := by nlinarith
        rw [e1, e2, max_eq_right hpos] at hw
        simp only [sparseMode]
        norm_num
        linarith
      half := fun r s hr htop =>
        (Leanify.Extension.half_gen hM hp B5c hd3 hd2 (hVpos r hr) htop).trans (Hgen_le_Hfun d)
      cutw := fun r k s hr hk3 hk5 htop =>
        Leanify.Extension.cut_weak hM hp B5c hd3 hd2 hk3 hk5 htop (hVpos r hr)
      cuts := fun r k s hr h2r hk3 hk5 htop hg =>
        cut_strong hM hp B5c hd0 hd2 V_zero hRm hr h2r hk3 hk5 hg htop (hVpos r hr) }

end Shortcut.G44G45
