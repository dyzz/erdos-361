module
public import Leanify.ScalarR4.PhysSem

@[expose] public section


/-!
# ScalarR4 · Filled: dense compact sets fill the middle of their sumsets

`anchor_37_84/common/ACTUAL_ENDPOINT_LEMMAS.md` §5 (7).  For a compact `K ⊆ [lo, hi]` with
`lo, hi ∈ K`, span `W = hi - lo`, mass `e > W/2` and missing mass `h = W - e`,
the open interval `(r lo + 2h, r hi - 2h)` lies in the `r`-fold sum `rK` (`r ≥ 2`).
The proof is measure packing in the overlap of `K` and `z - (r-1)K`; the strict density
makes the overlap argument strict, and the closed interval follows by closedness.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped Pointwise

namespace Leanify.ScalarR4

/-- Uniform growth for an abstract compact set with both endpoints. -/
theorem growth_gen {K : Set ℝ} (hK : IsCompact K) {lo hi : ℝ} (hlo : lo ∈ K) (hhi : hi ∈ K)
    (hsub : K ⊆ Icc lo hi) (n : ℕ) :
    (volume K).toReal + n * min (hi - lo) (2 * (volume K).toReal) ≤
      (volume (iterSum (n + 1) K)).toReal := by
  set K' := {x : ℝ | x + lo ∈ K}
  have hKe : K = K' + {lo} := by rw [add_singleton_eq]; ext x; simp [K']
  have hK'c : IsCompact K' := by
    have : K' = (fun x => x - lo) '' K := by
      ext x; constructor
      · intro hx; exact ⟨x + lo, hx, by ring⟩
      · rintro ⟨z, hz, rfl⟩; show z - lo + lo ∈ K; rwa [sub_add_cancel]
    rw [this]; exact hK.image (continuous_id.sub continuous_const)
  have hK'sub : K' ⊆ Icc 0 (hi - lo) := by
    intro x hx; obtain ⟨h1, h2⟩ := hsub hx; exact ⟨by linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ K' := by show 0 + lo ∈ K; rwa [zero_add]
  have hw : hi - lo ∈ K' := by show hi - lo + lo ∈ K; rwa [sub_add_cancel]
  have hv : volume K' = volume K := by
    show volume {x : ℝ | x + lo ∈ K} = volume K
    have : {x : ℝ | x + lo ∈ K} = (fun x => x + lo) ⁻¹' K := rfl
    rw [this, measure_preimage_add_right]
  have hg := growth_iter K' hK'c hK'sub h0 hw n
  rw [hv] at hg
  have hsum : iterSum (n + 1) K = ((n + 1) • K') + {(n + 1 : ℕ) • lo} := by
    rw [iterSum_eq_nsmul, hKe, nsmul_add, nsmul_singleton]
  have hvol : volume (iterSum (n + 1) K) = volume ((n + 1) • K') := by
    rw [hsum, add_singleton_eq, vol_preimage_sub_const]
  rw [hvol]; exact hg

theorem iterSum_sub_Icc {K : Set ℝ} {lo hi : ℝ} (hsub : K ⊆ Icc lo hi) (n : ℕ) :
    iterSum (n + 1) K ⊆ Icc ((n + 1) * lo) ((n + 1) * hi) := by
  have := iterSum_subset (X := univ) (fun _ _ _ _ => trivial) (K := K) (lo := lo) (hi := hi)
    (fun x hx => ⟨trivial, hsub hx⟩) n
  intro x hx; have h := this hx; push_cast at h; exact h.2

/-- Measure of a set inside a window `[u, v]` restricted to a subwindow `[p, q]`. -/
theorem vol_inter_window {S : Set ℝ} (hS : MeasurableSet S) {u v p q : ℝ} (hSu : S ⊆ Icc u v)
    (hup : u ≤ p) (hpq : p ≤ q) (hqv : q ≤ v) :
    (volume S).toReal - ((v - u) - (q - p)) ≤ (volume (S ∩ Icc p q)).toReal := by
  have hcov : S ⊆ (S ∩ Icc p q) ∪ (Ico u p ∪ Ioc q v) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hSu hx
    by_cases hp : x < p
    · exact Or.inr (Or.inl ⟨h1, hp⟩)
    by_cases hq : q < x
    · exact Or.inr (Or.inr ⟨hq, h2⟩)
    exact Or.inl ⟨hx, le_of_not_gt hp, le_of_not_gt hq⟩
  have hm := (measure_mono (μ := volume) hcov).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
  rw [Real.volume_Ico, Real.volume_Ioc] at hm
  have hfin : volume (S ∩ Icc p q) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  have := ENNReal.toReal_mono (by finiteness) hm
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
    (by finiteness), ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at this
  linarith

/-- **Filled interior.** -/
theorem filled_open {K : Set ℝ} (hK : IsCompact K) {lo hi : ℝ} (hlo : lo ∈ K) (hhi : hi ∈ K)
    (hsub : K ⊆ Icc lo hi) (hden : hi - lo < 2 * (volume K).toReal) (n : ℕ) {z : ℝ}
    (h1 : (n + 2) * lo + 2 * ((hi - lo) - (volume K).toReal) < z)
    (h2 : z < (n + 2) * hi - 2 * ((hi - lo) - (volume K).toReal)) :
    z ∈ iterSum (n + 2) K := by
  set e := (volume K).toReal
  set W := hi - lo
  set h := W - e
  set C := iterSum (n + 1) K
  have hCc : IsCompact C := iterSum_compact hK _
  have hCi : C ⊆ Icc ((n + 1) * lo) ((n + 1) * hi) := iterSum_sub_Icc hsub n
  have hgC := growth_gen hK hlo hhi hsub n
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have hW0 : 0 ≤ W := by have := hsub hlo; simp only [W]; linarith [this.2]
  have hmin : min W (2 * e) = W := min_eq_left (by linarith)
  have heW : e ≤ W := by
    have := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (μ := volume) hsub)
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at this; exact this
  rw [hmin] at hgC
  set S := {x : ℝ | z - x ∈ C}
  have hSm : MeasurableSet S :=
    hCc.isClosed.measurableSet.preimage (measurable_const.sub measurable_id)
  have hSv : volume S = volume C := vol_reflect_gen _ _
  have hSi : S ⊆ Icc (z - (n + 1) * hi) (z - (n + 1) * lo) := by
    intro x hx; obtain ⟨b1, b2⟩ := hCi hx; exact ⟨by linarith, by linarith⟩
  set p := max lo (z - (n + 1) * hi)
  set q := min hi (z - (n + 1) * lo)
  have hp1 : lo ≤ p := le_max_left _ _
  have hp2 : z - (n + 1) * hi ≤ p := le_max_right _ _
  have hq1 : q ≤ hi := min_le_left _ _
  have hq2 : q ≤ z - (n + 1) * lo := min_le_right _ _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlen : 2 * h < q - p := by
    have := hsub hlo
    rcases le_total lo (z - (n + 1) * hi) with a1 | a1 <;>
    rcases le_total hi (z - (n + 1) * lo) with a2 | a2 <;>
    simp only [p, q, max_eq_left, max_eq_right, min_eq_left, min_eq_right, a1, a2] <;>
    push_cast at h1 h2 <;> nlinarith
  have hK1 := vol_inter_window hK.isClosed.measurableSet hsub hp1 (by linarith) hq1
  have hS1 := vol_inter_window hSm hSi hp2 (by linarith) hq2
  rw [hSv] at hS1
  have hKfin : volume (K ∩ Icc p q) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  have hSfin : volume (S ∩ Icc p q) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  by_contra hz
  have hdisj : Disjoint (K ∩ Icc p q) (S ∩ Icc p q) := by
    rw [Set.disjoint_left]
    rintro x ⟨hxK, -⟩ ⟨hxS, -⟩
    apply hz
    have : z = (z - x) + x := by ring
    show z ∈ iterSum (n + 1) K + K
    rw [this]; exact Set.add_mem_add hxS hxK
  have hU := measure_union (μ := volume) hdisj (hSm.inter measurableSet_Icc)
  have hUle : volume ((K ∩ Icc p q) ∪ (S ∩ Icc p q)) ≤ volume (Icc p q) :=
    measure_mono (union_subset inter_subset_right inter_subset_right)
  rw [hU, Real.volume_Icc] at hUle
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUle
  rw [ENNReal.toReal_add hKfin hSfin, ENNReal.toReal_ofReal (by linarith)] at this
  have hWdef : W = hi - lo := rfl
  push_cast at hgC hK1 hS1
  nlinarith

/-- **Filled closed interval** inside any closed set containing `rK`. -/
theorem filled_closed {K X : Set ℝ} (hK : IsCompact K) {lo hi : ℝ} (hlo : lo ∈ K) (hhi : hi ∈ K)
    (hsub : K ⊆ Icc lo hi) (hden : hi - lo < 2 * (volume K).toReal) (n : ℕ) (hX : IsClosed X)
    (hKX : iterSum (n + 2) K ⊆ X)
    (hne : (n + 2) * lo + 2 * ((hi - lo) - (volume K).toReal) <
      (n + 2) * hi - 2 * ((hi - lo) - (volume K).toReal)) :
    Icc ((n + 2) * lo + 2 * ((hi - lo) - (volume K).toReal))
      ((n + 2) * hi - 2 * ((hi - lo) - (volume K).toReal)) ⊆ X := by
  rw [← closure_Ioo hne.ne]
  refine closure_minimal (fun z hz => hKX (filled_open hK hlo hhi hsub hden n hz.1 hz.2)) hX

section
variable {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a)
include W

theorem WCtx.Ksrc {y : ℝ} (hy : y ∈ M) (hay : a ≤ y) :
    IsCompact (M ∩ Icc a y) ∧ a ∈ M ∩ Icc a y ∧ y ∈ M ∩ Icc a y ∧ M ∩ Icc a y ⊆ Icc a y ∧
      (volume (M ∩ Icc a y)).toReal = ivm M a y :=
  ⟨isCompact_Icc.inter_left W.C.closed, ⟨W.amem, le_rfl, hay⟩, ⟨hy, hay, le_rfl⟩,
    inter_subset_right, rfl⟩

theorem WCtx.iter_M {K : Set ℝ} (hK : K ⊆ M) : ∀ n, iterSum (n + 1) K ⊆ M
  | 0 => by intro x hx; obtain ⟨z, hz, k, hk, rfl⟩ := hx; rw [hz]; simpa using hK hk
  | n + 1 => by
    intro x hx; obtain ⟨u, hu, k, hk, rfl⟩ := hx
    exact W.C.add _ (WCtx.iter_M hK n hu) _ (hK hk)

/-- Dense sources fill `[(r-1)a + y, a + (r-1)y]` (13). -/
theorem WCtx.dense_box {y : ℝ} (hy : y ∈ M) (hay : a ≤ y) (hde : y - a < 2 * ivm M a y)
    (n : ℕ) : Icc ((n + 1) * a + y) (a + (n + 1) * y) ⊆ M := by
  obtain ⟨hKc, hlo, hhi, hsub, hv⟩ := W.Ksrc hy hay
  have hKM : iterSum (n + 2) (M ∩ Icc a y) ⊆ M := W.iter_M inter_subset_left (n + 1)
  have heW : ivm M a y ≤ y - a := ivm_le_len M hay
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcl := filled_closed hKc hlo hhi hsub (by rw [hv]; exact hde) n W.C.closed hKM
    (by rw [hv]; push_cast; nlinarith)
  rw [hv] at hcl
  intro x hx
  apply hcl
  obtain ⟨h1, h2⟩ := hx
  constructor <;> push_cast at h1 h2 ⊢ <;> nlinarith

/-- Dense sources and the exact conductor (10). -/
theorem WCtx.dense_cond {y : ℝ} (hy : y ∈ M) (hay : a ≤ y) (hde : y - a < 2 * ivm M a y)
    (n : ℕ) : ivm M a y ≤ max ((a - ((n + 2 : ℝ) - 4) * (y - a)) / 4)
      (((n + 2 : ℝ) * a + 2 * (y - a) + τ - 1) / 2) := by
  obtain ⟨hKc, hlo, hhi, hsub, hv⟩ := W.Ksrc hy hay
  set e := ivm M a y
  set w := y - a
  set h := w - e
  have heW : e ≤ w := ivm_le_len M hay
  have ha := W.apos
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases lt_or_ge ((n + 2 : ℝ) * w) (a + 4 * h) with hf | hs
  · exact le_max_of_le_left (by linarith)
  apply le_max_of_le_right
  -- every `k ≥ n + 2` gives a filled interval, and they chain into a ray
  have hfill : ∀ k : ℕ, Icc ((k + 2) * a + 2 * h) ((k + 2) * y - 2 * h) ⊆ M := by
    intro k
    have hKM : iterSum (k + 2) (M ∩ Icc a y) ⊆ M := W.iter_M inter_subset_left (k + 1)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have := filled_closed hKc hlo hhi hsub (by rw [hv]; exact hde) k W.C.closed hKM
      (by rw [hv]; nlinarith)
    rw [hv] at this; exact this
  have hray : ∀ x, (n + 2 : ℝ) * a + 2 * h ≤ x → x ∈ M := by
    intro x hx
    set k := ⌊(x - 2 * h) / a⌋₊ with hk
    have hk1 : (k : ℝ) ≤ (x - 2 * h) / a := Nat.floor_le (div_nonneg (by nlinarith) ha.le)
    have hk2 : (x - 2 * h) / a < k + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ ha] at hk1
    rw [div_lt_iff₀ ha] at hk2
    have hkn : (n + 2 : ℝ) ≤ k := by
      have : (n + 2 : ℝ) ≤ (x - 2 * h) / a := by rw [le_div_iff₀ ha]; linarith
      have h' : n + 2 ≤ k := by
        rw [hk]; exact Nat.le_floor (by push_cast; exact this)
      exact_mod_cast h'
    obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k = k' + 2 := ⟨k - 2, by
      have : n + 2 ≤ k := by exact_mod_cast hkn
      omega⟩
    have hk'c : (k : ℝ) = k' + 2 := by rw [hk']; push_cast; ring
    apply hfill k'
    rw [← hk'c]
    constructor
    · linarith
    · have : (n + 2 : ℝ) * w ≤ k * w := mul_le_mul_of_nonneg_right hkn (by linarith)
      have e1 : (k : ℝ) * y = k * a + k * w := by simp only [w]; ring
      nlinarith
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu1, hu2, hu3⟩ := W.C.exact ((n + 2 : ℝ) * a + 2 * h) (by linarith)
  exact hu3 (hray u hu1)

/-- A source of density above one third excludes a birth interval (18). -/
theorem WCtx.third_birth {y : ℝ} (hy : y ∈ M) (hay : a ≤ y) (h3 : y - a < 3 * ivm M a y) :
    2 * a + τ + 4 * y ≤ 1 ∨ 1 ≤ 4 * a + τ + 2 * y := by
  obtain ⟨hKc, hlo, hhi, hsub, hv⟩ := W.Ksrc hy hay
  set A := M ∩ Icc a y
  set e := ivm M a y
  set w := y - a
  have he0 : 0 ≤ e := ivm_nonneg _ _ _
  have hw0 : 0 ≤ w := by simp only [w]; linarith
  have he : 0 < e := by linarith
  set K2 := iterSum 2 A
  have hK2c : IsCompact K2 := iterSum_compact hKc 2
  have h2lo : 2 * a ∈ K2 := ⟨a, ⟨0, rfl, a, hlo, by simp⟩, a, hlo, by ring⟩
  have h2hi : 2 * y ∈ K2 := ⟨y, ⟨0, rfl, y, hhi, by simp⟩, y, hhi, by ring⟩
  have h2sub : K2 ⊆ Icc (2 * a) (2 * y) := by
    have := iterSum_sub_Icc hsub 1
    intro x hx; have := this hx; push_cast at this; constructor <;> linarith [this.1, this.2]
  have hg := growth_gen hKc hlo hhi hsub 1
  rw [hv] at hg
  set e2 := (volume K2).toReal
  have hg' : e + min w (2 * e) ≤ e2 := by simpa using hg
  have hden2 : 2 * y - 2 * a < 2 * e2 := by
    rcases le_total w (2 * e) with q | q
    · rw [min_eq_left q] at hg'; simp only [w] at hg'; linarith
    · rw [min_eq_right q] at hg'; simp only [w] at h3 hg'; linarith
  have hK2M : iterSum 3 K2 ⊆ M := by
    have hK2sub : K2 ⊆ M := W.iter_M inter_subset_left 1
    exact W.iter_M hK2sub 2
  have he2W : e2 ≤ 2 * y - 2 * a := by
    have := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (μ := volume) h2sub)
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at this; exact this
  have hcl := filled_closed hK2c h2lo h2hi h2sub hden2 1 W.C.closed hK2M (by push_cast; nlinarith)
  have hbox : Icc (4 * a + 2 * y) (2 * a + 4 * y) ⊆ M := by
    intro x hx; apply hcl; obtain ⟨b1, b2⟩ := hx
    constructor <;> push_cast <;> nlinarith
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  have hpos := W.C.pos (1 - (4 * a + 2 * y)) (by linarith)
  apply (ne_of_gt hpos)
  apply measure_mono_null _ measure_empty
  rintro x ⟨hxJ, hx1, hx2⟩
  exact hxJ.2 (hbox ⟨by linarith, by linarith⟩)

end

end Leanify.ScalarR4
