module
public import Leanify.ScalarR4.WordSound
public import Leanify.ScalarR4.LargeMin

@[expose] public section


/-!
# ScalarR4 · PhysSem: interval facts behind the physical-ledger rows

All statements are about a canonical source with least generator `a` (`WCtx M τ a`) and the
interval masses `|X ∩ [u,v]|`, `X ∈ {M, J}`:
conductor and safe tails, birth, translations, reflections about `1` and `c = 1 - τ`, letter
symmetry, dilations, anchored sums, outer reflections, and the dense endpoint growth
`|rA| ≥ F(y) + (r-1)(y-a)` (from (G)).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped Pointwise

namespace Leanify.ScalarR4
open Erdos361.W0Contract

/-- `X_false = M`, `X_true = J`. -/
def Xk (M : Set ℝ) (kind : Bool) : Set ℝ := if kind then Jset M else M

/-- `|X ∩ [u,v]|`. -/
def ivm (X : Set ℝ) (u v : ℝ) : ℝ := (volume (X ∩ Icc u v)).toReal

theorem ivm_nonneg (X : Set ℝ) (u v : ℝ) : 0 ≤ ivm X u v := ENNReal.toReal_nonneg

theorem vol_Icc_inter_ne_top (X : Set ℝ) (u v : ℝ) : volume (X ∩ Icc u v) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono inter_subset_right)

theorem ivm_le_len (X : Set ℝ) {u v : ℝ} (h : u ≤ v) : ivm X u v ≤ v - u := by
  have := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono (μ := volume) (inter_subset_right : X ∩ Icc u v ⊆ Icc u v))
  rwa [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at this

theorem ivm_mono_set {X Y : Set ℝ} (h : X ⊆ Y) (u v : ℝ) : ivm X u v ≤ ivm Y u v :=
  ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) (measure_mono (inter_subset_inter_left _ h))

/-- Splitting at a middle point. -/
theorem ivm_split {X : Set ℝ} (hX : MeasurableSet X) {u v w : ℝ} (h1 : u ≤ v) (h2 : v ≤ w) :
    ivm X u w = ivm X u v + ivm X v w := by
  unfold ivm
  have hU : X ∩ Icc u w = (X ∩ Icc u v) ∪ (X ∩ Icc v w) := by
    ext x; constructor
    · rintro ⟨hx, a1, a2⟩
      by_cases hv : x ≤ v
      · exact Or.inl ⟨hx, a1, hv⟩
      · exact Or.inr ⟨hx, le_of_lt (lt_of_not_ge hv), a2⟩
    · rintro (⟨hx, a1, a2⟩ | ⟨hx, a1, a2⟩)
      · exact ⟨hx, a1, by linarith⟩
      · exact ⟨hx, by linarith, a2⟩
  have hI : (X ∩ Icc u v) ∩ (X ∩ Icc v w) ⊆ {v} := by
    rintro x ⟨⟨_, _, a2⟩, ⟨_, a3, _⟩⟩; exact le_antisymm a2 a3
  have hnull : volume ((X ∩ Icc u v) ∩ (X ∩ Icc v w)) = 0 :=
    measure_mono_null hI Real.volume_singleton
  have key := measure_union_add_inter (X ∩ Icc u v) (hX.inter measurableSet_Icc) (μ := volume)
    (t := X ∩ Icc v w)
  rw [hnull, add_zero] at key
  rw [hU, key, ENNReal.toReal_add (vol_Icc_inter_ne_top _ _ _) (vol_Icc_inter_ne_top _ _ _)]

/-- Two disjoint (a.e.) measurable sets in a common hull. -/
theorem hull_bound {I R : Set ℝ} (hR : MeasurableSet R) {il ir rl rr : ℝ}
    (hI : I ⊆ Icc il ir) (hRi : R ⊆ Icc rl rr) (hrr : rl ≤ rr) (hnull : volume (I ∩ R) = 0) :
    (volume I).toReal + (volume R).toReal ≤ max ir rr - min il rl := by
  have hH0 : 0 ≤ max ir rr - min il rl := by
    have := le_max_right ir rr; have := min_le_right il rl; linarith
  have hsub : I ∪ R ⊆ Icc (min il rl) (max ir rr) := by
    rintro x (hx | hx)
    · exact ⟨le_trans (min_le_left _ _) (hI hx).1, le_trans (hI hx).2 (le_max_left _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (hRi hx).1, le_trans (hRi hx).2 (le_max_right _ _)⟩
  have key := measure_union_add_inter I hR (μ := volume)
  rw [hnull, add_zero] at key
  have hle := measure_mono (μ := volume) hsub
  rw [key, Real.volume_Icc] at hle
  have hIf : volume I ≠ ⊤ := ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono (hI.trans (Icc_subset_Icc (min_le_left il rl) (le_max_left ir rr))))
  have hRf : volume R ≠ ⊤ := ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono (hRi.trans (Icc_subset_Icc (min_le_right il rl) (le_max_right ir rr))))
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_add hIf hRf, ENNReal.toReal_ofReal hH0] at this

theorem iterSum_eq_nsmul (B : Set ℝ) : ∀ n : ℕ, iterSum n B = n • B
  | 0 => by simp [iterSum]; rfl
  | n + 1 => by rw [iterSum, iterSum_eq_nsmul B n, succ_nsmul]

section
variable {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a)
include W

theorem WCtx.Xm (kind : Bool) : MeasurableSet (Xk M kind) := by
  unfold Xk; split_ifs; exacts [W.Jm, W.Mm]
theorem WCtx.XM (kind : Bool) : Xk M kind ⊆ M := by
  unfold Xk; split_ifs; exacts [Jset_subset W.C.toMon, subset_rfl]
theorem WCtx.Xadd (kind : Bool) {u v : ℝ} (hu : u ∈ Xk M kind) (hv : v ∈ M) : u + v ∈ Xk M kind := by
  unfold Xk at *; split_ifs at * with h
  · exact Jset_add W.C.toMon hu hv
  · exact W.C.add _ hu _ hv
theorem WCtx.Xadd' (kind : Bool) : ∀ u ∈ Xk M kind, ∀ v ∈ Xk M kind, u + v ∈ Xk M kind :=
  fun u hu v hv => W.Xadd kind hu (W.XM kind hv)
theorem WCtx.X0 (kind : Bool) : ∀ x ∈ Xk M kind, 0 ≤ x := fun x hx => W.C.nonneg x (W.XM kind hx)

/-- Overlap null set, translated. -/
theorem WCtx.shifted_null : volume {x : ℝ | x - τ ∈ {y | y ∈ M ∧ 1 - τ - y ∈ M}} = 0 := by
  rw [vol_preimage_sub_const]; exact W.C.overlap_null

/-- `τ + (X ∩ [u,v]) ⊆ J` up to a null set (for `X = M`); exactly for `X = J`. -/
theorem WCtx.tau_shift_le (kind : Bool) (u v : ℝ) :
    ivm (Xk M kind) u v ≤ ivm (Jset M) (u + τ) (v + τ) := by
  unfold ivm
  have hsub : Xk M kind ∩ Icc u v ⊆ ((fun x => x + τ) ⁻¹' (Jset M ∩ Icc (u + τ) (v + τ))) ∪
      {y | y ∈ M ∧ 1 - τ - y ∈ M} := by
    rintro x ⟨hx, h1, h2⟩
    by_cases hJ : τ + x ∈ Jset M
    · exact Or.inl ⟨show x + τ ∈ Jset M by rwa [add_comm], by linarith, by linarith⟩
    · exact Or.inr (W.C.shift_exc_subset (W.XM kind hx) hJ)
  have hm := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [W.C.overlap_null, add_zero, measure_preimage_add_right] at hm
  exact ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) hm

/-- Translation by an actual point. -/
theorem WCtx.shift_le (kind : Bool) {h : ℝ} (hh : h ∈ M) (u v : ℝ) :
    ivm (Xk M kind) u v ≤ ivm (Xk M kind) (u + h) (v + h) := by
  unfold ivm
  have hsub : Xk M kind ∩ Icc u v ⊆ (fun x => x + h) ⁻¹' (Xk M kind ∩ Icc (u + h) (v + h)) := by
    rintro x ⟨hx, h1, h2⟩
    exact ⟨W.Xadd kind hx hh, by simp only [mem_Icc]; constructor <;> linarith⟩
  have := measure_mono (μ := volume) hsub
  rw [measure_preimage_add_right] at this
  exact ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) this

theorem WCtx.birth_null {u v : ℝ} (hv : v ≤ τ) : ivm (Jset M) u v = 0 := by
  unfold ivm
  have : Jset M ∩ Icc u v ⊆ Jset M ∩ Icc 0 τ := by
    rintro x ⟨hx, h1, h2⟩; exact ⟨hx, W.J0 x hx, by linarith⟩
  rw [measure_mono_null this W.C.birth]; rfl

theorem WCtx.cond_full {u v : ℝ} (hu : 1 - τ ≤ u) (huv : u ≤ v) : ivm M u v = v - u := by
  unfold ivm
  have : M ∩ Icc u v = Icc u v := by
    ext x; exact ⟨fun h => h.2, fun h => ⟨W.C.ray x (by linarith [h.1]), h⟩⟩
  rw [this, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]

theorem WCtx.stail_full {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) : ivm (Jset M) u v = v - u := by
  apply le_antisymm (ivm_le_len _ huv)
  unfold ivm
  have : Ioc u v ⊆ Jset M ∩ Icc u v := by
    intro x hx
    refine ⟨⟨W.C.ray x (by linarith [hx.1, W.C.τpos]), fun h => ?_⟩, hx.1.le, hx.2⟩
    have := W.C.nonneg _ h; linarith [hx.1]
  have := ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) (measure_mono (μ := volume) this)
  rwa [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at this

/-- Reflection about `1` (safe source) or about `c = 1 - τ` (ordinary source). -/
theorem WCtx.refl_le (cid : Bool) {u v : ℝ} (huv : u ≤ v) :
    ivm (Xk M cid) u v + ivm M ((if cid then 1 else 1 - τ) - v) ((if cid then 1 else 1 - τ) - u)
      ≤ v - u := by
  set h : ℝ := if cid then 1 else 1 - τ
  set R' := {x : ℝ | h - x ∈ M ∩ Icc (h - v) (h - u)}
  have hR'm : MeasurableSet R' :=
    (W.Mm.inter measurableSet_Icc).preimage (measurable_const.sub measurable_id)
  have hR'v : volume R' = volume (M ∩ Icc (h - v) (h - u)) := vol_reflect_gen _ h
  have hb := hull_bound (I := Xk M cid ∩ Icc u v) (R := R') hR'm (il := u) (ir := v) (rl := u)
    (rr := v) inter_subset_right (by
      intro x hx; obtain ⟨_, h1, h2⟩ := hx; exact ⟨by linarith, by linarith⟩) huv (by
      cases cid
      · apply measure_mono_null _ W.C.overlap_null
        rintro x ⟨⟨hx, -⟩, hx2, -⟩
        exact ⟨hx, hx2⟩
      · apply measure_mono_null _ measure_empty
        rintro x ⟨⟨hx, -⟩, hx2, -⟩
        simp only [Xk, ite_true] at hx
        exact hx.2 hx2)
  rw [hR'v, max_self, min_self] at hb
  exact hb

/-- Letter symmetry. -/
theorem WCtx.sym_eq {u v : ℝ} (huv : u ≤ v) :
    ivm M u v - ivm (Jset M) u v - ivm M (1 - v) (1 - u) + ivm (Jset M) (1 - v) (1 - u) = 0 := by
  set L := {t : ℝ | t ∈ M ∧ 1 - t ∈ M}
  have hLm : MeasurableSet L := W.Mm.inter (W.Mm.preimage (measurable_const.sub measurable_id))
  have hsplit : ∀ p q : ℝ, ivm M p q = ivm (Jset M) p q + ivm L p q := by
    intro p q
    unfold ivm
    have hU : M ∩ Icc p q = (Jset M ∩ Icc p q) ∪ (L ∩ Icc p q) := by
      ext t; constructor
      · rintro ⟨ht, hpq⟩
        by_cases h1 : 1 - t ∈ M
        · exact Or.inr ⟨⟨ht, h1⟩, hpq⟩
        · exact Or.inl ⟨⟨ht, h1⟩, hpq⟩
      · rintro (⟨ht, hpq⟩ | ⟨ht, hpq⟩)
        · exact ⟨ht.1, hpq⟩
        · exact ⟨ht.1, hpq⟩
    have hD : Disjoint (Jset M ∩ Icc p q) (L ∩ Icc p q) := by
      rw [Set.disjoint_left]; rintro t ⟨ht, -⟩ ⟨hL, -⟩; exact ht.2 hL.2
    rw [hU, measure_union hD (hLm.inter measurableSet_Icc),
      ENNReal.toReal_add (vol_Icc_inter_ne_top _ _ _) (vol_Icc_inter_ne_top _ _ _)]
  have hrefl : ivm L (1 - v) (1 - u) = ivm L u v := by
    unfold ivm
    have : L ∩ Icc (1 - v) (1 - u) = {t | 1 - t ∈ L ∩ Icc u v} := by
      ext t; simp only [L, mem_inter_iff, mem_setOf_eq, mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h2, by rwa [sub_sub_cancel]⟩, by linarith, by linarith⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨by rwa [sub_sub_cancel] at h2, h1⟩, by linarith, by linarith⟩
    rw [this, vol_reflect_gen]
  rw [hsplit u v, hsplit (1 - v) (1 - u), hrefl]; ring

/-- Dilation `ℓ |X ∩ [u,v]| ≤ |X ∩ [ℓu, ℓv]|`. -/
theorem WCtx.dil_le (kind : Bool) {u v : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ℓ * ivm (Xk M kind) u v ≤ ivm (Xk M kind) (ℓ * u) (ℓ * v) := by
  have h := inner_bound (S := Xk M kind ∩ Icc u v) ((W.Xm kind).inter measurableSet_Icc)
    (vol_Icc_inter_ne_top _ _ _) (c := ℓ) (r := 0) (B := ivm (Xk M kind) (ℓ * u) (ℓ * v))
    (by positivity) (by
      intro K hKc hKS
      rw [add_zero]
      rcases K.eq_empty_or_nonempty with he | hne
      · rw [he]; simp [ivm_nonneg]
      obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
      have hsub := iterSum_subset (W.Xadd' kind) hKS n
      have hv := iterSum_vol hKc hne (n + 1)
      have hKf : volume K ≠ ⊤ := ne_top_of_le_ne_top (vol_Icc_inter_ne_top _ u v) (measure_mono hKS)
      have h2 : volume (iterSum (n + 1) K) ≤
          volume (Xk M kind ∩ Icc (((n + 1 : ℕ) : ℝ) * u) (((n + 1 : ℕ) : ℝ) * v)) :=
        measure_mono (fun z hz => by have := hsub hz; push_cast at this ⊢; exact this)
      have := ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) (hv.trans h2)
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
      exact this)
  rw [add_zero] at h
  exact h

/-- Profiles are strips. -/
theorem WCtx.prof_eq_exact (kind : Bool) {h p : ℝ} :
    ivm (Xk M kind) (p - h) p = strip (Xk M kind) h p := by
  unfold ivm strip
  exact congrArg ENNReal.toReal (measure_congr (ae_eq_set_inter (Filter.Eventually.of_forall fun _ => Iff.rfl) Ioc_ae_eq_Icc.symm))

theorem WCtx.prof_eq_clip0 (kind : Bool) {h p : ℝ} (hp : p - h ≤ 0) :
    ivm (Xk M kind) 0 p = strip (Xk M kind) h p := by
  unfold ivm strip
  apply congrArg ENNReal.toReal
  apply le_antisymm
  · have hsub : Xk M kind ∩ Icc 0 p ⊆ (Xk M kind ∩ Ioc (p - h) p) ∪ {0} := by
      rintro x ⟨hx, h1, h2⟩
      rcases h1.lt_or_eq with h1 | h1
      · exact Or.inl ⟨hx, by linarith, h2⟩
      · exact Or.inr h1.symm
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp))
  · exact measure_mono (fun x ⟨hx, h1, h2⟩ => ⟨hx, W.X0 kind x hx, h2⟩)

theorem WCtx.prof_eq_clipA (kind : Bool) {h p : ℝ} (hp : p - h ≤ a) :
    ivm (Xk M kind) 0 p = strip (Xk M kind) h p := by
  unfold ivm strip
  apply congrArg ENNReal.toReal
  apply le_antisymm
  · have hsub : Xk M kind ∩ Icc 0 p ⊆ (Xk M kind ∩ Ioc (p - h) p) ∪ (M ∩ Icc 0 a) := by
      rintro x ⟨hx, h1, h2⟩
      by_cases hxp : x ≤ p - h
      · exact Or.inr ⟨W.XM kind hx, h1, by linarith⟩
      · exact Or.inl ⟨hx, lt_of_not_ge hxp, h2⟩
    have h0 : volume (M ∩ Icc 0 a) = 0 := by
      have := W.F_small (x := a) le_rfl
      unfold intervalMass at this
      exact (ENNReal.toReal_eq_zero_iff _).mp this |>.resolve_right (vol_inter_Icc_ne_top _ _)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h0, add_zero]))
  · exact measure_mono (fun x ⟨hx, h1, h2⟩ => ⟨hx, W.X0 kind x hx, h2⟩)

/-- Anchored sums: two prefixes starting at actual points `a` or `τ`. -/
theorem WCtx.asum_le (u v : Bool) {pj ps L R : ℝ}
    (hpj : (if u then τ else a) ≤ pj) (hps : (if v then τ else a) ≤ ps)
    (hL : L ≤ (if u then τ else a) + (if v then τ else a)) (hR : pj + ps ≤ R) :
    ivm (Xk M u) (if u then τ else a) pj + ivm (Xk M v) (if v then τ else a) ps ≤
      ivm (Xk M (u || v)) L R := by
  set S1 := Xk M u ∩ Icc (if u then τ else a) pj
  set S2 := Xk M v ∩ Icc (if v then τ else a) ps
  have hS1m : MeasurableSet S1 := (W.Xm u).inter measurableSet_Icc
  have hS2m : MeasurableSet S2 := (W.Xm v).inter measurableSet_Icc
  -- translating one set by the actual left endpoint of the other
  have htr : ∀ (k1 k2 : Bool) {p1 q1 q2 : ℝ}, (if k1 then τ else a) ≤ p1 →
      ivm (Xk M k2) (if k2 then τ else a) q2 ≤
        ivm (Xk M (k1 || k2)) ((if k1 then τ else a) + (if k2 then τ else a)) (q2 + p1) := by
    intro k1 k2 p1 q1 q2 hp1
    cases k1
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hp1 ⊢
      have := W.shift_le k2 W.amem (if k2 then τ else a) q2
      refine this.trans ?_
      rw [show (if k2 then τ else a) + a = a + (if k2 then τ else a) by ring]
      exact ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _)
        (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc le_rfl (by linarith))))
    · simp only [↓reduceIte, Bool.true_or] at hp1 ⊢
      have := W.tau_shift_le k2 (if k2 then τ else a) q2
      refine this.trans ?_
      have e : (if k2 then τ else a) + τ = τ + (if k2 then τ else a) := by ring
      rw [e]
      exact ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _)
        (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc le_rfl (by linarith))))
  have hdestm : MeasurableSet (Xk M (u || v) ∩ Icc L R) := (W.Xm _).inter measurableSet_Icc
  have hkey : ∀ K1, IsCompact K1 → K1 ⊆ S1 → ∀ K2, IsCompact K2 → K2 ⊆ S2 →
      (volume K1).toReal + (volume K2).toReal ≤ ivm (Xk M (u || v)) L R := by
    intro K1 hK1 hK1S K2 hK2 hK2S
    have hK1f : volume K1 ≠ ⊤ := ne_top_of_le_ne_top (vol_Icc_inter_ne_top _ _ _) (measure_mono hK1S)
    have hK2f : volume K2 ≠ ⊤ := ne_top_of_le_ne_top (vol_Icc_inter_ne_top _ _ _) (measure_mono hK2S)
    rcases K1.eq_empty_or_nonempty with h1 | h1
    · rw [h1, measure_empty, ENNReal.toReal_zero, zero_add]
      have hm := ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) (measure_mono (μ := volume) hK2S)
      refine hm.trans ((htr u v (q1 := 0) hpj).trans ?_)
      exact ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _)
        (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc hL (by linarith))))
    rcases K2.eq_empty_or_nonempty with h2 | h2
    · rw [h2, measure_empty, ENNReal.toReal_zero, add_zero]
      have hm := ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) (measure_mono (μ := volume) hK1S)
      refine hm.trans ((htr v u (q1 := 0) hps).trans ?_)
      rw [Bool.or_comm]
      exact ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _)
        (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc (by linarith) (by linarith))))
    have hbm := bm hK1 hK2 h1 h2
    have hsub : K1 + K2 ⊆ Xk M (u || v) ∩ Icc L R := by
      rintro _ ⟨x, hx, z, hz, rfl⟩
      obtain ⟨hx1, hx2, hx3⟩ := hK1S hx
      obtain ⟨hz1, hz2, hz3⟩ := hK2S hz
      refine ⟨?_, by linarith, by linarith⟩
      cases u <;> cases v <;> simp only [Xk, Bool.false_or, Bool.or_false, Bool.true_or,
        Bool.false_eq_true, ite_false, ite_true] at hx1 hz1 ⊢
      · exact W.C.add _ hx1 _ hz1
      · rw [add_comm]; exact Jset_add W.C.toMon hz1 hx1
      · exact Jset_add W.C.toMon hx1 hz1
      · exact Jset_add W.C.toMon hx1 hz1.1
    have := ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) (hbm.trans (measure_mono hsub))
    rwa [ENNReal.toReal_add hK1f hK2f] at this
  -- inner regularity, twice
  have step : ∀ K1, IsCompact K1 → K1 ⊆ S1 →
      1 * (volume S2).toReal + (volume K1).toReal ≤ ivm (Xk M (u || v)) L R := by
    intro K1 hK1 hK1S
    exact inner_bound hS2m (vol_Icc_inter_ne_top _ _ _) zero_le_one (fun K2 hK2 hK2S => by
      have := hkey K1 hK1 hK1S K2 hK2 hK2S; linarith)
  have := inner_bound hS1m (vol_Icc_inter_ne_top _ _ _) zero_le_one (r := (volume S2).toReal)
    (B := ivm (Xk M (u || v)) L R) (fun K1 hK1 hK1S => by have := step K1 hK1 hK1S; linarith)
  have h2 : ivm (Xk M u) (if u then τ else a) pj + ivm (Xk M v) (if v then τ else a) ps =
      (volume S1).toReal + (volume S2).toReal := rfl
  linarith

/-- **Outer reflection.** -/
theorem WCtx.orefl_le (cid u v : Bool)
    (hcomp : (if cid then ((u && !v) || (!u && v)) else (!u && !v)) = true)
    {σ : ℝ} (hσ : σ ∈ M) {pi pj L R : ℝ} (hLR : L ≤ R) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (g1 : L ≤ (if cid then 1 else 1 - τ) - σ - ℓ * pj)
    (g2 : (if cid then 1 else 1 - τ) - σ - ℓ * pi ≤ R) :
    ℓ * ivm (Xk M u) pi pj + ivm (Xk M v) L R ≤ R - L := by
  have hb := receiver_bound (S := Xk M u ∩ Icc pi pj) (R := Xk M v ∩ Icc L R)
    ((W.Xm u).inter measurableSet_Icc) ((W.Xm v).inter measurableSet_Icc) inter_subset_right
    inter_subset_right hLR (σ := σ) (h := if cid then 1 else 1 - τ) hℓ (by
      intro K hKc hKS hK0
      obtain ⟨n', rfl⟩ : ∃ n', ℓ = n' + 1 := ⟨ℓ - 1, by omega⟩
      have hit := iterSum_subset (W.Xadd' u) hKS n'
      have himg : ∀ x, x - σ ∈ iterSum (n' + 1) K → x ∈ Xk M u := by
        intro x hx
        have := W.Xadd u (hit hx).1 hσ
        rwa [sub_add_cancel] at this
      cases cid
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_true,
          Bool.not_eq_eq_eq_not, Bool.not_true] at hcomp ⊢
        obtain ⟨hu, hv⟩ := hcomp
        subst hu; subst hv
        apply measure_mono_null _ W.C.overlap_null
        rintro x ⟨hx1, hx2, -⟩
        exact ⟨himg x hx1, hx2⟩
      · simp only [↓reduceIte] at ⊢
        apply measure_mono_null _ measure_empty
        rintro x ⟨hx1, hx2, -⟩
        have hxu := himg x hx1
        cases u <;> cases v <;> simp at hcomp
        · simp only [Xk, Bool.false_eq_true, ↓reduceIte] at hxu hx2
          exact hx2.2 (by rw [sub_sub_cancel]; exact hxu)
        · simp only [Xk, Bool.false_eq_true, ↓reduceIte] at hxu hx2
          exact hxu.2 hx2)
  have e1 : max (ℓ * pj + σ) ((if cid then 1 else 1 - τ) - L) = (if cid then 1 else 1 - τ) - L :=
    max_eq_right (by linarith)
  have e2 : min (ℓ * pi + σ) ((if cid then 1 else 1 - τ) - R) = (if cid then 1 else 1 - τ) - R :=
    min_eq_right (by linarith)
  rw [e1, e2] at hb
  unfold ivm; linarith

omit W in
theorem add_singleton_eq (S : Set ℝ) (c : ℝ) : S + {c} = {x | x - c ∈ S} := by
  ext x; constructor
  · rintro ⟨s, hs, t, ht, rfl⟩; rw [mem_singleton_iff.mp ht]; simpa using hs
  · intro hx; exact ⟨x - c, hx, c, rfl, by ring⟩

/-- **Dense endpoint growth.** `|rA| ≥ e + (r-1)·min(y-a, 2e)` for `A = M ∩ [a,y]`. -/
theorem WCtx.dense_growth {y : ℝ} (hy : y ∈ M) (hay : a ≤ y) (r : ℕ) (hr : 1 ≤ r) :
    ivm M a y + (r - 1) * min (y - a) (2 * ivm M a y) ≤
      (volume (iterSum r (M ∩ Icc a y))).toReal := by
  set A := M ∩ Icc a y
  set A' := {x : ℝ | x + a ∈ A}
  have hA : IsCompact A := isCompact_Icc.inter_left W.C.closed
  have hAe : A = A' + {a} := by rw [add_singleton_eq]; ext x; simp [A']
  have hA'c : IsCompact A' := by
    have : A' = (fun x => x - a) '' A := by
      ext x; constructor
      · intro hx; exact ⟨x + a, hx, by ring⟩
      · rintro ⟨z, hz, rfl⟩; show z - a + a ∈ A; rwa [sub_add_cancel]
    rw [this]; exact hA.image (continuous_id.sub continuous_const)
  have hA'sub : A' ⊆ Icc 0 (y - a) := by
    intro x hx; obtain ⟨_, h1, h2⟩ := hx; exact ⟨by linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ A' := by show 0 + a ∈ A; rw [zero_add]; exact ⟨W.amem, le_rfl, hay⟩
  have hw : y - a ∈ A' := by show y - a + a ∈ A; rw [sub_add_cancel]; exact ⟨hy, hay, le_rfl⟩
  have hvA : volume A' = volume A := by
    show volume {x : ℝ | x + a ∈ A} = volume A
    have : {x : ℝ | x + a ∈ A} = (fun x => x + a) ⁻¹' A := rfl
    rw [this, measure_preimage_add_right]
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hg := growth_iter A' hA'c hA'sub h0 hw k
  rw [hvA] at hg
  have hsum : iterSum (k + 1) A = ((k + 1) • A') + {(k + 1 : ℕ) • a} := by
    rw [iterSum_eq_nsmul, hAe, nsmul_add, nsmul_singleton]
  have hvol : volume (iterSum (k + 1) A) = volume ((k + 1) • A') := by
    rw [hsum, add_singleton_eq, vol_preimage_sub_const]
  rw [hvol]
  push_cast
  have : ((k : ℝ) + 1 - 1) = k := by ring
  rw [this]
  exact hg

/-- Images of `A = M ∩ [a,y]`: `rA + shift ⊆ M ∩ [ra + s, ry + s]`. -/
theorem WCtx.dense_img_sub {y : ℝ} {r : ℕ} (hr : 1 ≤ r) {sh : ℝ} (hsh : sh ∈ M) :
    {x | x - sh ∈ iterSum r (M ∩ Icc a y)} ⊆ M ∩ Icc (r * a + sh) (r * y + sh) := by
  intro x hx
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have := iterSum_subset (fun s hs t ht => W.C.add s hs t ht) (K := M ∩ Icc a y)
    (lo := a) (hi := y) subset_rfl n hx
  obtain ⟨h1, h2, h3⟩ := this
  refine ⟨?_, ?_, ?_⟩
  · have := W.C.add _ h1 _ hsh; rwa [sub_add_cancel] at this
  · push_cast at h2 ⊢; linarith
  · push_cast at h3 ⊢; linarith

/-- With a positive `τ`-coefficient the image is safe up to the translated overlap. -/
theorem WCtx.tau_img_safe {x z : ℝ} (hz : z ∈ M) (hx : x = z + τ) :
    x ∈ Jset M ∨ x - τ ∈ {y | y ∈ M ∧ 1 - τ - y ∈ M} := by
  by_cases hJ : x ∈ Jset M
  · exact Or.inl hJ
  · right
    refine ⟨by rw [hx, add_sub_cancel_right]; exact hz, ?_⟩
    by_contra h
    exact hJ ⟨by rw [hx, add_comm]; exact W.C.add _ W.C.τmem _ hz,
      by rwa [show 1 - τ - (x - τ) = 1 - x by ring] at h⟩


/-- Anchored sums from general actual starts: `s ∈ M` for an ordinary source,
`s - τ ∈ M` for a safe one (e.g. `kτ`, `k ≥ 1`). -/
theorem WCtx.asum_gen (u v : Bool) {s1 s2 pj ps L R : ℝ}
    (hs1 : if u then s1 - τ ∈ M else s1 ∈ M) (hs2 : if v then s2 - τ ∈ M else s2 ∈ M)
    (hpj : s1 ≤ pj) (hps : s2 ≤ ps) (hL : L ≤ s1 + s2) (hR : pj + ps ≤ R) :
    ivm (Xk M u) s1 pj + ivm (Xk M v) s2 ps ≤ ivm (Xk M (u || v)) L R := by
  set S1 := Xk M u ∩ Icc s1 pj
  set S2 := Xk M v ∩ Icc s2 ps
  have hS1m : MeasurableSet S1 := (W.Xm u).inter measurableSet_Icc
  have hS2m : MeasurableSet S2 := (W.Xm v).inter measurableSet_Icc
  have htr : ∀ (k1 k2 : Bool) {s t q : ℝ}, (if k1 then s - τ ∈ M else s ∈ M) →
      ivm (Xk M k2) t q ≤ ivm (Xk M (k1 || k2)) (t + s) (q + s) := by
    intro k1 k2 s t q hs
    cases k1
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hs ⊢
      exact W.shift_le k2 hs t q
    · simp only [↓reduceIte, Bool.true_or] at hs ⊢
      have h1 := W.shift_le k2 hs t q
      have h2 := W.tau_shift_le k2 (t + (s - τ)) (q + (s - τ))
      rw [show t + (s - τ) + τ = t + s by ring, show q + (s - τ) + τ = q + s by ring] at h2
      exact h1.trans h2
  have hkey : ∀ K1, IsCompact K1 → K1 ⊆ S1 → ∀ K2, IsCompact K2 → K2 ⊆ S2 →
      (volume K1).toReal + (volume K2).toReal ≤ ivm (Xk M (u || v)) L R := by
    intro K1 hK1 hK1S K2 hK2 hK2S
    have hK1f : volume K1 ≠ ⊤ := ne_top_of_le_ne_top (vol_Icc_inter_ne_top _ _ _) (measure_mono hK1S)
    have hK2f : volume K2 ≠ ⊤ := ne_top_of_le_ne_top (vol_Icc_inter_ne_top _ _ _) (measure_mono hK2S)
    rcases K1.eq_empty_or_nonempty with h1 | h1
    · rw [h1, measure_empty, ENNReal.toReal_zero, zero_add]
      have hm := ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) (measure_mono (μ := volume) hK2S)
      refine hm.trans ((htr u v hs1).trans ?_)
      exact ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _)
        (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc (by linarith) (by linarith))))
    rcases K2.eq_empty_or_nonempty with h2 | h2
    · rw [h2, measure_empty, ENNReal.toReal_zero, add_zero]
      have hm := ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) (measure_mono (μ := volume) hK1S)
      refine hm.trans ((htr v u hs2).trans ?_)
      rw [Bool.or_comm]
      exact ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _)
        (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc (by linarith) (by linarith))))
    have hbm := bm hK1 hK2 h1 h2
    have hsub : K1 + K2 ⊆ Xk M (u || v) ∩ Icc L R := by
      rintro _ ⟨x, hx, z, hz, rfl⟩
      obtain ⟨hx1, hx2, hx3⟩ := hK1S hx
      obtain ⟨hz1, hz2, hz3⟩ := hK2S hz
      refine ⟨?_, by linarith, by linarith⟩
      cases u <;> cases v <;> simp only [Xk, Bool.false_or, Bool.or_false, Bool.true_or,
        Bool.false_eq_true, ite_false, ite_true] at hx1 hz1 ⊢
      · exact W.C.add _ hx1 _ hz1
      · rw [add_comm]; exact Jset_add W.C.toMon hz1 hx1
      · exact Jset_add W.C.toMon hx1 hz1
      · exact Jset_add W.C.toMon hx1 hz1.1
    have := ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) (hbm.trans (measure_mono hsub))
    rwa [ENNReal.toReal_add hK1f hK2f] at this
  have step : ∀ K1, IsCompact K1 → K1 ⊆ S1 →
      1 * (volume S2).toReal + (volume K1).toReal ≤ ivm (Xk M (u || v)) L R := by
    intro K1 hK1 hK1S
    exact inner_bound hS2m (vol_Icc_inter_ne_top _ _ _) zero_le_one (fun K2 hK2 hK2S => by
      have := hkey K1 hK1 hK1S K2 hK2 hK2S; linarith)
  have := inner_bound hS1m (vol_Icc_inter_ne_top _ _ _) zero_le_one (r := (volume S2).toReal)
    (B := ivm (Xk M (u || v)) L R) (fun K1 hK1 hK1S => by have := step K1 hK1 hK1S; linarith)
  have h2 : ivm (Xk M u) s1 pj + ivm (Xk M v) s2 ps = (volume S1).toReal + (volume S2).toReal := rfl
  linarith

/-- Affine push: `ℓ |X ∩ [u,v]| ≤ |X ∩ [L,R]|` when `σ + ℓ[u,v] ⊆ [L,R]`, `σ ∈ M`. -/
theorem WCtx.apush_le (kind : Bool) {σ u v L R : ℝ} (hσ : σ ∈ M) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h1 : L ≤ σ + ℓ * u) (h2 : σ + ℓ * v ≤ R) :
    ℓ * ivm (Xk M kind) u v ≤ ivm (Xk M kind) L R := by
  have h := inner_bound (S := Xk M kind ∩ Icc u v) ((W.Xm kind).inter measurableSet_Icc)
    (vol_Icc_inter_ne_top _ _ _) (c := ℓ) (r := 0) (B := ivm (Xk M kind) L R)
    (by positivity) (by
      intro K hKc hKS
      rw [add_zero]
      rcases K.eq_empty_or_nonempty with he | hne
      · rw [he]; simp [ivm_nonneg]
      obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
      have hsub := iterSum_subset (W.Xadd' kind) hKS n
      have hv := iterSum_vol hKc hne (n + 1)
      have hKf : volume K ≠ ⊤ := ne_top_of_le_ne_top (vol_Icc_inter_ne_top _ u v) (measure_mono hKS)
      set I := {x : ℝ | x - σ ∈ iterSum (n + 1) K}
      have hIv : volume I = volume (iterSum (n + 1) K) := vol_preimage_sub_const _ _
      have h3 : volume I ≤ volume (Xk M kind ∩ Icc L R) :=
        measure_mono (fun z hz => by
          have := hsub hz
          refine ⟨?_, ?_, ?_⟩
          · have := W.Xadd kind this.1 hσ; rwa [sub_add_cancel] at this
          · push_cast at this h1; nlinarith [this.2.1]
          · push_cast at this h2; nlinarith [this.2.2])
      rw [hIv] at h3
      have := ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) (hv.trans h3)
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
      exact this)
  rw [add_zero] at h
  exact h

omit W in
theorem ivm_mono_int (X : Set ℝ) {u v u' v' : ℝ} (h1 : u' ≤ u) (h2 : v ≤ v') :
    ivm X u v ≤ ivm X u' v' :=
  ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _)
    (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc h1 h2)))

end

end Leanify.ScalarR4
