module
public import Leanify.ScalarR4.PhysSem
public import Leanify.ScalarR4.PhysCheck
public import Leanify.ScalarR4.Filled
public import Leanify.ScalarR4.WordBranch

@[expose] public section


/-! merged module `Leanify.ScalarR4.RemBranch` (cj_cluster): `Leanify.ScalarR4.PhysSound`, `Leanify.ScalarR4.RemBranch` -/

section
-- from `Leanify.ScalarR4.PhysSound`
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace Leanify.ScalarR4
open Erdos361.W0Contract

/-- Source facts used by a physical certificate. -/
structure PFacts (M : Set ℝ) (τ a y : ℝ) (c : PCert) : Prop where
  W : WCtx M τ a
  ymem : y ∈ M
  ay : a ≤ y
  ylast : c.last = true → y ≤ c.d - ((c.n : ℝ) - 1) * a ∧
    ∀ m ∈ M, y < m → m ≤ c.d - ((c.n : ℝ) - 1) * a → False
  sparse : c.density = 1 → 2 * intervalMass M y ≤ y - a
  dense : c.density = 2 → y - a ≤ 2 * intervalMass M y
  zpF : ∀ v, c.zp = some v → ivm M 0 (v.ev a τ y) = 0
  zintF : ∀ q ∈ c.zints, ivm M (q.1.ev a τ y) (q.2.ev a τ y) = 0
  presF : ∀ p, c.pres = some p → ∃ x ∈ M, p.1.ev a τ y ≤ x ∧ x ≤ p.2.ev a τ y
  denseS : c.density = 2 → y - a < 2 * intervalMass M y
  winF : c.win = true → ∀ m ∈ M, (c.d : ℝ) - a ≤ m → m ≤ 3 * (c.d : ℝ) - 1 → False
  thirdF : c.third = 1 → 3 * intervalMass M y ≤ y - a

def pv (c : PCert) (a τ y : ℝ) (i : ℕ) : ℝ := (c.pt i).ev a τ y

def xv (M : Set ℝ) (c : PCert) (a τ y : ℝ) (x : ℕ) : ℝ :=
  if x < c.K then ivm M (pv c a τ y x) (pv c a τ y (x + 1))
  else ivm (Jset M) (pv c a τ y (x - c.K)) (pv c a τ y (x - c.K + 1))

theorem pv_mono {c : PCert} {a τ y : ℝ} (hord : ∀ i < c.K, pv c a τ y i ≤ pv c a τ y (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ c.K) : pv c a τ y i ≤ pv c a τ y j := by
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases Nat.of_le_succ hij with h | h
    · exact (ih h (by omega)).trans (hord j (by omega))
    · rw [h]

theorem tele_ivm {X : Set ℝ} (hX : MeasurableSet X) {c : PCert} {a τ y : ℝ}
    (hord : ∀ i < c.K, pv c a τ y i ≤ pv c a τ y (i + 1)) (i : ℕ) :
    ∀ k, i + k ≤ c.K → ∑ x ∈ Finset.Ico i (i + k), ivm X (pv c a τ y x) (pv c a τ y (x + 1)) =
      ivm X (pv c a τ y i) (pv c a τ y (i + k))
  | 0, _ => by
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty]
    unfold ivm
    rw [Icc_self, measure_mono_null inter_subset_right Real.volume_singleton]; rfl
  | k + 1, hk => by
    rw [show i + (k + 1) = (i + k) + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      tele_ivm hX hord i k (by omega)]
    exact (ivm_split hX (pv_mono hord (by omega) (by omega)) (hord _ (by omega))).symm

/-- Word-row clock lists. -/
def plist (c : PCert) (a τ y : ℝ) : List (ℕ × Prof) → List ℝ
  | [] => []
  | (k, p) :: rest => List.replicate k (pv c a τ y p.i) ++ plist c a τ y rest

section
variable {M : Set ℝ} {τ a y : ℝ} {c : PCert} (H : PFacts M τ a y c)
  (hD : domHolds c.dom a τ y)
  (hord : ∀ i < c.K, pv c a τ y i ≤ pv c a τ y (i + 1)) (hp0 : pv c a τ y 0 = 0)
include H hD hord hp0

theorem pv_nonneg {i : ℕ} (hi : i ≤ c.K) : 0 ≤ pv c a τ y i := by
  rw [← hp0]; exact pv_mono hord (Nat.zero_le i) hi

theorem hval (hid : ℕ) (hh : hid ≤ 2) :
    (PCert.per hid).ev a τ y ∈ M ∧ 0 < (PCert.per hid).ev a τ y := by
  unfold PCert.per
  split_ifs
  · simp; exact ⟨H.W.amem, H.W.apos⟩
  · simp; exact ⟨H.W.C.τmem, H.W.C.τpos⟩
  · simp; exact ⟨H.ymem, lt_of_lt_of_le H.W.apos H.ay⟩

theorem dot_ivec (kind : Bool) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ c.K) :
    dotw (c.ivec kind i j) (2 * c.K) (xv M c a τ y) =
      ivm (Xk M kind) (pv c a τ y i) (pv c a τ y j) := by
  have hrw : c.ivec kind i j = WCert.vrng (c.kindOff kind + i) (c.kindOff kind + j) := by
    funext x; simp [PCert.ivec, WCert.vrng]
  rw [hrw, dotw_rng (by unfold PCert.kindOff; split_ifs <;> omega)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  cases kind
  · simp only [PCert.kindOff, Bool.false_eq_true, ↓reduceIte, zero_add, Xk]
    rw [← tele_ivm H.W.Mm hord i k hj]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    simp only [Finset.mem_Ico] at hx
    simp [xv, show x < c.K by omega]
  · simp only [PCert.kindOff, ↓reduceIte, Xk]
    rw [← tele_ivm H.W.Jm hord i k hj]
    rw [show c.K + i = i + c.K by ring, show c.K + (i + k) = (i + k) + c.K by ring,
      ← Finset.sum_Ico_add']
    refine Finset.sum_congr rfl (fun x hx => ?_)
    simp only [Finset.mem_Ico] at hx
    simp [xv, show x + c.K - c.K = x by omega]

theorem dot_prof (p : Prof) (hp : c.profOK p = true) :
    dotw (c.profVec p) (2 * c.K) (xv M c a τ y) =
      strip (Xk M p.kind) ((PCert.per p.hid).ev a τ y) (pv c a τ y p.i) := by
  simp only [PCert.profOK, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hh, hsi⟩, hiK⟩, hc⟩ := hp
  unfold PCert.profVec
  rw [dot_ivec H hD hord hp0 p.kind hsi hiK]
  rcases hcl : p.clip with _ | ⟨b, g⟩
  · rw [hcl] at hc
    simp only [decide_eq_true_eq] at hc
    have : pv c a τ y p.start = pv c a τ y p.i - (PCert.per p.hid).ev a τ y := by
      unfold pv; rw [hc, Aff.ev_sub]
    rw [this]; exact H.W.prof_eq_exact p.kind
  · rw [hcl] at hc
    cases b
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hle := leOK_sound hc.2 hD
      simp only [Aff.ev_sub, Aff.ev_zero] at hle
      rw [hc.1, hp0]
      exact H.W.prof_eq_clip0 p.kind (by unfold pv at *; linarith)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hle := leOK_sound hc.2 hD
      simp only [Aff.ev_sub, Aff.ev_A] at hle
      rw [hc.1, hp0]
      exact H.W.prof_eq_clipA p.kind (by unfold pv at *; linarith)

theorem strip_mono_X (kind : Bool) {h : ℝ} (hhM : h ∈ M) (hh : 0 < h) {s s' : ℝ} (hs : s ≤ s') :
    strip (Xk M kind) h s ≤ strip (Xk M kind) h s' := by
  cases kind
  · exact H.W.C.P_mono hhM hh hs
  · exact H.W.C.Q_mono hhM hh hs

theorem strip_lip_X (kind : Bool) {h : ℝ} (hhM : h ∈ M) (hh : 0 < h) {s s' : ℝ} (hs : s ≤ s') :
    strip (Xk M kind) h s' ≤ strip (Xk M kind) h s + (s' - s) := by
  cases kind
  · exact H.W.C.P_lip hhM hh hs
  · exact H.W.C.Q_lip hhM hh hs

theorem ivm_M0y : ivm M 0 y = ivm M a y := by
  rw [ivm_split H.W.Mm H.W.apos.le H.ay]
  have : ivm M 0 a = 0 := H.W.F_small le_rfl
  linarith

/-- Dense image volume. -/
theorem dense_vol (hd : c.density = 2) (r : ℕ) (hr : 1 ≤ r) :
    ivm M 0 y + (r - 1) * (y - a) ≤ (volume (iterSum r (M ∩ Icc a y))).toReal := by
  have hg := H.W.dense_growth H.ymem H.ay r hr
  have hdn := H.dense hd
  have : intervalMass M y = ivm M 0 y := rfl
  rw [ivm_M0y H hD hord hp0] at this
  rw [ivm_M0y H hD hord hp0]
  have hmin : min (y - a) (2 * ivm M a y) = y - a := min_eq_left (by linarith)
  rw [hmin] at hg
  exact hg

/-- Image volume in either density branch. -/
theorem img_vol (hd : c.density = 1 ∨ c.density = 2) (r : ℕ) (hr : 1 ≤ r) :
    ((c.gmul r : ℚ) : ℝ) * ivm M 0 y + (c.gext r).ev a τ y ≤
      (volume (iterSum r (M ∩ Icc a y))).toReal := by
  rcases hd with hd | hd
  · have hg := H.W.dense_growth H.ymem H.ay r hr
    have hsp := H.sparse hd
    have : intervalMass M y = ivm M 0 y := rfl
    rw [ivm_M0y H hD hord hp0] at this
    rw [ivm_M0y H hD hord hp0]
    have hmin : min (y - a) (2 * ivm M a y) = 2 * ivm M a y := min_eq_right (by linarith)
    rw [hmin] at hg
    simp only [PCert.gmul, PCert.gext, hd, ↓reduceIte, Aff.ev_zero]
    push_cast; nlinarith
  · have hv := dense_vol H hD hord hp0 hd r hr
    simp only [PCert.gmul, PCert.gext, hd, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, PCert.extra,
      Aff.ev_smul, Aff.ev_sub, Aff.ev_Y, Aff.ev_A]
    push_cast; linarith

theorem shift_mem (ka kt ky : ℕ) :
    (PCert.dshift ka kt ky).ev a τ y ∈ M := by
  simp only [PCert.dshift, Aff.ev_add, Aff.ev_smul, Aff.ev_A, Aff.ev_T, Aff.ev_Y]
  push_cast
  exact H.W.C.add _ (H.W.C.add _ (H.W.C.toMon.nsmul_mem H.W.amem ka) _
    (H.W.C.toMon.nsmul_mem H.W.C.τmem kt)) _ (H.W.C.toMon.nsmul_mem H.ymem ky)

/-- The dense image, translated, lies in `X_kind` up to a null set. -/
theorem dense_img_in (r ka kt ky : ℕ) (hr : 1 ≤ r) (kind : Bool) (hk : kind = false ∨ 1 ≤ kt) :
    {x | x - (PCert.dshift ka kt ky).ev a τ y ∈ iterSum r (M ∩ Icc a y)} ⊆
      Xk M kind ∪ {x | x - τ ∈ {z | z ∈ M ∧ 1 - τ - z ∈ M}} := by
  intro x hx
  have hsub := H.W.dense_img_sub (y := y) hr (shift_mem H hD hord hp0 ka kt ky) hx
  cases kind
  · exact Or.inl hsub.1
  · rcases hk with hk | hk
    · cases hk
    have hz : x - τ ∈ M := by
      have hx' := (iterSum_subset (fun s hs t ht => H.W.C.add s hs t ht) (K := M ∩ Icc a y)
        (lo := a) (hi := y) subset_rfl (r - 1) (by rwa [show r - 1 + 1 = r by omega])).1
      obtain ⟨kt', rfl⟩ : ∃ kt', kt = kt' + 1 := ⟨kt - 1, by omega⟩
      have : x - τ = (x - (PCert.dshift ka (kt' + 1) ky).ev a τ y) +
          ((ka : ℝ) * a + kt' * τ + ky * y) := by
        simp only [PCert.dshift, Aff.ev_add, Aff.ev_smul, Aff.ev_A, Aff.ev_T, Aff.ev_Y]
        push_cast; ring
      rw [this]
      exact H.W.C.add _ hx' _ (H.W.C.add _ (H.W.C.add _ (H.W.C.toMon.nsmul_mem H.W.amem ka) _
        (H.W.C.toMon.nsmul_mem H.W.C.τmem kt')) _ (H.W.C.toMon.nsmul_mem H.ymem ky))
    rcases H.W.tau_img_safe hz (x := x) (by ring) with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- Global breakpoint facts from the checker. -/
structure PGlob (c : PCert) : Prop where
  ptT : c.pt c.iT = Aff.T
  lastY : c.last = true → c.iY ≤ c.K ∧ c.pt c.iY = Aff.Y ∧ c.iSL ≤ c.K ∧
    c.pt c.iSL = Aff.const c.d - ((c.n : ℚ) - 1) • Aff.A

theorem dot_vadd (v w : ℕ → ℚ) : dotw (PCert.vadd v w) (2 * c.K) (xv M c a τ y) =
    dotw v (2 * c.K) (xv M c a τ y) + dotw w (2 * c.K) (xv M c a τ y) := dotw_add v w _ _
theorem dot_vsub (v w : ℕ → ℚ) : dotw (PCert.vsub v w) (2 * c.K) (xv M c a τ y) =
    dotw v (2 * c.K) (xv M c a τ y) - dotw w (2 * c.K) (xv M c a τ y) := dotw_sub v w _ _
theorem dot_vsmul (k : ℚ) (v : ℕ → ℚ) : dotw (PCert.vsmul k v) (2 * c.K) (xv M c a τ y) =
    k * dotw v (2 * c.K) (xv M c a τ y) := dotw_smul k v _ _
theorem dot_vzero : dotw PCert.vzero (2 * c.K) (xv M c a τ y) = 0 := dotw_zero _ _

theorem ev_pt_eq {f g : Aff} (h : f = g) : f.ev a τ y = g.ev a τ y := by rw [h]

/-- Word values. -/
theorem word_val (hid : ℕ) (hh : hid ≤ 2) (safe : Option Prof) :
    ∀ ps : List (ℕ × Prof), (∀ p ∈ ps, c.profOK p.2 = true ∧ p.2.hid = hid ∧ p.2.kind = false) →
      (∀ q, safe = some q → c.profOK q = true ∧ q.hid = hid ∧ q.kind = true) →
      dotw (c.wordVec safe ps) (2 * c.K) (xv M c a τ y) =
        (match safe with
         | none => 0
         | some q => strip (Jset M) ((PCert.per hid).ev a τ y) (pv c a τ y q.i)) +
        ((plist c a τ y ps).map (strip M ((PCert.per hid).ev a τ y))).sum ∧
      (c.wordClock safe ps).ev a τ y =
        (match safe with | none => 0 | some q => pv c a τ y q.i) + (plist c a τ y ps).sum
  | [], _, hs => by
    cases safe with
    | none => simp [PCert.wordVec, PCert.wordClock, plist, dot_vzero H hD hord hp0]
    | some q =>
      obtain ⟨hq, hqh, hqk⟩ := hs q rfl
      simp only [PCert.wordVec, PCert.wordClock, plist, List.map_nil, List.sum_nil, add_zero]
      refine ⟨?_, rfl⟩
      rw [dot_prof H hD hord hp0 q hq, hqh, hqk]; rfl
  | (k, p) :: rest, hps, hs => by
    obtain ⟨ih1, ih2⟩ := word_val hid hh safe rest (fun p hp => hps p (List.mem_cons_of_mem _ hp)) hs
    obtain ⟨hp1, hp2, hp3⟩ := hps (k, p) (List.mem_cons_self)
    simp only [PCert.wordVec, PCert.wordClock, plist, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    constructor
    · rw [dot_vadd H hD hord hp0, dot_vsmul H hD hord hp0, ih1, dot_prof H hD hord hp0 p hp1, hp2, hp3]
      simp only [Xk, Bool.false_eq_true, ↓reduceIte]
      push_cast; ring
    · simp only [Aff.ev_add, Aff.ev_smul, ih2]; unfold pv; push_cast; ring

theorem plist_nonneg (ps : List (ℕ × Prof)) (hps : ∀ p ∈ ps, p.2.i ≤ c.K) :
    ∀ s ∈ plist c a τ y ps, 0 ≤ s := by
  induction ps with
  | nil => simp [plist]
  | cons q rest ih =>
    intro s hs
    simp only [plist, List.mem_append, List.mem_replicate] at hs
    rcases hs with ⟨-, rfl⟩ | hs
    · exact pv_nonneg H hD hord hp0 (hps q List.mem_cons_self)
    · exact ih (fun p hp => hps p (List.mem_cons_of_mem _ hp)) s hs

omit H hD hord hp0 in
theorem ivm_le_outside {X : Set ℝ} {u v lo hi : ℝ} (hnull : volume (X ∩ Icc lo hi) = 0) :
    ivm X u v ≤ max 0 (lo - u) + max 0 (v - hi) := by
  have hcov : X ∩ Icc u v ⊆ (X ∩ Icc lo hi) ∪ (Ico u lo ∪ Ioc hi v) := by
    rintro x ⟨hx, h1, h2⟩
    by_cases hp : x < lo
    · exact Or.inr (Or.inl ⟨h1, hp⟩)
    by_cases hq : hi < x
    · exact Or.inr (Or.inr ⟨hq, h2⟩)
    exact Or.inl ⟨hx, le_of_not_gt hp, le_of_not_gt hq⟩
  have hm := (measure_mono (μ := volume) hcov).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
  rw [hnull, zero_add, Real.volume_Ico, Real.volume_Ioc] at hm
  have := ENNReal.toReal_mono (by finiteness) hm
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal'] at this
  unfold ivm
  rw [max_comm 0, max_comm 0]; exact this

omit H hD hord hp0 in
theorem le_maj {x L R m : ℝ} (hx : x ≤ max 0 L + max 0 R) (q1 : 0 ≤ m) (q2 : L ≤ m)
    (q3 : R ≤ m) (q4 : L + R ≤ m) : x ≤ m := by
  refine hx.trans ?_; simp only [max_def]; split_ifs <;> linarith

omit H hD hord hp0 in
theorem ivm_ge_fill {X : Set ℝ} {u v lo hi : ℝ} (huv : u ≤ v) (hfill : Icc lo hi ⊆ X) :
    (v - u) - max 0 (lo - u) - max 0 (v - hi) ≤ ivm X u v := by
  have h0 := ivm_nonneg X u v
  by_cases hd : max u lo ≤ min v hi
  · have hsub : Icc (max u lo) (min v hi) ⊆ X ∩ Icc u v := fun x hx =>
      ⟨hfill ⟨(le_max_right _ _).trans hx.1, hx.2.trans (min_le_right _ _)⟩,
        (le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
    have := ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) (measure_mono (μ := volume) hsub)
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at this
    unfold ivm
    rcases le_total u lo with q1 | q1 <;> rcases le_total v hi with q2 | q2 <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, q1, q2] at this hd ⊢ <;>
    simp only [max_def] <;> split_ifs <;> linarith
  · push Not at hd
    unfold ivm at h0 ⊢
    rcases le_total u lo with q1 | q1 <;> rcases le_total v hi with q2 | q2 <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, q1, q2] at hd <;>
    simp only [max_def] <;> split_ifs <;> linarith

/-- **Row soundness.** -/
theorem prow_sound (hG : PGlob c) (r : PRow) (hr : c.rowOK r = true) :
    (PCert.isEq r = true → dotw (c.rowVec r) (2 * c.K) (xv M c a τ y) = (c.rowRhs r).ev a τ y) ∧
    dotw (c.rowVec r) (2 * c.K) (xv M c a τ y) ≤ (c.rowRhs r).ev a τ y := by
  have W := H.W
  have pvm : ∀ {i j : ℕ}, i ≤ j → j ≤ c.K → pv c a τ y i ≤ pv c a τ y j :=
    fun h1 h2 => pv_mono hord h1 h2
  have pvn : ∀ {i : ℕ}, i ≤ c.K → 0 ≤ pv c a τ y i := fun h => pv_nonneg H hD hord hp0 h
  have dI : ∀ (kind : Bool) {i j : ℕ}, i ≤ j → j ≤ c.K →
      dotw (c.ivec kind i j) (2 * c.K) (xv M c a τ y) =
        ivm (Xk M kind) (pv c a τ y i) (pv c a τ y j) :=
    fun kind _ _ h1 h2 => dot_ivec H hD hord hp0 kind h1 h2
  have dP := fun (p : Prof) (hp : c.profOK p = true) => dot_prof H hD hord hp0 p hp
  have hvT : pv c a τ y c.iT = τ := by unfold pv; rw [hG.ptT]; simp
  have hvY : c.last = true → pv c a τ y c.iY = y := fun h => by
    unfold pv; rw [(hG.lastY h).2.1]; simp
  have hvSL : c.last = true → pv c a τ y c.iSL = c.d - ((c.n : ℝ) - 1) * a := fun h => by
    unfold pv; rw [(hG.lastY h).2.2.2]; simp
  have evpt : ∀ i, (c.pt i).ev a τ y = pv c a τ y i := fun _ => rfl
  have hCc : PCert.Cc.ev a τ y = 1 - τ := by simp [PCert.Cc]
  have hOne : PCert.One.ev a τ y = 1 := by simp [PCert.One]
  have hcen : ∀ cid : Bool, (if cid then PCert.One else PCert.Cc).ev a τ y =
      if cid then 1 else 1 - τ := fun cid => by cases cid <;> simp [hCc, hOne]
  have hext : ∀ r : ℕ, (PCert.extra r).ev a τ y = ((r : ℝ) - 1) * (y - a) := fun r => by
    simp [PCert.extra]
  have hsh : ∀ ka kt ky : ℕ, (PCert.dshift ka kt ky).ev a τ y = ka * a + kt * τ + ky * y :=
    fun _ _ _ => by simp [PCert.dshift]
  have hO2 : volume {x : ℝ | x - τ ∈ {z | z ∈ M ∧ 1 - τ - z ∈ M}} = 0 := W.shifted_null
  suffices hs : dotw (c.rowVec r) (2 * c.K) (xv M c a τ y) = (c.rowRhs r).ev a τ y ∨
      (PCert.isEq r = false ∧
        dotw (c.rowVec r) (2 * c.K) (xv M c a τ y) ≤ (c.rowRhs r).ev a τ y) by
    rcases hs with h | ⟨h1, h2⟩
    · exact ⟨fun _ => h, h.le⟩
    · refine ⟨?_, h2⟩
      intro h; rw [h1] at h; exact absurd h (by decide)
  cases r with
  | amin =>
    simp only [PCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hvA : pv c a τ y c.iA = a := by unfold pv; rw [hr.2]; simp
    left
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dI false (Nat.zero_le _) hr.1, hp0, hvA]
    exact W.F_small le_rfl
  | alast kind =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨hl, h1, h2⟩ := hr
    left
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dI kind h1 h2, hvY hl, hvSL hl]
    obtain ⟨_, hno⟩ := H.ylast hl
    apply le_antisymm _ (ivm_nonneg _ _ _)
    refine (ivm_mono_set (W.XM kind) _ _).trans (le_of_eq ?_)
    unfold ivm
    have : M ∩ Icc y (c.d - ((c.n : ℝ) - 1) * a) ⊆ {y} := by
      rintro x ⟨hx, h1, h2⟩
      by_contra hne
      exact hno x hx (lt_of_le_of_ne h1 (Ne.symm hne)) h2
    rw [measure_mono_null this Real.volume_singleton]; rfl
  | dens =>
    simp only [PCert.rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨hl, hd⟩, hY⟩ := hr
    right
    refine ⟨rfl, ?_⟩
    simp only [PCert.rowVec, PCert.rowRhs]
    rw [dot_vsmul H hD hord hp0, dI false (Nat.zero_le _) hY, hp0, hvY hl]
    have hF : ivm (Xk M false) 0 y = intervalMass M y := rfl
    rw [hF]
    rcases hd with hd | hd
    · have := H.sparse hd; simp [hd]; push_cast; linarith
    · have := H.dense hd; simp [hd]; push_cast; linarith
  | box kind i =>
    simp only [PCert.rowOK, decide_eq_true_eq] at hr
    right; refine ⟨rfl, ?_⟩
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_sub, evpt]
    rw [dI kind (Nat.le_succ i) hr]
    exact ivm_le_len _ (pvm (Nat.le_succ i) hr)
  | nonneg kind i =>
    simp only [PCert.rowOK, decide_eq_true_eq] at hr
    right; refine ⟨rfl, ?_⟩
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dot_vsmul H hD hord hp0, dI kind (Nat.le_succ i) hr]
    have := ivm_nonneg (Xk M kind) (pv c a τ y i) (pv c a τ y (i + 1))
    push_cast; linarith
  | incl i =>
    simp only [PCert.rowOK, decide_eq_true_eq] at hr
    right; refine ⟨rfl, ?_⟩
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dot_vsub H hD hord hp0, dI true (Nat.le_succ i) hr, dI false (Nat.le_succ i) hr]
    have := ivm_mono_set (W.XM true) (pv c a τ y i) (pv c a τ y (i + 1))
    simp only [Xk, ↓reduceIte, Bool.false_eq_true] at this ⊢; linarith
  | birth i g =>
    simp only [PCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    left
    have hg := leOK_sound hr.2 hD
    simp only [Aff.ev_T, evpt] at hg
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dI true (Nat.le_succ i) hr.1]
    exact W.birth_null hg
  | cond i g =>
    simp only [PCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    left
    have hg := leOK_sound hr.2 hD
    simp only [hCc, evpt] at hg
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_sub, evpt]
    rw [dI false (Nat.le_succ i) hr.1]
    exact W.cond_full hg (pvm (Nat.le_succ i) hr.1)
  | stail i g =>
    simp only [PCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    left
    have hg := leOK_sound hr.2 hD
    simp only [hOne, evpt] at hg
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_sub, evpt]
    rw [dI true (Nat.le_succ i) hr.1]
    exact W.stail_full hg (pvm (Nat.le_succ i) hr.1)
  | shift hid u v i j r s =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, Bool.not_eq_true'] at hr
    obtain ⟨⟨⟨⟨⟨⟨hh, -⟩, huv⟩, hij, hj⟩, hrs, hs⟩, hr1⟩, hs1⟩ := hr
    right; refine ⟨rfl, ?_⟩
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dot_vsub H hD hord hp0, dI u hij hj, dI v hrs hs]
    have e1 : pv c a τ y r = pv c a τ y i + (PCert.per hid).ev a τ y := by
      unfold pv; rw [hr1, Aff.ev_add]
    have e2 : pv c a τ y s = pv c a τ y j + (PCert.per hid).ev a τ y := by
      unfold pv; rw [hs1, Aff.ev_add]
    rw [e1, e2]
    rcases huv with huv | ⟨⟨h1, h2⟩, h3⟩
    · rw [huv]; have := W.shift_le v (hval H hD hord hp0 hid hh).1 (pv c a τ y i) (pv c a τ y j)
      linarith
    · subst h1; rw [h2, h3]
      have hT1 : (PCert.per 1).ev a τ y = τ := by simp [PCert.per]
      rw [hT1]
      have := W.tau_shift_le false (pv c a τ y i) (pv c a τ y j)
      simp only [Xk, Bool.false_eq_true, ↓reduceIte] at this ⊢; linarith
  | refl cid i j r s g =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨hij, hj⟩, hrs, hs⟩, -⟩, hr1⟩, hs1⟩ := hr
    right; refine ⟨rfl, ?_⟩
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_sub, evpt]
    rw [dot_vadd H hD hord hp0, dI cid hij hj, dI false hrs hs]
    have e1 := ev_pt_eq H hD hord hp0 hr1 (a := a) (τ := τ) (y := y)
    have e2 := ev_pt_eq H hD hord hp0 hs1 (a := a) (τ := τ) (y := y)
    simp only [Aff.ev_sub, hcen, evpt] at e1 e2
    rw [e1, e2]
    exact W.refl_le cid (pvm hij hj)
  | sym i j r s g =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨hij, hj⟩, hrs, hs⟩, -⟩, hr1⟩, hs1⟩ := hr
    left
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dot_vadd H hD hord hp0, dot_vsub H hD hord hp0, dot_vsub H hD hord hp0,
      dI false hij hj, dI true hij hj, dI true hrs hs, dI false hrs hs]
    have e1 := ev_pt_eq H hD hord hp0 hr1 (a := a) (τ := τ) (y := y)
    have e2 := ev_pt_eq H hD hord hp0 hs1 (a := a) (τ := τ) (y := y)
    simp only [Aff.ev_sub, hOne, evpt] at e1 e2
    rw [e1, e2]
    have := W.sym_eq (pvm hij hj)
    simp only [Xk, Bool.false_eq_true, ↓reduceIte]
    linarith
  | dil ell kind i j r s =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨hell, hij, hj⟩, hrs, hs⟩, hr1⟩, hs1⟩ := hr
    right; refine ⟨rfl, ?_⟩
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dot_vsub H hD hord hp0, dot_vsmul H hD hord hp0, dI kind hij hj, dI kind hrs hs]
    have e1 := ev_pt_eq H hD hord hp0 hr1 (a := a) (τ := τ) (y := y)
    have e2 := ev_pt_eq H hD hord hp0 hs1 (a := a) (τ := τ) (y := y)
    simp only [Aff.ev_smul, evpt] at e1 e2
    rw [e1, e2]
    have := W.dil_le kind (u := pv c a τ y i) (v := pv c a τ y j) hell
    push_cast at this ⊢; linarith
  | pmono p q g =>
    simp only [PCert.rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    obtain ⟨⟨⟨⟨⟨hp, hq⟩, hpq⟩, hk⟩, -⟩, hg⟩ := hr
    right; refine ⟨rfl, ?_⟩
    have hle := leOK_sound hg hD
    simp only [evpt] at hle
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dot_vsub H hD hord hp0, dP p hp, dP q hq, ← hpq, ← hk]
    have hh : p.hid ≤ 2 := by simp only [PCert.profOK, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.1
    have hv := hval H hD hord hp0 p.hid hh
    have := strip_mono_X H hD hord hp0 p.kind hv.1 hv.2 hle
    linarith
  | plip p q g =>
    simp only [PCert.rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    obtain ⟨⟨⟨⟨⟨hp, hq⟩, hpq⟩, hk⟩, -⟩, hg⟩ := hr
    right; refine ⟨rfl, ?_⟩
    have hle := leOK_sound hg hD
    simp only [evpt] at hle
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_sub, evpt]
    rw [dot_vsub H hD hord hp0, dP p hp, dP q hq, ← hpq, ← hk]
    have hh : p.hid ≤ 2 := by simp only [PCert.profOK, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.1
    have hv := hval H hD hord hp0 p.hid hh
    have := strip_lip_X H hD hord hp0 p.kind hv.1 hv.2 hle
    linarith
  | circle p q z g1 g2 g3 =>
    simp only [PCert.rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true'] at hr
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hq⟩, hz⟩, hpq⟩, hpz⟩, -⟩, hk⟩, hqk⟩, h1⟩, h2⟩, h3⟩ := hr
    right; refine ⟨rfl, ?_⟩
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    simp only [Aff.ev_add, evpt] at e1 e2
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dot_vsub H hD hord hp0, dot_vadd H hD hord hp0, dP p hp, dP q hq, dP z hz, ← hpq, ← hpz,
      ← hk, hqk]
    have hh : p.hid ≤ 2 := by simp only [PCert.profOK, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.1
    have hiK : p.i ≤ c.K := by simp only [PCert.profOK, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.2
    have hqK : q.i ≤ c.K := by simp only [PCert.profOK, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.2
    have hv := hval H hD hord hp0 p.hid hh
    rw [hcen] at e2
    obtain hpk | hpk := Bool.eq_false_or_eq_true p.kind
    · rw [hpk] at e2 h3
      simp only [↓reduceIte] at e2
      have h3' : leOK c.dom Aff.T (c.pt p.i) g3 = true := by
        rcases h3 with h | h
        · exact absurd h (by decide)
        · exact h
      have e3 := leOK_sound h3' hD
      simp only [Aff.ev_T, evpt] at e3
      have := W.C.Q_growth hv.1 hv.2 e3 (pvn hqK) e1 (by linarith)
      simp only [hpk, Xk, Bool.false_eq_true, ↓reduceIte]; linarith
    · rw [hpk] at e2
      simp only [Bool.false_eq_true, ↓reduceIte] at e2
      have := W.C.P_growth hv.1 hv.2 (pvn hiK) (pvn hqK) e1 (by linarith)
      simp only [hpk, Xk, Bool.false_eq_true, ↓reduceIte]; linarith
  | asum u i j v r s L R g1 g2 =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨⟨⟨hij, hj⟩, hrs, hs⟩, hLR, hR⟩, hi1⟩, hr1⟩, h1⟩, h2⟩ := hr
    right; refine ⟨rfl, ?_⟩
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    simp only [Aff.ev_add, evpt] at e1 e2
    have ei : pv c a τ y i = if u then τ else a := by
      unfold pv; rw [hi1]; split_ifs <;> simp
    have er : pv c a τ y r = if v then τ else a := by
      unfold pv; rw [hr1]; split_ifs <;> simp
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dot_vsub H hD hord hp0, dot_vadd H hD hord hp0, dI u hij hj, dI v hrs hs, dI _ hLR hR]
    rw [ei, er] at e1 ⊢
    have hpj := pvm hij hj
    have hps := pvm hrs hs
    rw [ei] at hpj; rw [er] at hps
    have := W.asum_le u v hpj hps e1 e2
    linarith
  | orefl k ell hy cid u v i j L R g1 g2 =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hr
    obtain ⟨⟨⟨⟨⟨hell, hlast⟩, hij, hj⟩, hLR, hR⟩, hcomp⟩, h1, h2⟩ := hr
    right; refine ⟨rfl, ?_⟩
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    have hσ : (k : ℝ) * (if hy then y else a) ∈ M := by
      split_ifs
      · exact W.C.toMon.nsmul_mem H.ymem k
      · exact W.C.toMon.nsmul_mem W.amem k
    have hyev : (if hy then Aff.Y else Aff.A).ev a τ y = if hy then y else a := by
      split_ifs <;> simp
    simp only [Aff.ev_sub, Aff.ev_smul, evpt, hcen, hyev] at e1 e2
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_sub, evpt]
    rw [dot_vadd H hD hord hp0, dot_vsmul H hD hord hp0, dI u hij hj, dI v hLR hR]
    have := W.orefl_le cid u v hcomp hσ (pi := pv c a τ y i) (pj := pv c a τ y j)
      (pvm hLR hR) (ℓ := ell) hell (by push_cast at e1; linarith) (by push_cast at e2; linarith)
    push_cast at this ⊢; linarith
  | dimage r ka kt ky kind L R g1 g2 =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hr
    obtain ⟨⟨⟨⟨⟨⟨⟨hl, hd⟩, hr1⟩, hk⟩, hLR, hR⟩, hY⟩, h1⟩, h2⟩ := hr
    right; refine ⟨rfl, ?_⟩
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    simp only [Aff.ev_add, Aff.ev_smul, Aff.ev_A, Aff.ev_Y, hsh, evpt] at e1 e2
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_sub, Aff.ev_zero]
    rw [dot_vsub H hD hord hp0, dot_vsmul H hD hord hp0, dI false (Nat.zero_le _) hY, dI kind hLR hR,
      hp0, hvY hl]
    have hv := img_vol H hD hord hp0 hd r hr1
    set sh := (PCert.dshift ka kt ky).ev a τ y
    set I := {x : ℝ | x - sh ∈ iterSum r (M ∩ Icc a y)}
    have hIv : volume I = volume (iterSum r (M ∩ Icc a y)) := vol_preimage_sub_const _ _
    have hin := dense_img_in H hD hord hp0 r ka kt ky hr1 kind hk
    have hbox := W.dense_img_sub (y := y) hr1 (shift_mem H hD hord hp0 ka kt ky)
    have hsub : I ⊆ (Xk M kind ∩ Icc (pv c a τ y L) (pv c a τ y R)) ∪
        {x | x - τ ∈ {z | z ∈ M ∧ 1 - τ - z ∈ M}} := by
      intro x hx
      rcases hin hx with h | h
      · obtain ⟨_, b1, b2⟩ := hbox hx
        rw [hsh] at b1 b2
        exact Or.inl ⟨h, by push_cast at e1 b1; linarith, by push_cast at e2 b2; linarith⟩
      · exact Or.inr h
    have hm := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
    rw [hO2, add_zero, hIv] at hm
    have := ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) hm
    have hF : ivm (Xk M false) 0 y = ivm M 0 y := rfl
    rw [hF]
    unfold ivm at this hv ⊢
    push_cast at hv ⊢
    linarith
  | drefl r ka kt ky cid kind L R g1 g2 =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hr
    obtain ⟨⟨⟨⟨⟨⟨hl, hd⟩, hr1⟩, hk⟩, hLR, hR⟩, hY⟩, h1, h2⟩ := hr
    right; refine ⟨rfl, ?_⟩
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    simp only [Aff.ev_sub, Aff.ev_add, Aff.ev_smul, Aff.ev_A, Aff.ev_Y, hsh, hcen, evpt] at e1 e2
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_sub, evpt]
    rw [dot_vadd H hD hord hp0, dot_vsmul H hD hord hp0, dI false (Nat.zero_le _) hY, dI kind hLR hR,
      hp0, hvY hl]
    have hv := img_vol H hD hord hp0 hd r hr1
    set sh := (PCert.dshift ka kt ky).ev a τ y
    set ctr : ℝ := if cid then 1 else 1 - τ
    set I := {x : ℝ | x - sh ∈ iterSum r (M ∩ Icc a y)}
    set I' := {x : ℝ | ctr - x ∈ I}
    have hI'v : volume I' = volume (iterSum r (M ∩ Icc a y)) := by
      rw [vol_reflect_gen]; exact vol_preimage_sub_const _ _
    have hI'm : MeasurableSet (Xk M kind ∩ Icc (pv c a τ y L) (pv c a τ y R)) :=
      (W.Xm kind).inter measurableSet_Icc
    have hbox := W.dense_img_sub (y := y) hr1 (shift_mem H hD hord hp0 ka kt ky)
    have hI'i : I' ⊆ Icc (pv c a τ y L) (pv c a τ y R) := by
      intro x hx
      obtain ⟨_, b1, b2⟩ := hbox hx
      rw [hsh] at b1 b2
      push_cast at e1 e2 b1 b2
      exact ⟨by linarith, by linarith⟩
    have hnull : volume (I' ∩ (Xk M kind ∩ Icc (pv c a τ y L) (pv c a τ y R))) = 0 := by
      cases cid
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hk
        subst hk
        apply measure_mono_null _ W.C.overlap_null
        rintro x ⟨hx1, hx2, -⟩
        exact ⟨hx2, (hbox hx1).1⟩
      · cases kind
        · simp at hk
          have hin := dense_img_in H hD hord hp0 r ka kt ky hr1 true (Or.inr hk)
          apply measure_mono_null (t := {x | 1 - x ∈ {w | w - τ ∈ {z | z ∈ M ∧ 1 - τ - z ∈ M}}})
          · rintro x ⟨hx1, hx2, -⟩
            have hc1 : ctr = 1 := by simp [ctr]
            have hx1' : 1 - x ∈ I := by rw [← hc1]; exact hx1
            rcases hin hx1' with h | h
            · exact absurd (by rw [sub_sub_cancel]; exact hx2) h.2
            · exact h
          · rw [vol_reflect_gen]; exact hO2
        · apply measure_mono_null _ measure_empty
          rintro x ⟨hx1, hx2, -⟩
          have hc1 : ctr = 1 := by simp [ctr]
          have hx1' : 1 - x ∈ I := by rw [← hc1]; exact hx1
          exact hx2.2 (hbox hx1').1
    have hb := hull_bound (I := I') hI'm hI'i inter_subset_right (pvm hLR hR) hnull
    rw [max_self, min_self, hI'v] at hb
    have hF : ivm (Xk M false) 0 y = ivm M 0 y := rfl
    rw [hF]
    unfold ivm at hv ⊢
    push_cast at hv ⊢
    linarith
  | dhull r cid start j maj gd g1 g2 g3 g4 =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨⟨⟨hl, hd⟩, hr1⟩, -⟩, hsj, hj⟩, hY⟩, -⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
    right; refine ⟨rfl, ?_⟩
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    have e3 := leOK_sound h3 hD
    have e4 := leOK_sound h4 hD
    simp only [Aff.ev_sub, Aff.ev_smul, Aff.ev_A, Aff.ev_Y, hcen, evpt] at e1 e2 e3 e4
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_sub]
    rw [dot_vadd H hD hord hp0, dot_vsmul H hD hord hp0, dI false (Nat.zero_le _) hY, dI cid hsj hj,
      hp0, hvY hl]
    have hv := img_vol H hD hord hp0 hd r hr1
    set ctr : ℝ := if cid then 1 else 1 - τ
    set I := iterSum r (M ∩ Icc a y)
    set R' := {x : ℝ | ctr - x ∈ Xk M cid ∩ Icc (pv c a τ y start) (pv c a τ y j)}
    have hR'm : MeasurableSet R' :=
      ((W.Xm cid).inter measurableSet_Icc).preimage (measurable_const.sub measurable_id)
    have hR'v : volume R' = volume (Xk M cid ∩ Icc (pv c a τ y start) (pv c a τ y j)) :=
      vol_reflect_gen _ _
    have hbox := W.dense_img_sub (y := y) hr1 (sh := 0) W.C.zero
    have hIi : I ⊆ Icc (r * a) (r * y) := by
      intro x hx
      have := hbox (show x - 0 ∈ I by rwa [sub_zero])
      exact ⟨by linarith [this.2.1], by linarith [this.2.2]⟩
    have hIM : I ⊆ M := fun x hx => by
      have := hbox (show x - 0 ∈ I by rwa [sub_zero]); exact this.1
    have hR'i : R' ⊆ Icc (ctr - pv c a τ y j) (ctr - pv c a τ y start) := by
      intro x hx; obtain ⟨_, b1, b2⟩ := hx; exact ⟨by linarith, by linarith⟩
    have hnull : volume (I ∩ R') = 0 := by
      cases cid
      · apply measure_mono_null _ W.C.overlap_null
        rintro x ⟨hx1, hx2, -⟩
        exact ⟨hIM hx1, hx2⟩
      · apply measure_mono_null _ measure_empty
        rintro x ⟨hx1, hx2, -⟩
        simp only [Xk, ↓reduceIte] at hx2
        have hc1 : ctr = 1 := by simp [ctr]
        rw [hc1] at hx2
        exact hx2.2 (by rw [sub_sub_cancel]; exact hIM hx1)
    have hb := hull_bound hR'm hIi hR'i (by linarith [pvm hsj hj]) hnull
    rw [vol_reflect_gen] at hb
    have hmax : max (r * y) (ctr - pv c a τ y start) - min (r * a) (ctr - pv c a τ y j) ≤
        maj.ev a τ y := by
      push_cast at e1 e2 e3 e4
      rcases le_total (r * y) (ctr - pv c a τ y start) with q1 | q1 <;>
      rcases le_total (r * a) (ctr - pv c a τ y j) with q2 | q2 <;>
      simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, q1, q2] <;> linarith
    have hF : ivm (Xk M false) 0 y = ivm M 0 y := rfl
    rw [hF]
    unfold ivm at hv ⊢
    push_cast at hv ⊢
    linarith
  | word hid safe ps maj gs gz g1 g2 =>
    simp only [PCert.rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true'] at hr
    obtain ⟨⟨⟨hh, -⟩, hps⟩, hsafe⟩ := hr
    right; refine ⟨rfl, ?_⟩
    have hv := hval H hD hord hp0 hid hh
    set h := (PCert.per hid).ev a τ y
    have hps' : ∀ p ∈ ps, c.profOK p.2 = true ∧ p.2.hid = hid ∧ p.2.kind = false := by
      intro p hp
      have := hps p hp
      try simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    have hK : ∀ p ∈ ps, p.2.i ≤ c.K := fun p hp => by
      have := (hps' p hp).1
      simp only [PCert.profOK, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.2
    have hLn := plist_nonneg H hD hord hp0 ps hK
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_add]
    cases safe with
    | none =>
      have hsafe' : leOK c.dom Aff.zero maj g1 = true ∧
          leOK c.dom (c.wordClock none ps - (PCert.Cc + PCert.per hid)) maj g2 = true := by
        simpa using hsafe
      obtain ⟨h1, h2⟩ := hsafe'
      have e1 := leOK_sound h1 hD
      have e2 := leOK_sound h2 hD
      obtain ⟨hval1, hclk⟩ := word_val H hD hord hp0 hid hh none ps hps' (fun q hq => by cases hq)
      simp only [Aff.ev_sub, Aff.ev_add, Aff.ev_zero, hCc, hclk] at e1 e2
      rw [hval1]
      have := W.C.P_word_budget hv.1 hv.2 _ hLn
      have := max_le_maj e1 (by linarith : (plist c a τ y ps).sum - (1 - τ + h) ≤ maj.ev a τ y)
      simp only [zero_add]; linarith
    | some q =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe
      obtain ⟨⟨⟨⟨⟨⟨hq, hqh⟩, hqk⟩, hgs⟩, hgz⟩, h1⟩, h2⟩ := hsafe
      have es := leOK_sound hgs hD
      have ez := leOK_sound hgz hD
      have e1 := leOK_sound h1 hD
      have e2 := leOK_sound h2 hD
      obtain ⟨hval1, hclk⟩ := word_val H hD hord hp0 hid hh (some q) ps hps'
        (fun q' hq' => by cases hq'; exact ⟨hq, hqh, hqk⟩)
      simp only [Aff.ev_sub, Aff.ev_add, Aff.ev_zero, Aff.ev_T, hOne, hclk, evpt] at e1 e2 es ez
      rw [hval1]
      have := W.C.Q_word_budget hv.1 hv.2 es ez _ hLn
      have := max_le_maj e1 (by linarith :
        pv c a τ y q.i + (plist c a τ y ps).sum - (1 + h) ≤ maj.ev a τ y)
      linarith
  | dom k =>
    simp only [PCert.rowOK, decide_eq_true_eq] at hr
    right; refine ⟨rfl, ?_⟩
    simp only [PCert.rowVec, PCert.rowRhs, dot_vzero H hD hord hp0]
    rw [List.getD_eq_getElem _ _ hr]
    exact hD _ (List.getElem_mem hr)
  | bsum k l u i j v r s L R g1 g2 =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hk, hl⟩, hij, hj⟩, hrs, hs⟩, hLR, hR⟩, hi1⟩, hr1⟩, h1⟩, h2⟩ := hr
    right; refine ⟨rfl, ?_⟩
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    simp only [Aff.ev_add, Aff.ev_smul, Aff.ev_T, evpt] at e1 e2
    have ei : pv c a τ y i = k * τ := by unfold pv; rw [hi1]; simp
    have er : pv c a τ y r = l * τ := by unfold pv; rw [hr1]; simp
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dot_vsub H hD hord hp0, dot_vadd H hD hord hp0, dI u hij hj, dI v hrs hs, dI _ hLR hR,
      ei, er]
    have hstart : ∀ (w : Bool) (m : ℕ), 1 ≤ m → if w then (m : ℝ) * τ - τ ∈ M else (m : ℝ) * τ ∈ M := by
      intro w m hm
      cases w
      · simpa using W.C.toMon.nsmul_mem W.C.τmem m
      · have := W.C.toMon.nsmul_mem W.C.τmem (m - 1)
        simp only [↓reduceIte]
        rw [Nat.cast_sub hm] at this; push_cast at this
        rwa [show ((m : ℝ) - 1) * τ = m * τ - τ by ring] at this
    have hpj := pvm hij hj
    have hps := pvm hrs hs
    rw [ei] at hpj; rw [er] at hps
    have := W.asum_gen u v (hstart u k hk) (hstart v l hl) hpj hps (L := pv c a τ y L)
      (R := pv c a τ y R) (by push_cast at e1; linarith) (by linarith)
    linarith
  | zpre i g =>
    simp only [PCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨hi, hz⟩ := hr
    left
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dI false (Nat.zero_le _) hi, hp0]
    rcases hzp : c.zp with _ | v
    · rw [hzp] at hz; cases hz
    · rw [hzp] at hz
      have e1 := leOK_sound hz hD
      simp only [evpt] at e1
      have h0 := H.zpF v hzp
      exact le_antisymm ((ivm_mono_int _ le_rfl e1).trans h0.le) (ivm_nonneg _ _ _)
  | gsum u ka kt ky i j v ka' kt' ky' r s L R g1 g2 =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hr
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hij, hj⟩, hrs, hs⟩, hLR, hR⟩, hi1⟩, hr1⟩, hu⟩, hv⟩, h1⟩, h2⟩ := hr
    right; refine ⟨rfl, ?_⟩
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    simp only [Aff.ev_add, evpt] at e1 e2
    have anch : ∀ (w : Bool) (ka kt ky : ℕ) (i : ℕ), c.pt i = PCert.dshift ka kt ky →
        (w = false ∨ 1 ≤ kt) → if w then pv c a τ y i - τ ∈ M else pv c a τ y i ∈ M := by
      intro w ka kt ky i hi hw
      have ev : pv c a τ y i = ka * a + kt * τ + ky * y := by unfold pv; rw [hi, hsh]
      cases w
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold pv; rw [hi]
        exact shift_mem H hD hord hp0 ka kt ky
      · rcases hw with hw | hw
        · cases hw
        obtain ⟨k0, rfl⟩ : ∃ k0, kt = k0 + 1 := ⟨kt - 1, by omega⟩
        simp only [↓reduceIte]
        rw [ev, show (ka : ℝ) * a + ((k0 + 1 : ℕ) : ℝ) * τ + ky * y - τ = ka * a + k0 * τ + ky * y by
          push_cast; ring]
        exact W.C.add _ (W.C.add _ (W.C.toMon.nsmul_mem W.amem ka) _
          (W.C.toMon.nsmul_mem W.C.τmem k0)) _ (W.C.toMon.nsmul_mem H.ymem ky)
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dot_vsub H hD hord hp0, dot_vadd H hD hord hp0, dI u hij hj, dI v hrs hs, dI _ hLR hR]
    have := W.asum_gen u v (anch u ka kt ky i hi1 hu) (anch v ka' kt' ky' r hr1 hv)
      (pvm hij hj) (pvm hrs hs) e1 e2
    linarith
  | dfill r mode i j maj g0 g1 g2 g3 g4 =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hd⟩, hr2⟩, hm⟩, hij, hj⟩, hY⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hr
    right; refine ⟨rfl, ?_⟩
    have e0 := leOK_sound h0 hD
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    have e3 := leOK_sound h3 hD
    have e4 := leOK_sound h4 hD
    have hde := H.denseS hd
    have hiv : intervalMass M y = ivm M a y := by
      have : intervalMass M y = ivm M 0 y := rfl
      rw [this, ivm_M0y H hD hord hp0]
    rw [hiv] at hde
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
    have hbox := W.dense_box H.ymem H.ay hde n
    have hcast : ((n + 2 : ℕ) : ℚ) - 1 = (n : ℚ) + 1 := by push_cast; ring
    simp only [PCert.fillLo, PCert.fillHi, hcast, ↓reduceIte, Aff.ev_add, Aff.ev_sub, Aff.ev_smul,
      Aff.ev_A, Aff.ev_Y, Aff.ev_zero, evpt] at e0 e1 e2 e3 e4
    push_cast at e0
    have hpij := pvm hij hj
    interval_cases mode
    · simp only [↓reduceIte] at e2 e3 e4
      simp only [Aff.ev_sub, Aff.ev_add, Aff.ev_smul, Aff.ev_A, Aff.ev_Y, hCc, hOne] at e2 e3 e4
      push_cast at e2 e3 e4
      simp only [PCert.rowVec, PCert.rowRhs, ↓reduceIte, Aff.ev_sub, evpt]
      rw [dot_vsmul H hD hord hp0, dI false hij hj]
      have hf := ivm_ge_fill (X := Xk M false) hpij (lo := (n + 1) * a + y)
        (hi := a + (n + 1) * y) hbox
      have := le_maj (x := (pv c a τ y j - pv c a τ y i) - ivm (Xk M false) (pv c a τ y i)
        (pv c a τ y j)) (L := (n + 1) * a + y - pv c a τ y i) (R := pv c a τ y j - (a + (n + 1) * y))
        (by linarith) e1 (by linarith) (by linarith) (by linarith)
      push_cast; linarith
    · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hCc] at e2 e3 e4
      simp only [Aff.ev_sub, Aff.ev_add, Aff.ev_smul, Aff.ev_A, Aff.ev_Y, hCc, hOne] at e2 e3 e4
      push_cast at e2 e3 e4
      simp only [PCert.rowVec, PCert.rowRhs, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
        show decide ((1 : ℕ) = 2) = false by decide]
      rw [dI false hij hj]
      have hnull : volume (Xk M false ∩ Icc (1 - τ - (a + (n + 1) * y))
          (1 - τ - ((n + 1) * a + y))) = 0 := by
        apply measure_mono_null _ W.C.overlap_null
        rintro x ⟨hx, b1, b2⟩
        exact ⟨hx, hbox ⟨by linarith, by linarith⟩⟩
      have := ivm_le_outside (u := pv c a τ y i) (v := pv c a τ y j) hnull
      exact le_maj this e1 (by linarith) (by linarith) (by linarith)
    · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hOne] at e2 e3 e4
      simp only [Aff.ev_sub, Aff.ev_add, Aff.ev_smul, Aff.ev_A, Aff.ev_Y, hCc, hOne] at e2 e3 e4
      push_cast at e2 e3 e4
      simp only [PCert.rowVec, PCert.rowRhs, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
        decide_true]
      rw [dI true hij hj]
      have hnull : volume (Xk M true ∩ Icc (1 - (a + (n + 1) * y)) (1 - ((n + 1) * a + y))) = 0 := by
        apply measure_mono_null _ measure_empty
        rintro x ⟨hx, b1, b2⟩
        simp only [Xk, ↓reduceIte] at hx
        exact hx.2 (hbox ⟨by linarith, by linarith⟩)
      have := ivm_le_outside (u := pv c a τ y i) (v := pv c a τ y j) hnull
      exact le_maj this e1 (by linarith) (by linarith) (by linarith)
  | dcond r maj g1 g2 =>
    simp only [PCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨hl, hd⟩, hr2⟩, hY⟩, h1⟩, h2⟩ := hr
    right; refine ⟨rfl, ?_⟩
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    have hde := H.denseS hd
    have hiv : intervalMass M y = ivm M a y := by
      have : intervalMass M y = ivm M 0 y := rfl
      rw [this, ivm_M0y H hD hord hp0]
    rw [hiv] at hde
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
    have hc := W.dense_cond H.ymem H.ay hde n
    simp only [PCert.failAff, PCert.succAff, Aff.ev_add, Aff.ev_sub, Aff.ev_smul, Aff.ev_A,
      Aff.ev_Y, Aff.ev_T, Aff.ev_const] at e1 e2
    push_cast at e1 e2
    simp only [PCert.rowVec, PCert.rowRhs]
    rw [dI false (Nat.zero_le _) hY, hp0, hvY hl]
    have hF : ivm (Xk M false) 0 y = ivm M 0 y := rfl
    rw [hF, ivm_M0y H hD hord hp0]
    refine hc.trans (max_le ?_ ?_) <;> linarith
  | awin i j g1 g2 =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨hw, hij, hj⟩, h1⟩, h2⟩ := hr
    left
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    simp only [Aff.ev_sub, Aff.ev_const, Aff.ev_A, evpt] at e1 e2
    push_cast at e1 e2
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dI false hij hj]
    have : Xk M false ∩ Icc (pv c a τ y i) (pv c a τ y j) = ∅ := by
      ext x; simp only [Xk, Bool.false_eq_true, ↓reduceIte, mem_inter_iff, mem_Icc,
        mem_empty_iff_false, iff_false, not_and]
      intro hx b1 b2
      exact H.winF hw x hx (by linarith) (by linarith)
    unfold ivm; rw [this, measure_empty]; rfl
  | third =>
    simp only [PCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨hl, h3⟩, hd⟩, hY⟩ := hr
    right; refine ⟨rfl, ?_⟩
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_sub, Aff.ev_Y, Aff.ev_A]
    rw [dot_vsmul H hD hord hp0, dI false (Nat.zero_le _) hY, hp0, hvY hl]
    have := H.thirdF h3
    have e : intervalMass M y = ivm (Xk M false) 0 y := rfl
    push_cast; linarith
  | zint i j q g1 g2 =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨hij, hj⟩, hq⟩, h1⟩, h2⟩ := hr
    left
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    simp only [evpt] at e1 e2
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dI false hij hj]
    rw [List.getD_eq_getElem _ _ hq] at e1 e2
    have h0 := H.zintF _ (List.getElem_mem hq)
    exact le_antisymm ((ivm_mono_int _ e1 e2).trans h0.le) (ivm_nonneg _ _ _)
  | pres u v i j L R g1 g2 =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true'] at hr
    obtain ⟨⟨⟨⟨⟨⟨hij, hj⟩, hLR, hR⟩, huv⟩, hps⟩, h1⟩, h2⟩ := hr
    right; refine ⟨rfl, ?_⟩
    rcases hpc : c.pres with _ | ⟨pa, pb⟩
    · rw [hpc] at hps; cases hps
    obtain ⟨x, hx, hx1, hx2⟩ := H.presF _ hpc
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    simp only [PCert.presHi, PCert.presLo, hpc, Aff.ev_sub, hOne, evpt] at e1 e2
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_sub, evpt]
    rw [dot_vadd H hD hord hp0, dI u hLR hR, dI v hij hj]
    have hcomp : (if true then ((v && !u) || (!v && u)) else (!v && !u)) = true := by
      simp only [↓reduceIte]
      rcases huv with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [h3, h4]
    have := W.orefl_le true v u hcomp hx (pi := pv c a τ y i) (pj := pv c a τ y j)
      (pvm hLR hR) (ℓ := 1) le_rfl (by simp only [↓reduceIte]; push_cast; linarith)
      (by simp only [↓reduceIte]; push_cast; linarith)
    push_cast at this; linarith
  | apush k ell kind i j L R g1 g2 =>
    simp only [PCert.rowOK, PCert.ivOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hr
    obtain ⟨⟨⟨⟨⟨hell, hij, hj⟩, hLR, hR⟩, hkp⟩, h1⟩, h2⟩ := hr
    right; refine ⟨rfl, ?_⟩
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    simp only [Aff.ev_add, Aff.ev_smul, evpt] at e1 e2
    simp only [PCert.rowVec, PCert.rowRhs, Aff.ev_zero]
    rw [dot_vsub H hD hord hp0, dot_vsmul H hD hord hp0, dI kind hij hj, dI kind hLR hR]
    -- the translation `σ = k x`
    obtain ⟨σ, hσ, hσ1, hσ2⟩ : ∃ σ ∈ M, (k : ℝ) * c.presLo.ev a τ y ≤ σ ∧
        σ ≤ (k : ℝ) * c.presHi.ev a τ y := by
      rcases hkp with hk0 | hps
      · refine ⟨0, W.C.zero, ?_, ?_⟩ <;> simp [hk0]
      · rcases hpc : c.pres with _ | ⟨pa, pb⟩
        · rw [hpc] at hps; cases hps
        obtain ⟨x, hx, hx1, hx2⟩ := H.presF _ hpc
        refine ⟨k * x, W.C.toMon.nsmul_mem hx k, ?_, ?_⟩
        · simp only [PCert.presLo, hpc]
          exact mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg k)
        · simp only [PCert.presHi, hpc]
          exact mul_le_mul_of_nonneg_left hx2 (Nat.cast_nonneg k)
    push_cast at e1 e2
    have := W.apush_le kind hσ (u := pv c a τ y i) (v := pv c a τ y j) (L := pv c a τ y L)
      (R := pv c a τ y R) hell (by linarith) (by linarith)
    push_cast; linarith


end

theorem prhsSum_ev (c : PCert) (a t y : ℝ) :
    ∀ L : List (ℚ × PRow), (c.rhsSum L).ev a t y = (L.map (fun p => (p.1 : ℝ) * (c.rowRhs p.2).ev a t y)).sum
  | [] => by simp [PCert.rhsSum]
  | (w, r) :: rest => by simp [PCert.rhsSum, prhsSum_ev c a t y rest]

theorem pdot_vecSum (c : PCert) (N : ℕ) (X : ℕ → ℝ) :
    ∀ L : List (ℚ × PRow), dotw (c.vecSum L) N X = (L.map (fun p => (p.1 : ℝ) * dotw (c.rowVec p.2) N X)).sum
  | [] => by simp [PCert.vecSum, dotw]
  | (w, r) :: rest => by
    have ih := pdot_vecSum c N X rest
    have : c.vecSum ((w, r) :: rest) = fun x => w * c.rowVec r x + c.vecSum rest x := rfl
    rw [this, dotw_add, dotw_smul, ih]
    simp

/-- **Soundness of the physical-ledger checker.** -/
theorem PCert.sound {M : Set ℝ} {τ a y : ℝ} (c : PCert) (hok : c.ok = true)
    (H : PFacts M τ a y c) (hD : domHolds c.dom a τ y) :
    intervalMass M c.d + intervalMass (Jset M) c.d ≤ c.bound := by
  simp only [PCert.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, hp0⟩, hordl⟩, hord⟩, hiT⟩, hptT⟩, hiD⟩, hptD⟩, hd0⟩,
    hdh⟩, hlast⟩, hrows⟩, hvec⟩, hrhs⟩ := hok
  have hordR : ∀ i < c.K, pv c a τ y i ≤ pv c a τ y (i + 1) := by
    intro i hi
    exact leOK_sound (hord i (List.mem_range.mpr hi)) hD
  have hp0R : pv c a τ y 0 = 0 := by unfold pv; rw [hp0]; simp
  have hG : PGlob c := ⟨hptT, fun h => by
    rcases hlast with h' | ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩
    · rw [h] at h'; cases h'
    · exact ⟨h1, h2, h3, h4⟩⟩
  -- the score
  have hD' : pv c a τ y c.iD = c.d := by unfold pv; rw [hptD]; simp
  have hscore : dotw c.target (2 * c.K) (xv M c a τ y) =
      intervalMass M c.d + intervalMass (Jset M) c.d := by
    unfold PCert.target
    rw [dot_vadd H hD hordR hp0R, dot_ivec H hD hordR hp0R false (Nat.zero_le _) hiD,
      dot_ivec H hD hordR hp0R true (Nat.zero_le _) hiD, hp0R, hD']
    rfl
  have hvecR : dotw c.target (2 * c.K) (xv M c a τ y) ≤
      dotw (c.vecSum c.rows) (2 * c.K) (xv M c a τ y) := by
    unfold dotw
    rw [two_mul, Finset.sum_range_add, Finset.sum_range_add, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hp,hq⟩ := hvec i (List.mem_range.mpr (Finset.mem_range.mp hi))
    have hp' : 0 ≤ ((c.vecSum c.rows i : ℚ) : ℝ) - (c.target i : ℝ) := by exact_mod_cast hp
    have hq' : 0 ≤ ((c.vecSum c.rows i : ℚ) : ℝ) - (c.target i : ℝ) +
        (((c.vecSum c.rows (c.K+i) : ℚ) : ℝ) - (c.target (c.K+i) : ℝ)) := by exact_mod_cast hq
    have hj : 0 ≤ xv M c a τ y (c.K+i) := by
      simp only [xv, Nat.not_lt.mpr (Nat.le_add_right c.K i), if_false]
      exact ivm_nonneg _ _ _
    have hsub : xv M c a τ y (c.K+i) ≤ xv M c a τ y i := by
      simp [xv, Finset.mem_range.mp hi]
      exact ivm_mono_set (Jset_subset H.W.C.toMon) _ _
    linarith only [mul_nonneg hp' (sub_nonneg.mpr hsub), mul_nonneg hq' hj]
  rw [pdot_vecSum] at hvecR
  have hrhsR := prhsSum_ev c a τ y c.rows
  rw [hrhs, Aff.ev_const] at hrhsR
  rw [← hscore, hrhsR]
  refine hvecR.trans ?_
  apply List.sum_le_sum
  intro p hp
  obtain ⟨hw, hr⟩ := hrows p hp
  have hs := prow_sound H hD hordR hp0R hG p.2 hr
  rcases hw with heq | hpos
  · rw [hs.1 heq]
  · exact mul_le_mul_of_nonneg_left hs.2 (by exact_mod_cast hpos.le)

end Leanify.ScalarR4
end
end

section
-- from `Leanify.ScalarR4.RemBranch`
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set

namespace Leanify.ScalarR4
open Erdos361.W0Contract

theorem pall_ok_append {l1 l2 : List PCert} (h1 : ∀ c ∈ l1, c.ok = true)
    (h2 : ∀ c ∈ l2, c.ok = true) : ∀ c ∈ l1 ++ l2, c.ok = true := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  exacts [h1 c h, h2 c h]

/-- Planar physical certificates: cut `D`, bound `≤ B`, no last source, no density, `y`-free. -/
def pcertsDB2 (D B : ℚ) (l : List PCert) : Bool :=
  l.all (fun c => c.d == D && decide (c.bound ≤ B) && !c.last && c.density == 0 &&
    c.dom.all (fun g => g.cy == 0) && c.zp.isNone && c.zints.isEmpty && c.pres.isNone &&
    !c.win && c.third == 0)

/-- Last-source certificates of one box and density. -/
def pcertsDB3 (D B : ℚ) (n den : ℕ) (l : List PCert) : Bool :=
  l.all (fun c => c.d == D && decide (c.bound ≤ B) && c.last && c.n == n && c.density == den &&
    c.zp.isNone && c.zints.isEmpty && c.pres.isNone && !c.win && c.third == 0)

/-- The 3-D box: the diagonal polygon plus `τ ≤ y ≤ d - (n-1)a`. -/
def box3 (b : WCert) : List Aff :=
  b.dom ++ [⟨0, 0, -1, 1⟩, ⟨b.d, -((b.n : ℚ) - 1), 0, -1⟩]

theorem ev_cy0 {g : Aff} (h : g.cy = 0) (a t y y' : ℝ) : g.ev a t y = g.ev a t y' := by
  simp [Aff.ev, h]

theorem WCert.dom_cy (c : WCert) : ∀ g ∈ c.dom, g.cy = 0 := by
  intro g hg
  simp only [WCert.dom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg
  · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Aff.A, Aff.T, Aff.const]
  · split_ifs at hg <;> simp at hg <;> subst hg <;> simp [Aff.A, Aff.T, Aff.const]

theorem domHolds_y {D : List Aff} (hcy : ∀ g ∈ D, g.cy = 0) {a t y y' : ℝ}
    (h : domHolds D a t y) : domHolds D a t y' := fun g hg => by
  rw [ev_cy0 (hcy g hg) a t y' y]; exact h g hg

theorem CTree.sound_mem (doms : List (List Aff)) {a t y : ℝ} (cell : List Aff) (T : CTree)
    (h : T.ok doms cell = true) (hc : domHolds cell a t y) : ∃ D ∈ doms, domHolds D a t y := by
  obtain ⟨k, hk, hD⟩ := CTree.sound doms cell T h hc
  exact ⟨_, List.getElem_mem hk, hD⟩

/-- A box pays the bound `B` at the cut `D`. -/
def BoxPays (D B : ℚ) (b : WCert) : Prop :=
  ∀ (M : Set ℝ) (τ a : ℝ), WCtx M τ a → domHolds b.dom a τ 0 →
    intervalMass M D + intervalMass (Jset M) D ≤ B

/-- A covered family of last-source certificates for one density. -/
theorem last_family {D B : ℚ} {n den : ℕ} {l : List PCert} (hok : ∀ c ∈ l, c.ok = true)
    (hdb : pcertsDB3 D B n den l = true) {T : CTree} {cell : List Aff}
    (hT : T.ok (l.map PCert.dom) cell = true) {M : Set ℝ} {τ a y : ℝ} (W : WCtx M τ a)
    (hy : y ∈ M) (hay : a ≤ y) (hySL : y ≤ D - ((n : ℝ) - 1) * a)
    (hno : ∀ m ∈ M, y < m → m ≤ D - ((n : ℝ) - 1) * a → False)
    (hsp : den = 1 → 2 * intervalMass M y ≤ y - a) (hde : den = 2 → y - a < 2 * intervalMass M y)
    (hcell : domHolds cell a τ y) : intervalMass M D + intervalMass (Jset M) D ≤ B := by
  obtain ⟨Dm, hDm, hDh⟩ := CTree.sound_mem _ cell T hT hcell
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hDm
  simp only [pcertsDB3, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true'] at hdb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hb⟩, hl⟩, hn⟩, hden⟩, hzp⟩, hzi⟩, hpr⟩, hwin⟩, hth⟩ := hdb c hc
  have hdR : ((c.d : ℚ) : ℝ) = (D : ℝ) := by rw [hd]
  have hs := PCert.sound c (hok c hc) (M := M) (τ := τ) (a := a) (y := y)
    ⟨W, hy, hay, (fun _ => by rw [hdR, hn]; exact ⟨hySL, hno⟩),
      (fun h => hsp (by rw [← hden, h])), (fun h => (hde (by rw [← hden, h])).le),
      (fun v h => by rw [Option.isNone_iff_eq_none.mp hzp] at h; cases h),
      (fun q h => by rw [List.isEmpty_iff.mp hzi] at h; cases h),
      (fun p h => by rw [Option.isNone_iff_eq_none.mp hpr] at h; cases h),
      (fun h => hde (by rw [← hden, h])),
      (fun h => by rw [h] at hwin; cases hwin), (fun h => by omega)⟩ hDh
  rw [hdR] at hs
  exact hs.trans (by exact_mod_cast hb)

/-- **A box is paid by its two density covers.** -/
theorem box_pays {D B : ℚ} (b : WCert) (hbd : b.d = D) (hbm : b.m = b.n)
    {ls ld : List PCert} (hs : ∀ c ∈ ls, c.ok = true) (hsdb : pcertsDB3 D B b.n 1 ls = true)
    {Ts : CTree} (hTs : Ts.ok (ls.map PCert.dom) (box3 b) = true)
    (hd : ∀ c ∈ ld, c.ok = true) (hddb : pcertsDB3 D B b.n 2 ld = true)
    {Td : CTree} (hTd : Td.ok (ld.map PCert.dom) (box3 b) = true) : BoxPays D B b := by
  intro M τ a W hbox
  have hn : 1 ≤ b.n := by
    by_contra h; push Not at h
    have h0 : b.n = 0 := by omega
    -- the polygon forces `a ≤ d/n`; with `n = 0` the form reads `0 - a ≥ 0`
    have := hbox _ (List.mem_append_left _ (by simp : Aff.const (b.d / b.n) - Aff.A ∈ [Aff.A - Aff.const b.alo, Aff.const b.ahi - Aff.A, Aff.T - Aff.const b.tlo,
      Aff.const b.thi - Aff.T, Aff.T - Aff.A,
      Aff.A - Aff.const (b.d / (b.n + 1)), Aff.const (b.d / b.n) - Aff.A,
      (b.m : ℚ) • Aff.A + Aff.T - Aff.const b.d, Aff.const b.d - ((b.m : ℚ) - 1) • Aff.A - Aff.T]))
    simp [h0] at this
    linarith [W.apos]
  have hDF := domFacts b hn hbox
  have hmhi := hDF.mhi
  rw [hbm] at hmhi
  set SL : ℝ := b.d - ((b.n : ℝ) - 1) * a with hSL
  have hτSL : τ ≤ SL := hmhi
  set S := M ∩ Icc a SL
  have hSne : S.Nonempty := ⟨τ, W.C.τmem, hDF.aτ, hτSL⟩
  have hSb : BddAbove S := ⟨SL, fun x hx => hx.2.2⟩
  have hScl : IsClosed S := W.C.closed.inter isClosed_Icc
  set y := sSup S
  have hyS : y ∈ S := hScl.csSup_mem hSne hSb
  have hτy : τ ≤ y := le_csSup hSb ⟨W.C.τmem, hDF.aτ, hτSL⟩
  have hno : ∀ m ∈ M, y < m → m ≤ SL → False := by
    intro m hm hym hmSL
    have := le_csSup hSb ⟨hm, by linarith [hyS.2.1], hmSL⟩
    linarith
  have hcell : domHolds (box3 b) a τ y := by
    intro g hg
    simp only [box3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | rfl | rfl
    · rw [ev_cy0 (WCert.dom_cy b g hg) a τ y 0]; exact hbox g hg
    · simp [Aff.ev]; linarith
    · simp [Aff.ev]; linarith [hyS.2.2]
  have hbdR : ((b.d : ℚ) : ℝ) = (D : ℝ) := by rw [hbd]
  have hySL' : y ≤ (D : ℝ) - ((b.n : ℝ) - 1) * a := by rw [← hbdR]; exact hyS.2.2
  have hno' : ∀ m ∈ M, y < m → m ≤ (D : ℝ) - ((b.n : ℝ) - 1) * a → False := by
    rw [← hbdR]; exact hno
  by_cases hsp : 2 * intervalMass M y ≤ y - a
  · exact last_family hs hsdb hTs W hyS.1 hyS.2.1 hySL' hno' (fun _ => hsp) (fun h => by cases h)
      hcell
  · push Not at hsp
    exact last_family hd hddb hTd W hyS.1 hyS.2.1 hySL' hno' (fun h => by cases h)
      (fun _ => hsp) hcell

/-- **A mixed planar branch.** -/
theorem mixed_branch {D B : ℚ} {words : List WCert} {joints : List PCert} {boxes : List WCert}
    (hw : ∀ c ∈ words, c.ok = true) (hwdb : certsDB D B words = true)
    (hj : ∀ c ∈ joints, c.ok = true) (hjdb : pcertsDB2 D B joints = true)
    (hb : ∀ b ∈ boxes, BoxPays D B b)
    {T : CTree} {region : List Aff}
    (hT : T.ok (words.map WCert.dom ++ joints.map PCert.dom ++ boxes.map WCert.dom) region = true)
    {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a) (haτ : a ≤ τ) (hreg : domHolds region a τ 0) :
    intervalMass M D + intervalMass (Jset M) D ≤ B := by
  obtain ⟨Dm, hDm, hDh⟩ := CTree.sound_mem _ region T hT hreg
  rcases List.mem_append.mp hDm with hDm | hDm
  · rcases List.mem_append.mp hDm with hDm | hDm
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hDm
      have hs := WCert.sound W c (hw c hc) hDh
      simp only [certsDB, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwdb
      obtain ⟨hd, hbd⟩ := hwdb c hc
      have hdR : ((c.d : ℚ) : ℝ) = (D : ℝ) := by rw [hd]
      rw [hdR] at hs
      exact hs.trans (by exact_mod_cast hbd)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hDm
      simp only [pcertsDB2, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.not_eq_true'] at hjdb
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hbd⟩, hl⟩, hden⟩, hcy⟩, hzp⟩, hzi⟩, hpr⟩, hwin⟩, hth⟩ := hjdb c hc
      have hcy' : ∀ g ∈ c.dom, g.cy = 0 := fun g hg => by
        have := hcy g hg; simpa using this
      have hs := PCert.sound c (hj c hc) (M := M) (τ := τ) (a := a) (y := τ)
        ⟨W, W.C.τmem, haτ, (fun h => by rw [hl] at h; cases h),
          (fun h => by rw [hden] at h; cases h), (fun h => by rw [hden] at h; cases h),
          (fun v h => by rw [Option.isNone_iff_eq_none.mp hzp] at h; cases h),
          (fun q h => by rw [List.isEmpty_iff.mp hzi] at h; cases h),
          (fun p h => by rw [Option.isNone_iff_eq_none.mp hpr] at h; cases h),
          (fun h => by rw [hden] at h; cases h),
          (fun h => by rw [h] at hwin; cases hwin), (fun h => by omega)⟩
        (domHolds_y hcy' hDh)
      have hdR : ((c.d : ℚ) : ℝ) = (D : ℝ) := by rw [hd]
      rw [hdR] at hs
      exact hs.trans (by exact_mod_cast hbd)
  · obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hDm
    exact hb b hbm M τ a W hDh

end Leanify.ScalarR4
end
end
