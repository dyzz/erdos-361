module
public import Leanify.ScalarR4.WordCheck

@[expose] public section


/-!
# ScalarR4 · WordSound: soundness of the word-certificate checker

`WCert.sound`: if `c.ok = true` and `(a, τ)` lies in the certificate polygon, where `a` is the
least positive generator of a canonical source with root `τ`, then `F(d) + T(d) ≤ c.bound`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace Leanify.ScalarR4
open Erdos361.W0Contract

section
variable {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a) (c : WCert)
include W

/-- Interval mass between two cuts. -/
theorem mass_diff {X : Set ℝ} (hX : MeasurableSet X) {lo hi : ℝ} (hlo : 0 ≤ lo) (h : lo ≤ hi) :
    intervalMass X hi - intervalMass X lo = (volume (X ∩ Icc lo hi)).toReal := by
  have hs := split_mass (X := X ∩ Ici 0) (hX.inter measurableSet_Ici) (fun x hx => hx.2)
    (h := hi - lo) (by linarith) hi
  have e1 : ∀ s, intervalMass (X ∩ Ici 0) s = intervalMass X s := by
    intro s; unfold intervalMass; congr 2; ext x
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.1⟩, h2⟩⟩
  rw [e1, e1, show hi - (hi - lo) = lo by ring] at hs
  have e2 : strip (X ∩ Ici 0) (hi - lo) hi = (volume (X ∩ Icc lo hi)).toReal := by
    unfold strip
    rw [show hi - (hi - lo) = lo by ring]
    have : X ∩ Icc lo hi =ᵐ[volume] (X ∩ Ici 0) ∩ Ioc lo hi := by
      have h1 : X ∩ Icc lo hi = (X ∩ Ici 0) ∩ Icc lo hi := by
        ext x; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, le_trans hlo h2.1⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      rw [h1]
      exact ae_eq_set_inter (Filter.Eventually.of_forall fun _ => Iff.rfl) Ioc_ae_eq_Icc.symm
    rw [measure_congr this]
  linarith

theorem WCtx.strip_J_le_T (s : ℝ) : strip (Jset M) a s ≤ intervalMass (Jset M) s := by
  unfold strip intervalMass
  exact ENNReal.toReal_mono (vol_inter_Icc_ne_top _ _)
    (measure_mono (fun x ⟨hx, _, h2⟩ => ⟨hx, W.J0 x hx, h2⟩))

/-- Real facts from the polygon. -/
structure DomFacts (c : WCert) (a τ : ℝ) : Prop where
  alo : (c.alo : ℝ) ≤ a
  ahi : a ≤ c.ahi
  tlo : (c.tlo : ℝ) ≤ τ
  thi : τ ≤ c.thi
  aτ : a ≤ τ
  nlo : (c.d : ℝ) - c.n * a ≤ a
  nhi : (c.n : ℝ) * a ≤ c.d
  mlo : (c.d : ℝ) - c.m * a ≤ τ
  mhi : τ ≤ (c.d : ℝ) - ((c.m : ℝ) - 1) * a

omit W in
theorem domFacts {a τ : ℝ} (hn : 1 ≤ c.n) (hD : domHolds c.dom a τ 0) : DomFacts c a τ := by
  have hm : ∀ g ∈ ([Aff.A - Aff.const c.alo, Aff.const c.ahi - Aff.A, Aff.T - Aff.const c.tlo,
      Aff.const c.thi - Aff.T, Aff.T - Aff.A,
      Aff.A - Aff.const (c.d / (c.n + 1)), Aff.const (c.d / c.n) - Aff.A,
      (c.m : ℚ) • Aff.A + Aff.T - Aff.const c.d, Aff.const c.d - ((c.m : ℚ) - 1) • Aff.A - Aff.T] :
      List Aff), 0 ≤ g.ev a τ 0 := fun g hg => hD g (List.mem_append_left _ hg)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Aff.ev_sub, Aff.ev_add, Aff.ev_smul, Aff.ev_A, Aff.ev_T, Aff.ev_const] at hm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hm
  have hnR : (0 : ℝ) < c.n := by exact_mod_cast hn
  push_cast at h6 h7 h8 h9
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, by linarith,
    by linarith⟩
  · have : (c.d : ℝ) / (c.n + 1) ≤ a := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  · have : a ≤ (c.d : ℝ) / c.n := by linarith
    rw [le_div_iff₀ hnR] at this; linarith

/-! ### Word lists -/

omit W in
/-- The clock list of a word. -/
def wlist (counts : List ℕ) (d a : ℝ) : ℕ → List ℝ
  | 0 => []
  | k + 1 => wlist counts d a k ++ List.replicate (counts.getD k 0) (d - k * a)

omit W in
theorem wlist_sum (counts : List ℕ) (a t : ℝ) :
    ∀ k, (wlist counts c.d a k).sum = (c.clock counts k).ev a t 0
  | 0 => by simp [wlist, WCert.clock]
  | k + 1 => by
    simp only [wlist, WCert.clock_succ, List.sum_append, List.sum_replicate, nsmul_eq_mul,
      Aff.ev_add, Aff.ev_smul, wlist_sum counts a t k, WCert.tm, Aff.ev_sub, Aff.ev_const,
      Aff.ev_A]
    push_cast; ring

omit W in
theorem wlist_map (counts : List ℕ) (f : ℝ → ℝ) (d a : ℝ) :
    ∀ k, ((wlist counts d a k).map f).sum =
      ∑ x ∈ Finset.range k, ((counts.getD x 0 : ℕ) : ℝ) * f (d - x * a)
  | 0 => by simp [wlist]
  | k + 1 => by
    simp only [wlist, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, wlist_map counts f d a k, Finset.sum_range_succ]

omit W in
theorem wlist_nonneg (counts : List ℕ) {d a : ℝ} (k : ℕ) (h : ∀ x < k, 0 ≤ d - x * a) :
    ∀ s ∈ wlist counts d a k, 0 ≤ s := by
  induction k with
  | zero => simp [wlist]
  | succ k ih =>
    intro s hs
    simp only [wlist, List.mem_append, List.mem_replicate] at hs
    rcases hs with hs | ⟨-, rfl⟩
    · exact ih (fun x hx => h x (by omega)) s hs
    · exact h k (by omega)

end

/-! ### Row soundness -/

theorem mono_or_lip (G : ℝ → ℝ) (hmono : ∀ {u v : ℝ}, u ≤ v → G u ≤ G v)
    (hlip : ∀ {u v : ℝ}, u ≤ v → G v ≤ G u + (v - u)) (u v : ℝ) :
    G u ≤ G v + max 0 (u - v) := by
  rcases le_total u v with h | h
  · have := hmono h; have := le_max_left 0 (u - v); linarith
  · have := hlip h; have := le_max_right 0 (u - v); linarith

theorem max_le_maj {e m : ℝ} (h0 : 0 ≤ m) (h1 : e ≤ m) : max 0 e ≤ m := max_le h0 h1



section Rows
variable {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a) (c : WCert)
  (hn : 1 ≤ c.n) (hm : 1 ≤ c.m) (hmn : c.m ≤ c.n) (hdh : (c.d : ℝ) ≤ 1 / 2)
  (hDF : DomFacts c a τ) (hD : domHolds c.dom a τ 0)
include W hn hm hmn hdh hDF hD

local notation "X" => Xw M a c.d c.n
local notation "NN" => c.n + c.m
local notation "FF" => intervalMass M
local notation "TT" => intervalMass (Jset M)

theorem tm_ev (i : ℕ) (y : ℝ) : (c.tm i).ev a τ y = c.d - i * a := by
  simp [WCert.tm]

theorem t_ge_a {i : ℕ} (hi : i < c.n) : a ≤ (c.d : ℝ) - i * a := by
  have : (i : ℝ) ≤ c.n - 1 := by
    have : i + 1 ≤ c.n := hi
    have : ((i + 1 : ℕ) : ℝ) ≤ c.n := by exact_mod_cast this
    push_cast at this; linarith
  nlinarith [hDF.nhi, W.apos]

theorem t_ge_τ {i : ℕ} (hi : i < c.m) : τ ≤ (c.d : ℝ) - i * a := by
  have : (i : ℝ) ≤ c.m - 1 := by
    have : i + 1 ≤ c.m := hi
    have : ((i + 1 : ℕ) : ℝ) ≤ c.m := by exact_mod_cast this
    push_cast at this; linarith
  nlinarith [hDF.mhi, W.apos]

theorem t_le_τ {i : ℕ} (hi : c.m ≤ i) : (c.d : ℝ) - i * a ≤ τ := by
  have : (c.m : ℝ) ≤ i := by exact_mod_cast hi
  nlinarith [hDF.mlo, W.apos]

theorem t_nonneg {i : ℕ} (hi : i ≤ c.n) : 0 ≤ (c.d : ℝ) - i * a := by
  have : (i : ℝ) ≤ c.n := by exact_mod_cast hi
  nlinarith [hDF.nhi, W.apos]

theorem t_le_d (i : ℕ) : (c.d : ℝ) - i * a ≤ c.d := by
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith [W.apos]

theorem t_anti {i j : ℕ} (h : i ≤ j) : (c.d : ℝ) - j * a ≤ c.d - i * a := by
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  nlinarith [W.apos]

theorem X_p {x : ℕ} (hx : x < c.n) : X x = strip M a (c.d - x * a) := by
  simp [Xw, hx]

theorem X_q (i : ℕ) : X (c.n + i) = strip (Jset M) a (c.d - i * a) := by
  simp [Xw]

theorem FF_tn : FF (c.d - c.n * a) = 0 := W.F_small hDF.nlo
theorem TT_tm {i : ℕ} (hi : c.m ≤ i) : TT (c.d - i * a) = 0 :=
  W.T_small (t_le_τ W c hn hm hmn hdh hDF hD hi)

theorem dot_P {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ c.n) :
    dotw (WCert.vrng lo hi) NN X = FF (c.d - lo * a) - FF (c.d - hi * a) := by
  rw [dotw_rng (by omega)]
  rw [Finset.sum_congr rfl (fun x hx => X_p W c hn hm hmn hdh hDF hD
    (lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 h2))]
  exact tele' W.F_split _ h1

theorem dot_Q {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ c.m) :
    dotw (WCert.vrng (c.n + lo) (c.n + hi)) NN X = TT (c.d - lo * a) - TT (c.d - hi * a) := by
  rw [dotw_rng (by omega)]
  have : ∑ x ∈ Finset.Ico (c.n + lo) (c.n + hi), X x =
      ∑ i ∈ Finset.Ico lo hi, X (c.n + i) := by
    rw [show c.n + lo = lo + c.n by ring, show c.n + hi = hi + c.n by ring,
      ← Finset.sum_Ico_add']
    exact Finset.sum_congr rfl (fun i _ => by rw [add_comm])
  rw [this, Finset.sum_congr rfl (fun i _ => X_q W c hn hm hmn hdh hDF hD i)]
  exact tele' W.T_split _ h1

/-- The score is the sum of all variables. -/
theorem score_eq : ∑ x ∈ Finset.range NN, X x = FF c.d + TT c.d := by
  rw [Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range c.n, X x = FF c.d := by
    rw [Finset.range_eq_Ico]
    rw [Finset.sum_congr rfl (fun x hx => X_p W c hn hm hmn hdh hDF hD (Finset.mem_Ico.mp hx).2)]
    rw [tele' W.F_split _ (Nat.zero_le c.n), FF_tn W c hn hm hmn hdh hDF hD]
    simp
  have h2 : ∑ x ∈ Finset.range c.m, X (c.n + x) = TT c.d := by
    rw [Finset.range_eq_Ico]
    rw [Finset.sum_congr rfl (fun i _ => X_q W c hn hm hmn hdh hDF hD i)]
    rw [tele' W.T_split _ (Nat.zero_le c.m), TT_tm W c hn hm hmn hdh hDF hD le_rfl]
    simp
  rw [h1, h2]

/-- Source values are interval masses. -/
theorem src_val (s : Src) (hs : c.srcOK s = true) :
    dotw (c.srcVec s) NN X =
      (volume ((if s.q then Jset M else M) ∩
        Icc ((c.srcLo s).ev a τ 0) ((c.srcHi s).ev a τ 0))).toReal ∧
      0 ≤ (c.srcLo s).ev a τ 0 ∧ (c.srcLo s).ev a τ 0 ≤ (c.srcHi s).ev a τ 0 := by
  simp only [WCert.srcOK, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨hij, hjl⟩ := hs
  have hhi : (c.srcHi s).ev a τ 0 = c.d - s.i * a := tm_ev W c hn hm hmn hdh hDF hD s.i 0
  cases hq : s.q
  · -- ordinary
    have hlen : c.len s.q = c.n := by simp [WCert.len, hq]
    have hoff : c.off s.q = 0 := by simp [WCert.off, hq]
    rw [hlen] at hjl
    have hval : dotw (c.srcVec s) NN X = FF (c.d - s.i * a) - FF (c.d - s.j * a) := by
      unfold WCert.srcVec; rw [hoff, zero_add, zero_add]
      exact dot_P W c hn hm hmn hdh hDF hD hij.le hjl
    by_cases hj : s.j = c.n
    · have hlo : (c.srcLo s).ev a τ 0 = a := by
        unfold WCert.srcLo; rw [hlen, ite_eq_left hj, hq]; simp
      have hti := t_ge_a W c hn hm hmn hdh hDF hD (i := s.i) (by omega)
      have hmd := mass_diff W W.Mm W.apos.le hti
      rw [W.F_small le_rfl] at hmd
      rw [hval, hlo, hhi, ite_eq_right (by simp), hj, FF_tn W c hn hm hmn hdh hDF hD]
      exact ⟨by linarith, W.apos.le, hti⟩
    · have hlo : (c.srcLo s).ev a τ 0 = c.d - s.j * a := by
        simp [WCert.srcLo, hlen, hj, WCert.tm]
      have h0 := t_nonneg W c hn hm hmn hdh hDF hD hjl
      have hle := t_anti W c hn hm hmn hdh hDF hD hij.le
      rw [hval, hlo, hhi, ite_eq_right (by simp)]
      exact ⟨mass_diff W W.Mm h0 hle, h0, hle⟩
  · have hlen : c.len s.q = c.m := by simp [WCert.len, hq]
    have hoff : c.off s.q = c.n := by simp [WCert.off, hq]
    rw [hlen] at hjl
    have hval : dotw (c.srcVec s) NN X = TT (c.d - s.i * a) - TT (c.d - s.j * a) := by
      unfold WCert.srcVec; rw [hoff]
      exact dot_Q W c hn hm hmn hdh hDF hD hij.le hjl
    by_cases hj : s.j = c.m
    · have hlo : (c.srcLo s).ev a τ 0 = τ := by
        unfold WCert.srcLo; rw [hlen, ite_eq_left hj, hq]; simp
      have hti := t_ge_τ W c hn hm hmn hdh hDF hD (i := s.i) (by omega)
      have hmd := mass_diff W W.Jm W.C.τpos.le hti
      rw [W.T_small le_rfl] at hmd
      rw [hval, hlo, hhi, ite_eq_left rfl, hj, TT_tm W c hn hm hmn hdh hDF hD le_rfl]
      exact ⟨by linarith, W.C.τpos.le, hti⟩
    · have hlo : (c.srcLo s).ev a τ 0 = c.d - s.j * a := by
        simp [WCert.srcLo, hlen, hj, WCert.tm]
      have h0 := t_nonneg W c hn hm hmn hdh hDF hD (i := s.j) (by omega)
      have hle := t_anti W c hn hm hmn hdh hDF hD hij.le
      rw [hval, hlo, hhi, ite_eq_left rfl]
      exact ⟨mass_diff W W.Jm h0 hle, h0, hle⟩

theorem dot_pword (counts : List ℕ) :
    dotw (c.pword counts) NN X =
      ((wlist counts c.d a c.n).map (strip M a)).sum := by
  rw [wlist_map]
  unfold dotw WCert.pword
  rw [Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range c.m) (fun x _ => by simp)]
  rw [add_zero]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hx' := Finset.mem_range.mp hx
  rw [ite_eq_left hx', X_p W c hn hm hmn hdh hDF hD hx']
  push_cast; ring

theorem X_nonneg (x : ℕ) : 0 ≤ X x := by
  unfold Xw; split_ifs <;> exact strip_nonneg _

theorem X_le_a (x : ℕ) : X x ≤ a := by
  unfold Xw; split_ifs
  · exact W.C.P_le_h W.amem W.apos _
  · exact W.C.Q_le_h W.amem W.apos _


/-- Prefix values `G(t_i)` with `G = F` or `T`. -/
theorem dot_prefix (q : Bool) {i : ℕ} (hi : i < c.len q) :
    dotw (c.srcVec ⟨q, i, c.len q⟩) NN X =
      intervalMass (if q then Jset M else M) (c.d - i * a) := by
  unfold WCert.srcVec
  cases q
  · simp only [WCert.off, WCert.len, Bool.false_eq_true, ite_false, zero_add] at hi ⊢
    rw [dot_P W c hn hm hmn hdh hDF hD hi.le le_rfl, FF_tn W c hn hm hmn hdh hDF hD, sub_zero]
  · simp only [WCert.off, WCert.len, ite_true] at hi ⊢
    rw [dot_Q W c hn hm hmn hdh hDF hD hi.le le_rfl, TT_tm W c hn hm hmn hdh hDF hD le_rfl,
      sub_zero]

theorem recv_sound (s r : Src) (ell k eta : ℕ) (cond : Bool) (maj : Aff) (g1 g2 g3 g4 : Dual)
    (hr : c.rowOK (.recv s r ell k eta cond maj g1 g2 g3 g4) = true) :
    dotw (c.rowVec (.recv s r ell k eta cond maj g1 g2 g3 g4)) NN X ≤ maj.ev a τ 0 := by
  simp only [WCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨hs, hr'⟩, hell⟩, heta⟩, hcond⟩, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ := hr
  have e1 := leOK_sound h1 hD
  have e2 := leOK_sound h2 hD
  have e3 := leOK_sound h3 hD
  have e4 := leOK_sound h4 hD
  have hcen : (WCert.recvCenter cond).ev a τ 0 = (if cond then 1 - τ else 1) := by
    cases cond <;> simp [WCert.recvCenter]
  have hsh : (WCert.recvShift k eta).ev a τ 0 = k * a + eta * τ := by simp [WCert.recvShift]
  simp only [Aff.ev_sub, Aff.ev_add, Aff.ev_smul, hcen, hsh] at e1 e2 e3 e4
  push_cast at e1 e2 e3 e4
  obtain ⟨vs, hs0, hsle⟩ := src_val W c hn hm hmn hdh hDF hD s hs
  obtain ⟨vr, hr0, hrle⟩ := src_val W c hn hm hmn hdh hDF hD r hr'
  have hvec : c.rowVec (.recv s r ell k eta cond maj g1 g2 g3 g4) =
      fun x => (ell : ℚ) * c.srcVec s x + c.srcVec r x := rfl
  rw [hvec, dotw_add, dotw_smul, vs, vr]
  push_cast
  have hkey : max (ell * (c.srcHi s).ev a τ 0 + (k * a + eta * τ))
      ((if cond then 1 - τ else 1) - (c.srcLo r).ev a τ 0) -
      min (ell * (c.srcLo s).ev a τ 0 + (k * a + eta * τ))
      ((if cond then 1 - τ else 1) - (c.srcHi r).ev a τ 0) ≤ maj.ev a τ 0 := by
    generalize (c.srcHi s).ev a τ 0 = hs_ at e1 e2 e3 e4 ⊢
    generalize (c.srcLo s).ev a τ 0 = ls_ at e1 e2 e3 e4 ⊢
    generalize (c.srcHi r).ev a τ 0 = hr_ at e1 e2 e3 e4 ⊢
    generalize (c.srcLo r).ev a τ 0 = lr_ at e1 e2 e3 e4 ⊢
    generalize (if cond then 1 - τ else 1 : ℝ) = H at e1 e2 e3 e4 ⊢
    generalize maj.ev a τ 0 = mj at e1 e2 e3 e4 ⊢
    rcases le_total (ell * hs_ + (k * a + eta * τ)) (H - lr_) with q1 | q1 <;>
    rcases le_total (ell * ls_ + (k * a + eta * τ)) (H - hr_) with q2 | q2 <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, q1, q2] <;> linarith
  refine le_trans ?_ hkey
  have hXsm : MeasurableSet (if s.q then Jset M else M) := by split_ifs; exacts [W.Jm, W.Mm]
  have hXrm : MeasurableSet (if r.q then Jset M else M) := by split_ifs; exacts [W.Jm, W.Mm]
  have hXsM : (if s.q then Jset M else M) ⊆ M := by
    split_ifs; exacts [Jset_subset W.C.toMon, subset_rfl]
  have hXrM : (if r.q then Jset M else M) ⊆ M := by
    split_ifs; exacts [Jset_subset W.C.toMon, subset_rfl]
  have hXsadd : ∀ u ∈ (if s.q then Jset M else M), ∀ v ∈ (if s.q then Jset M else M),
      u + v ∈ (if s.q then Jset M else M) := by
    split_ifs
    · exact fun u hu v hv => Jset_add W.C.toMon hu hv.1
    · exact fun u hu v hv => W.C.add u hu v hv
  have hσM : (k : ℝ) * a + eta * τ ∈ M := by
    have hk := W.C.toMon.nsmul_mem W.amem k
    have he := W.C.toMon.nsmul_mem W.C.τmem eta
    exact W.C.add _ hk _ he
  have hbound := receiver_bound
    (S := (if s.q then Jset M else M) ∩ Icc ((c.srcLo s).ev a τ 0) ((c.srcHi s).ev a τ 0))
    (R := (if r.q then Jset M else M) ∩ Icc ((c.srcLo r).ev a τ 0) ((c.srcHi r).ev a τ 0))
    (hXsm.inter measurableSet_Icc) (hXrm.inter measurableSet_Icc) inter_subset_right
    inter_subset_right hrle (σ := (k : ℝ) * a + eta * τ) (h := if cond then 1 - τ else 1) hell (by
      intro K hKc hKS hK0
      obtain ⟨n', rfl⟩ : ∃ n', ell = n' + 1 := ⟨ell - 1, by omega⟩
      have hit := iterSum_subset hXsadd hKS n'
      have himg : ∀ x, x - ((k : ℝ) * a + eta * τ) ∈ iterSum (n' + 1) K →
          x ∈ M ∧ (s.q = true → x ∈ Jset M) := by
        intro x hx
        have hy := (hit hx).1
        have hxe : x = (x - ((k : ℝ) * a + eta * τ)) + ((k : ℝ) * a + eta * τ) := by ring
        refine ⟨by rw [hxe]; exact W.C.add _ (hXsM hy) _ hσM, fun hq => ?_⟩
        rw [hxe]
        have : x - ((k : ℝ) * a + eta * τ) ∈ Jset M := by rw [ite_eq_left hq] at hy; exact hy
        exact Jset_add W.C.toMon this hσM
      cases cond
      · simp only [Bool.false_eq_true, ite_false] at hcond ⊢
        have hcases : (r.q = true ∨ s.q = true) ∨ eta = 1 := by
          simpa [Bool.or_eq_true, decide_eq_true_eq] using hcond
        rcases hcases with (hrq | hsq) | heta1
        · apply measure_mono_null _ measure_empty
          rintro x ⟨hx1, hx2, -⟩
          have hJ : 1 - x ∈ Jset M := by rw [ite_eq_left hrq] at hx2; exact hx2
          exact hJ.2 (by rw [show 1 - (1 - x) = x by ring]; exact (himg x hx1).1)
        · apply measure_mono_null _ measure_empty
          rintro x ⟨hx1, hx2, -⟩
          exact ((himg x hx1).2 hsq).2 (hXrM hx2)
        · apply measure_mono_null (t := {x | x - τ ∈ {y | y ∈ M ∧ 1 - τ - y ∈ M}})
          · rintro x ⟨hx1, hx2, -⟩
            have h1x : 1 - x ∈ M := hXrM hx2
            have hy := (hit hx1).1
            refine ⟨?_, by rw [show 1 - τ - (x - τ) = 1 - x by ring]; exact h1x⟩
            have : x - τ = (x - ((k : ℝ) * a + eta * τ)) + k * a := by rw [heta1]; push_cast; ring
            rw [this]; exact W.C.add _ (hXsM hy) _ (W.C.toMon.nsmul_mem W.amem k)
          · rw [vol_preimage_sub_const]; exact W.C.overlap_null
      · simp only [ite_true] at hcond ⊢
        have hrq : r.q = false := by simpa using hcond
        apply measure_mono_null _ W.C.overlap_null
        rintro x ⟨hx1, hx2, -⟩
        have : 1 - τ - x ∈ M := by rw [hrq] at hx2; simpa using hx2
        exact ⟨(himg x hx1).1, this⟩)
  push_cast at hbound
  linarith

theorem word_vals (counts : List ℕ) :
    0 ≤ (wlist counts c.d a c.n).sum ∧
    (wlist counts c.d a c.n).sum = (c.clock counts c.n).ev a τ 0 ∧
    ∀ s ∈ wlist counts c.d a c.n, 0 ≤ s :=
  ⟨List.sum_nonneg (wlist_nonneg counts c.n (fun x hx => t_nonneg W c hn hm hmn hdh hDF hD hx.le)),
   wlist_sum c counts a τ c.n,
   wlist_nonneg counts c.n (fun x hx => t_nonneg W c hn hm hmn hdh hDF hD hx.le)⟩

theorem ccut_ev : WCert.ccut.ev a τ 0 = 1 - τ + a := by simp [WCert.ccut]; ring
theorem rcut_ev : WCert.rcut.ev a τ 0 = 1 + a := by simp [WCert.rcut]

/-- **Row soundness.** -/
theorem row_sound (r : WRow) (hr : c.rowOK r = true) :
    dotw (c.rowVec r) NN X ≤ (c.rowRhs r).ev a τ 0 := by
  have hP : ∀ {u v : ℝ}, u ≤ v → strip M a u ≤ strip M a v := fun h => W.C.P_mono W.amem W.apos h
  have hQ : ∀ {u v : ℝ}, u ≤ v → strip (Jset M) a u ≤ strip (Jset M) a v :=
    fun h => W.C.Q_mono W.amem W.apos h
  cases r with
  | nonneg i =>
    simp only [WCert.rowOK, decide_eq_true_eq] at hr
    simp only [WCert.rowVec, WCert.rowRhs, dotw_neg, dotw_ind hr, Aff.ev_zero]
    linarith [X_nonneg W c hn hm hmn hdh hDF hD i]
  | box i =>
    simp only [WCert.rowOK, decide_eq_true_eq] at hr
    simp only [WCert.rowVec, WCert.rowRhs, dotw_ind hr, Aff.ev_A]
    exact X_le_a W c hn hm hmn hdh hDF hD i
  | pmono i =>
    simp only [WCert.rowOK, decide_eq_true_eq] at hr
    simp only [WCert.rowVec, WCert.rowRhs, dotw_sub, dotw_ind (show i + 1 < NN by omega),
      dotw_ind (show i < NN by omega), Aff.ev_zero,
      X_p W c hn hm hmn hdh hDF hD hr, X_p W c hn hm hmn hdh hDF hD (show i < c.n by omega)]
    have := hP (t_anti W c hn hm hmn hdh hDF hD (Nat.le_succ i))
    push_cast at this ⊢; linarith
  | qmono i =>
    simp only [WCert.rowOK, decide_eq_true_eq] at hr
    simp only [WCert.rowVec, WCert.rowRhs]
    rw [show c.n + i + 1 = c.n + (i + 1) by ring]
    simp only [dotw_sub, dotw_ind (show c.n + (i + 1) < NN by omega),
      dotw_ind (show c.n + i < NN by omega), Aff.ev_zero, X_q W c hn hm hmn hdh hDF hD]
    have := hQ (t_anti W c hn hm hmn hdh hDF hD (Nat.le_succ i))
    push_cast at this ⊢; linarith
  | plast =>
    simp only [WCert.rowVec, WCert.rowRhs, dotw_ind (show c.n - 1 < NN by omega),
      X_p W c hn hm hmn hdh hDF hD (show c.n - 1 < c.n by omega), Aff.ev_sub, Aff.ev_const,
      Aff.ev_smul, Aff.ev_A]
    have h1 := t_ge_a W c hn hm hmn hdh hDF hD (show c.n - 1 < c.n by omega)
    have := W.P_last h1
    rw [Nat.cast_sub hn] at this ⊢
    push_cast at this ⊢; linarith
  | qlast =>
    simp only [WCert.rowVec, WCert.rowRhs]
    rw [show c.n + c.m - 1 = c.n + (c.m - 1) by omega]
    simp only [dotw_ind (show c.n + (c.m - 1) < NN by omega), X_q W c hn hm hmn hdh hDF hD,
      Aff.ev_sub, Aff.ev_T, tm_ev W c hn hm hmn hdh hDF hD]
    exact W.Q_last (t_ge_τ W c hn hm hmn hdh hDF hD (show c.m - 1 < c.m by omega))
  | incl i =>
    simp only [WCert.rowOK, decide_eq_true_eq] at hr
    simp only [WCert.rowVec, WCert.rowRhs, dotw_sub, dotw_ind (show c.n + i < NN by omega),
      dotw_ind (show i < NN by omega), Aff.ev_zero, X_q W c hn hm hmn hdh hDF hD,
      X_p W c hn hm hmn hdh hDF hD (show i < c.n by omega)]
    have : strip (Jset M) a (c.d - i * a) ≤ strip M a (c.d - i * a) :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        (measure_mono inter_subset_right))
        (measure_mono (inter_subset_inter_left _ (Jset_subset W.C.toMon)))
    linarith
  | dom k =>
    simp only [WCert.rowOK, decide_eq_true_eq] at hr
    simp only [WCert.rowVec, WCert.rowRhs, dotw_zero]
    rw [List.getD_eq_getElem _ _ hr]
    exact hD _ (List.getElem_mem hr)
  | pss i j maj g1 g2 =>
    simp only [WCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨hji, hin⟩, h1⟩, h2⟩ := hr
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    simp only [Aff.ev_zero, Aff.ev_add, Aff.ev_sub, Aff.ev_T, tm_ev W c hn hm hmn hdh hDF hD] at e1 e2
    have hFi : dotw (WCert.vrng i c.n) NN X = FF (c.d - i * a) := by
      rw [dot_P W c hn hm hmn hdh hDF hD hin.le le_rfl, FF_tn W c hn hm hmn hdh hDF hD, sub_zero]
    have hti := t_nonneg W c hn hm hmn hdh hDF hD hin.le
    have hshift := W.F_le_T_shift hti
    have hml := mono_or_lip TT (fun h => intervalMass_mono _ h) (fun h => intervalMass_lip _ h)
      (τ + (c.d - i * a)) (c.d - j * a)
    have hmx := max_le_maj e1 (by linarith : τ + (c.d - i * a) - (c.d - j * a) ≤ maj.ev a τ 0)
    simp only [WCert.rowVec, WCert.rowRhs]
    by_cases hj : j < c.m
    · simp only [hj, ite_true, dotw_sub, hFi]
      rw [dot_Q W c hn hm hmn hdh hDF hD hj.le le_rfl, TT_tm W c hn hm hmn hdh hDF hD le_rfl]
      linarith
    · simp only [hj, ite_false, dotw_sub, hFi, dotw_zero]
      have := TT_tm W c hn hm hmn hdh hDF hD (show c.m ≤ j by omega)
      linarith
  | ssk i k maj g1 g2 =>
    simp only [WCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨hk1, hki⟩, hin⟩, h1⟩, h2⟩ := hr
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    simp only [Aff.ev_zero, Aff.ev_add, Aff.ev_sub, Aff.ev_T, tm_ev W c hn hm hmn hdh hDF hD] at e1 e2
    have hsh := W.C.P_le_Q_shift W.amem W.apos (c.d - i * a)
    have hml := mono_or_lip (strip (Jset M) a) (fun h => hQ h)
      (fun h => W.C.Q_lip W.amem W.apos h) (τ + (c.d - i * a)) (c.d - (i - k : ℕ) * a)
    have hmx := max_le_maj e1 (by linarith :
      τ + (c.d - i * a) - (c.d - (i - k : ℕ) * a) ≤ maj.ev a τ 0)
    simp only [WCert.rowVec, WCert.rowRhs]
    by_cases hj : i - k < c.m
    · simp only [hj, ite_true, dotw_sub, dotw_ind (show i < NN by omega),
        dotw_ind (show c.n + (i - k) < NN by omega), X_q W c hn hm hmn hdh hDF hD,
        X_p W c hn hm hmn hdh hDF hD hin]
      linarith
    · simp only [hj, ite_false, dotw_sub, dotw_ind (show i < NN by omega), dotw_zero,
        X_p W c hn hm hmn hdh hDF hD hin]
      have h0 := W.strip_J_le_T (c.d - (i - k : ℕ) * a)
      have := TT_tm W c hn hm hmn hdh hDF hD (show c.m ≤ i - k by omega)
      linarith
  | dil q ell i j maj g1 g2 =>
    simp only [WCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨hell, hi⟩, hj⟩, h1⟩, h2⟩ := hr
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    simp only [Aff.ev_zero, Aff.ev_smul, Aff.ev_sub, tm_ev W c hn hm hmn hdh hDF hD] at e1 e2
    push_cast at e2
    simp only [WCert.rowVec, WCert.rowRhs, dotw_sub, dotw_smul,
      dot_prefix W c hn hm hmn hdh hDF hD q hi, dot_prefix W c hn hm hmn hdh hDF hD q hj]
    have hlen : ∀ x, x < c.len q → x ≤ c.n := by
      intro x hx; unfold WCert.len at hx; split_ifs at hx <;> omega
    have hti := t_nonneg W c hn hm hmn hdh hDF hD (hlen i hi)
    have hd := W.dil q hti hell
    set G := intervalMass (if q then Jset M else M)
    have hml := mono_or_lip G (fun h => intervalMass_mono _ h) (fun h => intervalMass_lip _ h)
      (ell * (c.d - i * a)) (c.d - j * a)
    have hmx := max_le_maj e1 (by linarith :
      ell * (c.d - i * a) - (c.d - j * a) ≤ maj.ev a τ 0)
    push_cast
    linarith
  | recv s r ell k eta cond maj g1 g2 g3 g4 =>
    exact recv_sound W c hn hm hmn hdh hDF hD s r ell k eta cond maj g1 g2 g3 g4 hr
  | P counts g =>
    simp only [WCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    have e1 := leOK_sound hr.2 hD
    obtain ⟨_, hsum, hnn⟩ := word_vals W c hn hm hmn hdh hDF hD counts
    rw [ccut_ev W c hn hm hmn hdh hDF hD, ← hsum] at e1
    simp only [WCert.rowVec, WCert.rowRhs, dot_pword W c hn hm hmn hdh hDF hD, Aff.ev_A]
    have := W.C.P_word_budget W.amem W.apos _ hnn
    have : max 0 ((wlist counts c.d a c.n).sum - (1 - τ + a)) = 0 := max_eq_left (by linarith)
    linarith
  | overP counts maj g1 g2 =>
    simp only [WCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    have e1 := leOK_sound hr.1.2 hD
    have e2 := leOK_sound hr.2 hD
    obtain ⟨_, hsum, hnn⟩ := word_vals W c hn hm hmn hdh hDF hD counts
    simp only [Aff.ev_zero, Aff.ev_sub, ccut_ev W c hn hm hmn hdh hDF hD, ← hsum] at e1 e2
    simp only [WCert.rowVec, WCert.rowRhs, dot_pword W c hn hm hmn hdh hDF hD, Aff.ev_A,
      Aff.ev_add]
    have := W.C.P_word_budget W.amem W.apos _ hnn
    have := max_le_maj e1 e2
    linarith
  | overQ src counts maj g1 g2 =>
    simp only [WCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨hsrc, -⟩, h1⟩, h2⟩ := hr
    have e1 := leOK_sound h1 hD
    have e2 := leOK_sound h2 hD
    obtain ⟨_, hsum, hnn⟩ := word_vals W c hn hm hmn hdh hDF hD counts
    simp only [Aff.ev_zero, Aff.ev_sub, Aff.ev_add, rcut_ev W c hn hm hmn hdh hDF hD, ← hsum,
      tm_ev W c hn hm hmn hdh hDF hD] at e1 e2
    simp only [WCert.rowVec, WCert.rowRhs, dotw_add, dot_pword W c hn hm hmn hdh hDF hD, Aff.ev_A,
      Aff.ev_add, dotw_ind (show c.n + src < NN by omega), X_q W c hn hm hmn hdh hDF hD]
    have hτs := t_ge_τ W c hn hm hmn hdh hDF hD hsrc
    have hsd := t_le_d W c hn hm hmn hdh hDF hD src
    have := W.C.Q_word_budget W.amem W.apos hτs (by linarith [W.apos]) _ hnn
    have := max_le_maj e1 (by linarith :
      c.d - src * a + (wlist counts c.d a c.n).sum - (1 + a) ≤ maj.ev a τ 0)
    linarith
  | Q src counts g =>
    simp only [WCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨hsrc, _⟩, h1⟩ := hr
    have e1 := leOK_sound h1 hD
    obtain ⟨_, hsum, hnn⟩ := word_vals W c hn hm hmn hdh hDF hD counts
    simp only [Aff.ev_add, rcut_ev W c hn hm hmn hdh hDF hD, ← hsum,
      tm_ev W c hn hm hmn hdh hDF hD] at e1
    simp only [WCert.rowVec, WCert.rowRhs, dotw_add, dot_pword W c hn hm hmn hdh hDF hD, Aff.ev_A,
      dotw_ind (show c.n + src < NN by omega), X_q W c hn hm hmn hdh hDF hD]
    have hτs := t_ge_τ W c hn hm hmn hdh hDF hD hsrc
    have hsd := t_le_d W c hn hm hmn hdh hDF hD src
    have := W.C.Q_word_budget W.amem W.apos hτs (by linarith [W.apos]) _ hnn
    have : max 0 (c.d - src * a + (wlist counts c.d a c.n).sum - (1 + a)) = 0 :=
      max_eq_left (by linarith)
    linarith

end Rows


/-- Summation by parts for nested decreasing strip masses. -/
theorem WCert.pass_sound (a b : ℕ → ℚ) (P Q : ℕ → ℝ)
    (hp : ∀ i, P (i+1) ≤ P i) (hq : ∀ i, Q (i+1) ≤ Q i)
    (hle : ∀ i, Q i ≤ P i) (k : ℕ) {u v : ℚ}
    (h : WCert.pass a b k = some (u,v)) :
    0 ≤ (u : ℝ) ∧ 0 ≤ (v : ℝ) ∧
    (u : ℝ)*P k + (v : ℝ)*Q k ≤
    ∑ i ∈ Finset.range k, ((a i : ℝ)*P i + (b i : ℝ)*Q i) := by
  induction k generalizing u v with
  | zero =>
    simp [WCert.pass] at h
    obtain ⟨rfl,rfl⟩ := h; simp
  | succ k ih =>
    cases he : WCert.pass a b k with
    | none => simp [WCert.pass,he] at h
    | some p =>
      obtain ⟨x,y⟩ := p
      obtain ⟨_,_,hi⟩ := ih he
      simp only [WCert.pass,he,Option.bind_eq_bind,Option.bind] at h
      split at h
      · contradiction
      · rename_i hg
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have hu : (0 : ℝ) ≤ ((x + a k + min (y + b k) 0 : ℚ) : ℝ) := by exact_mod_cast (not_lt.mp hg)
        have hv : (0 : ℝ) ≤ ((y + b k - min (y + b k) 0 : ℚ) : ℝ) := by
          exact_mod_cast sub_nonneg.mpr (min_le_left _ _)
        refine ⟨hu,hv,?_⟩
        rw [Finset.sum_range_succ]
        have hs := mul_le_mul_of_nonneg_left (hp k) hu
        have ht := mul_le_mul_of_nonneg_left (hq k) hv
        have hneg : ((min (y+b k) 0 : ℚ) : ℝ) ≤ 0 := by exact_mod_cast min_le_right _ _
        have hm := mul_le_mul_of_nonpos_left (hle k) hneg
        simp only [Rat.cast_add,Rat.cast_sub] at hs ht ⊢
        linarith only [hs,ht,hm,hi]

theorem WCert.dominate {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a) (c : WCert) (hmn : c.m ≤ c.n)
    (h : (WCert.pass c.excessP c.excessJ c.n).isSome = true) :
    (∑ x ∈ Finset.range (c.n + c.m), Xw M a c.d c.n x) ≤
      dotw (c.vecSum c.rows) (c.n + c.m) (Xw M a c.d c.n) := by
  let P := fun i : ℕ => strip M a (c.d - i * a)
  let Q := fun i : ℕ => strip (Jset M) a (c.d - i * a)
  have ha : ∀ i : ℕ, (c.d : ℝ) - (i+1 : ℕ) * a ≤ c.d - i * a := by
    intro i; push_cast; linarith [W.apos]
  have hp : ∀ i, P (i+1) ≤ P i := fun i => W.C.P_mono W.amem W.apos (ha i)
  have hq : ∀ i, Q (i+1) ≤ Q i := fun i => W.C.Q_mono W.amem W.apos (ha i)
  have hle : ∀ i, Q i ≤ P i := fun i =>
    ENNReal.toReal_mono (ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)) (measure_mono (inter_subset_inter_left _ (Jset_subset W.C.toMon)))
  obtain ⟨⟨u,v⟩,he⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨hu,hv,hs⟩ := WCert.pass_sound _ _ _ _ hp hq hle _ he
  have h0 := le_trans (add_nonneg (mul_nonneg hu (show 0 ≤ P c.n from strip_nonneg _))
    (mul_nonneg hv (show 0 ≤ Q c.n from strip_nonneg _))) hs
  rw [Finset.sum_add_distrib] at h0
  have hJ : (∑ i ∈ Finset.range c.n, (c.excessJ i : ℝ)*Q i) =
      ∑ i ∈ Finset.range c.m, (c.excessJ i : ℝ)*Q i := by
    symm
    apply Finset.sum_subset (Finset.range_mono hmn)
    intro i _ hi
    simp only [Finset.mem_range] at hi
    simp [WCert.excessJ, hi]
  rw [hJ] at h0
  unfold dotw
  rw [← sub_nonneg, ← Finset.sum_sub_distrib, Finset.sum_range_add]
  refine le_trans h0 (add_le_add (Finset.sum_le_sum fun i hi => ?_) (Finset.sum_le_sum fun i hi => ?_))
  · simp only [Finset.mem_range] at hi
    simp [WCert.excessP, Xw, hi, P, sub_mul]
  · simp only [Finset.mem_range] at hi
    simp [WCert.excessJ, Xw, hi, Q, sub_mul]

theorem WCert.sound {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a) (c : WCert) (hok : c.ok = true)
    (hD : domHolds c.dom a τ 0) :
    intervalMass M c.d + intervalMass (Jset M) c.d ≤ c.bound := by
  simp only [WCert.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hmn⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdh⟩, hrows⟩, hvec⟩, hrhs⟩ := hok
  have hn : 1 ≤ c.n := le_trans hm hmn
  have hdhR : (c.d : ℝ) ≤ 1 / 2 := (Rat.cast_le (K := ℝ).mpr hdh).trans_eq (by norm_num)
  have hDF := domFacts c hn hD
  have hscore := score_eq W c hn hm hmn hdhR hDF hD
  have hvecR := WCert.dominate W c hmn hvec
  rw [dotw_vecSum] at hvecR
  have hrhsR := rhsSum_ev c a τ 0 c.rows
  rw [hrhs, Aff.ev_const] at hrhsR
  rw [← hscore, hrhsR]
  refine hvecR.trans ?_
  apply List.sum_le_sum
  intro p hp
  obtain ⟨hw, hr⟩ := hrows p hp
  have := row_sound W c hn hm hmn hdhR hDF hD p.2 hr
  have hw' : (0 : ℝ) ≤ p.1 := by exact_mod_cast hw.le
  exact mul_le_mul_of_nonneg_left this hw'

end Leanify.ScalarR4

