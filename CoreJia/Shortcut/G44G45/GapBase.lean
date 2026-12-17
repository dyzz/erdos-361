module
public import Shortcut.G44G45.WStar
public import Shortcut.G44G45.TRow
public import Shortcut.G44G45.TSeg
public import Leanify.UpperStab.SystemsX
public import Leanify.ScalarR4.Envelope
public import Leanify.LowDenseUpper.Scalar
public import CoreJia.ScalarCandidates

@[expose] public section


/-!
# G44G45 shortcut: the gap `[1/3, 2/5) ∪ (167/400, 17/36)` — generic part

* small copies of helper lemmas that live in removal modules (`Leanify.UpperStab.Dense`,
  `Leanify.Lift7.Lift`, `Leanify.UpperStab.P11_Mg0`, `Leanify.CoreJiaLiveBase_Mg1`), with the same
  proofs: `Hfun_le`, `envelope_lower`, `env_facts`, `envelope_le_relSup`, `stair11_low/high`,
  `stair_five_eq`, `stair_seven_eq`, `Gap`, `gap_seg`;
* `tfacts_actual`: the (T)/(T0) facts (`TRow.lean`) for an actual dense source, in the form
  `TFacts` used by the checker;
* `gvalue_dense`, `gvalue_sparse`: the value of an actual source in the QT residue from the
  arithmetic statements on one segment;
* `relSup_le_of_big`: the kernel step from a value bound in the QT residue.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
noncomputable section
open Erdos361.Final Erdos361.W0Contract

namespace Shortcut.G44G45
open CoreJiaR7Counted Leanify.UpperStab
open Leanify.LowDenseUpper (gamma_three sub_gamma Ioo_self_sub)

/-! ## Copies of small helper lemmas -/

theorem Hfun_le {d X : ℝ} (h1 : 60 * (d / 3) ≤ X) (h2 : 60 * (3 * d / 4 - 3 / 20) ≤ X)
    (h3 : 60 * (11 * d / 10 - 3 / 10) ≤ X) : 60 * Hfun d ≤ X := by
  unfold Hfun
  rcases max_cases (d / 3) (max (3 * d / 4 - 3 / 20) (11 * d / 10 - 3 / 10)) with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e]; exact h1
  · rw [e]
    rcases max_cases (3 * d / 4 - 3 / 20) (11 * d / 10 - 3 / 10) with ⟨e', _⟩ | ⟨e', _⟩
    · rw [e']; exact h2
    · rw [e']; exact h3

/-- Copy of `Leanify.Lift7.envelope_lower`. -/
theorem envelope_lower {d : ℝ} (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) :
    1 / 12 ≤ envelope d ∧ d - 1 / 3 ≤ envelope d := by
  have hd0 : 0 ≤ d := by linarith
  have e1 := gamma_three 2 (d := d) (a1 := 1/4) (b1 := 1/3) (a2 := 1/3) (b2 := 1/3) (a3 := 1/3)
    (b3 := 1/3) hd0 (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl hd1
    (sub_gamma 2 0 (by norm_num) (by norm_num)) (Ioo_self_sub _ _) (Ioo_self_sub _ _)
  have e2 := gamma_three 1 (d := d) (a1 := 1/3) (b1 := d) (a2 := d) (b2 := d) (a3 := d)
    (b3 := d) hd0 (by norm_num) hd1 le_rfl le_rfl le_rfl le_rfl le_rfl
    (sub_gamma 1 0 (by norm_num) (by norm_num; linarith)) (Ioo_self_sub _ _) (Ioo_self_sub _ _)
  exact ⟨by linarith, by linarith⟩

/-- Copy of `Leanify.UpperStab.env_facts`. -/
theorem env_facts {d : ℝ} (hd3 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) :
    1 / 12 ≤ envelope d ∧ d - 1 / 3 ≤ envelope d ∧ (d ≤ 2 / 5 → d - 3 / 10 ≤ envelope d) ∧
      (2 / 5 ≤ d → 1 / 10 ≤ envelope d) ∧ (3 / 8 ≤ d → d ≤ 3 / 7 → d - 9 / 28 ≤ envelope d) ∧
      (3 / 7 ≤ d → 3 / 28 ≤ envelope d) := by
  obtain ⟨e12, eD⟩ := envelope_lower (d := d) hd3 hd2
  refine ⟨e12, eD, ?_, ?_, ?_, ?_⟩
  · intro h
    have := Leanify.ScalarR4.envelope_ge_M5 (d := d) hd3
    rwa [min_eq_left h] at this
  · intro h
    have := Leanify.ScalarR4.envelope_ge_M5 (d := d) hd3
    rw [min_eq_right h] at this
    linarith
  · intro h h'
    have := Leanify.ScalarR4.envelope_ge_M7 (d := d) h
    rwa [min_eq_left h'] at this
  · intro h
    have := Leanify.ScalarR4.envelope_ge_M7 (d := d) (by linarith)
    rw [min_eq_right h] at this
    linarith

/-- Copy of `Leanify.UpperStab.envelope_le_relSup`. -/
theorem envelope_le_relSup {H : Type*} [AddCommGroup H] [Fintype H] (β : H) {d : ℝ}
    (hd : 0 ≤ d) : envelope d ≤ CoreJiaR7.relSup β d :=
  (_root_.CoreJia.Ordinary.envelope_le_ordinarySup β hd).trans (CoreJiaR7.ordinarySup_le_relSup β hd)

theorem stair11_low {d : ℝ} (h1 : 3 / 10 ≤ d) (h2 : d ≤ 2 / 5) :
    stair 11 d = (4 * d - 3 / 5) / 11 := by
  unfold stair
  norm_num [Finset.sum_range_succ]
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith)]
  ring

theorem stair11_high {d : ℝ} (h1 : 2 / 5 ≤ d) (h2 : d ≤ 1 / 2) :
    stair 11 d = (5 * d - 1) / 11 := by
  unfold stair
  norm_num [Finset.sum_range_succ]
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith)]
  ring

/-- Copy of `Leanify.B5.stair_five`. -/
theorem stair_five_eq {d : ℝ} (h1 : 1 / 4 ≤ d) (h2 : d ≤ 1 / 2) : stair 5 d = CoreJiaR7.P5 d := by
  unfold stair CoreJiaR7.P5
  norm_num [Finset.sum_range_succ]
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith)]
  ring

/-- Copy of `Leanify.Seven.stair_seven_upper`. -/
theorem stair_seven_eq {d : ℝ} (hL : 1 / 3 ≤ d) (hU : d ≤ 1 / 2) :
    stair 7 d = CoreJiaR7.P7 d := by
  unfold CoreJiaR7.P7
  norm_num [stair, Finset.sum_range_succ]
  rw [max_eq_right (show 0 ≤ d by linarith only [hL]),
    max_eq_right (show 0 ≤ d-1/6 by linarith only [hL]),
    max_eq_right (show 0 ≤ d-1/3 by linarith only [hL]),
    max_eq_left (show d-1/2 ≤ 0 by linarith only [hU]),
    max_eq_left (show d-2/3 ≤ 0 by linarith only [hU]),
    max_eq_left (show d-5/6 ≤ 0 by linarith only [hU])]
  ring

/-! ## The gap and its segments (`segLo`, `segHi`, `hA`, `hB`, `eS`, `eI` of `Systems`) -/

/-- The part of the upper window not covered by `W*` and the tail. -/
def Gap (d : ℝ) : Prop := (1 / 3 ≤ d ∧ d < 2 / 5) ∨ (167 / 400 < d ∧ d < 17 / 36)

def GSeg (k : ℕ) (d : ℝ) : Prop :=
  ((segLo k).1 : ℝ) / (segLo k).2 ≤ d ∧ d ≤ ((segHi k).1 : ℝ) / (segHi k).2

theorem gap_seg {d : ℝ} (h : Gap d) : ∃ k, k < 7 ∧ GSeg k d := by
  unfold Gap at h
  have key : ∀ k : ℕ, k < 7 → ((segLo k).1 : ℝ) / (segLo k).2 ≤ d →
      d ≤ ((segHi k).1 : ℝ) / (segHi k).2 → ∃ k, k < 7 ∧ GSeg k d := fun k hk a b => ⟨k, hk, a, b⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases a : d ≤ 9 / 25
    · exact key 0 (by norm_num) (by simp only [segLo]; norm_num; linarith)
        (by simp only [segHi]; norm_num; linarith)
    by_cases b : d ≤ 23 / 60
    · exact key 1 (by norm_num) (by simp only [segLo]; norm_num; linarith)
        (by simp only [segHi]; norm_num; linarith)
    · exact key 2 (by norm_num) (by simp only [segLo]; norm_num; linarith)
        (by simp only [segHi]; norm_num; linarith)
  · by_cases a : d ≤ 59 / 140
    · exact key 3 (by norm_num) (by simp only [segLo]; norm_num; linarith)
        (by simp only [segHi]; norm_num; linarith)
    by_cases b : d ≤ 3 / 7
    · exact key 4 (by norm_num) (by simp only [segLo]; norm_num; linarith)
        (by simp only [segHi]; norm_num; linarith)
    by_cases c : d ≤ 37 / 84
    · exact key 5 (by norm_num) (by simp only [segLo]; norm_num; linarith)
        (by simp only [segHi]; norm_num; linarith)
    · exact key 6 (by norm_num) (by simp only [segLo]; norm_num; linarith)
        (by simp only [segHi]; norm_num; linarith)

/-- Everything needed on segment `k ≤ 7`: bounds, HALF piece, `2E_k ≤ 2E`, and the three
sparse conditions on the line `2E_k`. -/
theorem gseg_facts {k : ℕ} (hk : k ≤ 7) {d : ℝ} (h : GSeg k d) :
    1 / 3 ≤ d ∧ d ≤ 17 / 36 ∧ 60 * Hfun d ≤ (hA k : ℝ) * d + hB k ∧
      twoB (eS k) (eI k) d ≤ 2 * envelope d ∧ 2 * d / 5 ≤ twoB (eS k) (eI k) d ∧
      1 / 6 ≤ twoB (eS k) (eI k) d ∧ 11 * d - 3 ≤ 10 * twoB (eS k) (eI k) d := by
  obtain ⟨h1, h2⟩ := h
  unfold twoB
  interval_cases k <;> simp only [segLo, segHi, hA, hB, eS, eI] at h1 h2 ⊢ <;> norm_num at h1 h2 <;>
    push_cast <;>
    obtain ⟨e12, eD, e5a, e5b, e7a, e7b⟩ := env_facts (d := d) (by linarith) (by linarith) <;>
    refine ⟨by linarith, by linarith, Hfun_le (by linarith) (by linarith) (by linarith), ?_,
      by linarith, by linarith, by linarith⟩ <;>
    first
    | linarith
    | linarith [e5a (by linarith)]
    | linarith [e5b (by linarith)]
    | linarith [e7a (by linarith) (by linarith)]
    | linarith [e7b (by linarith)]

/-- On segment 6 a sparse source in the residue lies on segment 7 (`d ≤ 4/9`). -/
theorem sparse_seg6 {d x : ℝ} (h : GSeg 6 d) (hqt : twoB (eS 6) (eI 6) d < x) (hsp : x ≤ d / 2) :
    GSeg 7 d := by
  obtain ⟨h1, h2⟩ := h
  unfold twoB at hqt
  simp only [segLo, segHi, eS, eI] at h1 h2 hqt
  refine ⟨by simp only [segLo]; exact h1, ?_⟩
  simp only [segHi]
  norm_num at hqt ⊢
  linarith

/-! ## (T) facts of an actual dense source -/

section Source
variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {M : G → Set ℝ} {η : G} {d : ℝ}

theorem tbranch {z u L0 d n : ℝ} (hz : 0 < z)
    (h : z ≤ max 0 (2 * d - 2 * L0 - n * u) + max 0 ((n + 1) * d - 1 - n * u)) :
    z + n * u + 2 * L0 ≤ 2 * d ∨ z + n * u ≤ (n + 1) * d - 1 ∨
      z + 2 * n * u + 2 * L0 ≤ (n + 3) * d - 1 := by
  rcases le_total 0 (2 * d - 2 * L0 - n * u) with h1 | h1 <;>
    rcases le_total 0 ((n + 1) * d - 1 - n * u) with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2] at h; right; right; linarith
  · rw [max_eq_right h1, max_eq_left h2] at h; left; linarith
  · rw [max_eq_left h1, max_eq_right h2] at h; right; left; linarith
  · rw [max_eq_left h1, max_eq_left h2] at h; linarith



theorem lsum_app (a b : List (ℕ × ℤ)) (X : ℕ → ℝ) : lsum (a ++ b) X = lsum a X + lsum b X := by
  simp [lsum]

theorem lay_split (b : Bool) (i : ℕ) (c : ℤ) (L V : ℕ → ℝ) :
    lsum (tl b i c) L + lsum (tv b i c) V = (c : ℝ) * (if b then V i else L i) := by
  cases b <;> simp [tl, tv, lsum]

theorem rowsT_holds {n : ℕ} {uV zV : Bool} {ui zi : ℕ} {d : ℝ} {L V : ℕ → ℝ}
    (h : (if zV then V zi else L zi) + n * (if uV then V ui else L ui) + 2 * L 0 ≤ 2 * d ∨
      (if zV then V zi else L zi) + n * (if uV then V ui else L ui) ≤ (n + 1) * d - 1 ∨
      (if zV then V zi else L zi) + 2 * n * (if uV then V ui else L ui) + 2 * L 0 ≤
        (n + 3) * d - 1) :
    ∃ e ∈ (TSpec.rows ⟨false, n, uV, ui, zV, zi⟩), e.holds d L V := by
  have k1 := lay_split zV zi 1 L V
  have k2 := lay_split uV ui n L V
  have k3 := lay_split uV ui (2 * n) L V
  have l0 : lsum [((0 : ℕ), (2 : ℤ))] L = 2 * L 0 := by simp [lsum]
  push_cast at k1 k2 k3
  simp only [TSpec.rows, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil,
    or_false, exists_eq_or_imp, exists_eq_left, ERow.holds, lsum_app]
  rcases h with h | h | h
  · left; push_cast; linarith
  · right; left; push_cast; linarith
  · right; right; push_cast; linarith

theorem rowsT0_holds {n : ℕ} {ui zi : ℕ} {zV : Bool} {d : ℝ} {L V : ℕ → ℝ}
    (h : n * V ui ≤ max (2 * d - 2 * L 0) (n * d - 1)) :
    ∃ e ∈ (TSpec.rows ⟨true, n, true, ui, zV, zi⟩), e.holds d L V := by
  simp only [TSpec.rows, ite_true, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, ERow.holds, lsum_app, tl, tv]
  simp only [lsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  rcases le_total (2 * d - 2 * L 0) (n * d - 1) with h1 | h1
  · rw [max_eq_right h1] at h; right; linarith
  · rw [max_eq_left h1] at h; left; linarith

/-- **The (T) facts of an actual dense source** at its support `(I, R)`. -/
theorem tfacts_actual (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (hd0 : 0 < d)
    (hdense : d / 2 < L π M d 0) {I R : ℕ} (hLI : 0 < L π M d I) (hVR : 0 < V π M η d R) :
    TFacts (Nat.card π.ker - 1) d (L π M d) (V π M η d) I R := by
  have hLpos : ∀ i, i ≤ I → 0 < L π M d i := fun i hi => lt_of_lt_of_le hLI (L_anti hi)
  have hVpos : ∀ r, r ≤ R → 0 < V π M η d r := fun r hr => lt_of_lt_of_le hVR (V_anti hr)
  have hpos : ∀ (b : Bool) (i : ℕ), i ≤ (if b then R else I) →
      0 < (if b then V π M η d i else L π M d i) := by
    intro b i hi; cases b
    · simpa using hLpos i (by simpa using hi)
    · simpa using hVpos i (by simpa using hi)
  have mM : ∀ g, MeasurableSet (M g) := fun g => (hM.closed g).measurableSet
  have mJ : ∀ g, MeasurableSet (CoreJiaR7.safe M η g) := safe_measurable hM
  have aJ : ∀ g g' s u, s ∈ CoreJiaR7.safe M η g → u ∈ CoreJiaR7.safe M η g' →
      s + u ∈ CoreJiaR7.safe M η (g + g') := fun g g' s u hs hu =>
    CoreJiaR7.safe_add hM hs (CoreJiaR7.safe_subset M η g' hu)
  have aJM : ∀ g g' s u, s ∈ CoreJiaR7.safe M η g → u ∈ M g' →
      s + u ∈ CoreJiaR7.safe M η (g + g') := fun g g' s u hs hu => CoreJiaR7.safe_add hM hs hu
  rintro ⟨t0, n, uV, ui, zV, zi⟩ hs
  cases t0
  · simp only [TSpec.ok, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true] at hs
    obtain ⟨⟨hn, hui⟩, ⟨huz, hzi⟩, htop⟩ := hs
    have hu := hpos uV ui hui
    have hz := hpos zV zi hzi
    apply rowsT_holds
    apply tbranch hz
    cases uV <;> cases zV
    · simp at huz
    · -- U ordinary, Z safe
      exact rowT (η := η) hM hp hd0 hdense mM hM.additive (hadd_MJ hM) hn htop hu
    · -- U safe, Z ordinary
      exact rowT (η := η) hM hp hd0 hdense mJ aJ aJM hn htop hu
    · exact rowT (η := η) hM hp hd0 hdense mJ aJ aJ hn htop hu
  · simp only [TSpec.ok, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hn, hui⟩, huV, htop⟩ := hs
    subst huV
    have hu := hpos true ui hui
    simp only [ite_true] at hu
    exact rowsT0_holds (rowT0 hM hp hd0 hdense hn htop hu)

/-! ## Values of actual sources on one segment -/

/-- **Dense value on a segment.** -/
theorem gvalue_dense (hπ : Function.Surjective π) (hM : CoreJiaR7.RelSource M)
    (hp : (Nat.card π.ker).Prime) (B5c : B5Cap H) (B5G : B5Cap G)
    {lo hi : ℕ × ℕ} {hα hβ eS' eI' : ℤ} {sh : Bool}
    (hAd : SArithT denseMode (Nat.card π.ker - 1) sh lo hi hα hβ eS' eI')
    (hd3 : 1 / 3 ≤ d) (hd2 : d < 1 / 2) (hlo : (lo.1 : ℝ) / lo.2 ≤ d) (hhi : d ≤ (hi.1 : ℝ) / hi.2)
    (hH : 60 * Hfun d ≤ (hα : ℝ) * d + hβ)
    (hpd : sh = true → 1 / (Nat.card π.ker : ℝ) ≤ d)
    (hsh : sh = true → ∃ g₁ : G, Nat.card π.ker • g₁ = η)
    (hqt : twoB eS' eI' d ≤ L π M d 0) (hdense : d / 2 < L π M d 0)
    (hj : 0 < prefixMass (CoreJiaR7.safe M η) d) :
    prefixMass M d + prefixMass (CoreJiaR7.safe M η) d ≤ twoB eS' eI' d := by
  have hd0 : 0 < d := by linarith
  have hL0 : 0 < L π M d 0 := by linarith
  obtain ⟨I, R, hI, _, L_zero, V_zero, hLI, hVR⟩ := top_indices hπ hM hL0 hj
  have hp1 : Nat.card π.ker - 1 + 1 = Nat.card π.ker := Nat.sub_add_cancel hp.pos
  have hpR : ((Nat.card π.ker - 1 : ℕ) : ℝ) + 1 = (Nat.card π.ker : ℝ) := by
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) hp1
  have hpos : (0 : ℝ) < Nat.card π.ker := by exact_mod_cast hp.pos
  have hshort : sh = true → V π M η d 0 ≤ d - 1 / (2 * (((Nat.card π.ker - 1 : ℕ) : ℝ) + 1)) ∧
      L π M d 0 + V π M η d 0 ≤ 2 * d - 1 / (((Nat.card π.ker - 1 : ℕ) : ℝ) + 1) := by
    intro h
    obtain ⟨g₁, hg₁⟩ := hsh h
    rw [hpR]
    exact ⟨shortR hM hp hg₁ (hpd h), shortH hM hp hg₁ (hpd h)⟩
  have hV0 : 0 < V π M η d 0 := lt_of_lt_of_le hVR (V_anti (Nat.zero_le R))
  have hWh := whole_counted (η := η) hπ hM B5G hd0 hd2 hV0
  obtain ⟨hS, hRm, hRI⟩ := sys_dense (η := η) hM hp B5c hd3 hd2.le hdense hI L_zero V_zero hLI hVR
  have hT := tfacts_actual hM hp hd0 hdense hLI hVR
  have hbd := hAd d _ _ I R hS hI hRI (by omega) hlo hhi hH hqt hshort
    (by rw [hp1, hpR]; exact hWh) hT
  rw [hp1, hpR, exact_S (η := η) (d := d) hπ hM] at hbd
  exact le_of_mul_le_mul_left hbd hpos

/-- **Sparse value on a segment** (no SHORT rows). -/
theorem gvalue_sparse (hπ : Function.Surjective π) (hM : CoreJiaR7.RelSource M)
    (hp : (Nat.card π.ker).Prime) (B5c : B5Cap H) (hH6 : Nat.Coprime (Fintype.card H) 6)
    (B5G : B5Cap G) {lo hi : ℕ × ℕ} {hα hβ eS' eI' : ℤ}
    (hAs : SArith sparseMode (Nat.card π.ker - 1) false lo hi hα hβ eS' eI')
    (hd3 : 1 / 3 ≤ d) (hd2 : d < 1 / 2) (hlo : (lo.1 : ℝ) / lo.2 ≤ d) (hhi : d ≤ (hi.1 : ℝ) / hi.2)
    (hH : 60 * Hfun d ≤ (hα : ℝ) * d + hβ)
    (hc1 : 2 * d / 5 ≤ twoB eS' eI' d) (hc2 : 1 / 6 ≤ twoB eS' eI' d)
    (hc3 : 11 * d - 3 ≤ 10 * twoB eS' eI' d)
    (hqt : twoB eS' eI' d < L π M d 0) (hsp : L π M d 0 ≤ d / 2)
    (hj : 0 < prefixMass (CoreJiaR7.safe M η) d) :
    prefixMass M d + prefixMass (CoreJiaR7.safe M η) d ≤ twoB eS' eI' d := by
  have hd0 : 0 < d := by linarith
  have hL0 : 0 < L π M d 0 := by linarith
  obtain ⟨I, R, hI, _, L_zero, V_zero, hLI, hVR⟩ := top_indices hπ hM hL0 hj
  have hp1 : Nat.card π.ker - 1 + 1 = Nat.card π.ker := Nat.sub_add_cancel hp.pos
  have hpR : ((Nat.card π.ker - 1 : ℕ) : ℝ) + 1 = (Nat.card π.ker : ℝ) := by
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) hp1
  have hpos : (0 : ℝ) < Nat.card π.ker := by exact_mod_cast hp.pos
  have hV0 : 0 < V π M η d 0 := lt_of_lt_of_le hVR (V_anti (Nat.zero_le R))
  have hWh := whole_counted (η := η) hπ hM B5G hd0 hd2 hV0
  obtain ⟨hS, hRm, hRI⟩ := sys_sparse (η := η) hM hp B5c hH6 hd3 hd2.le hsp
    (by linarith) (by linarith) (by linarith) L_zero V_zero hLI hVR
  have hbd := hAs d _ _ I R hS hI hRI (by omega) hlo hhi hH hqt.le (fun h => absurd h (by decide))
    (by rw [hp1, hpR]; exact hWh)
  rw [hp1, hpR, exact_S (η := η) (d := d) hπ hM] at hbd
  exact le_of_mul_le_mul_left hbd hpos

end Source

/-! ## The kernel step -/

section Step
variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {d : ℝ}

theorem relSup_le_of_big (hπ : Function.Surjective π) (η : G) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {B : ℝ} (hRB : CoreJiaR7.relSup (π η) d ≤ B)
    (hval : ∀ M : G → Set ℝ, CoreJiaR7.RelSource M → 0 < prefixMass (CoreJiaR7.safe M η) d →
      2 * B < L π M d 0 → prefixMass M d + prefixMass (CoreJiaR7.safe M η) d ≤ 2 * B) :
    CoreJiaR7.relSup η d ≤ B := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨M', hM', hj, rfl⟩)
  · exact (le_csSup (CoreJiaR7.relValues_bdd _ hd0) (Or.inl rfl)).trans hRB
  · have hq := qt (η := η) hπ hM' hd0 hd1
    by_cases hL : L π M' d 0 ≤ 2 * B
    · have : max (2 * CoreJiaR7.relSup (π η) d) (L π M' d 0) ≤ 2 * B := max_le (by linarith) hL
      linarith
    · push Not at hL
      have := hval M' hM' hj hL
      linarith

end Step

end Shortcut.G44G45
