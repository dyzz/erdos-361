module
public import Shortcut.G44G45.GapArith

@[expose] public section


/-!
# G44G45 shortcut: Theorem 8.53 (`UpperStab`) on the whole upper window `[1/3, 1/2]`

`upperStab_short` has the statement of `Leanify.UpperStab.upperStab` (the definitions
`Leanify.CyclicB5.CyclicB5Cap`, `Leanify.Extension.ExtensionCyc`, `Leanify.B5.ScalarRelM1S` and
`Leanify.Upper.UpperStab` unfolded, since their home modules import removal candidates).

* `W* = [2/5, 167/400]`: `WStar.lean` (G45 part; `stable_cyc_short`, `large_cyc_short`,
  `relSup_le_seven`);
* the tail `d ≥ 17/36`: `R⁺ ≤ max(E, P5) = E` from the extension bound and scalar M1-S;
* the gap: `GapArith.lean` + `GData.*` (old segments of `Systems`, budget `E`; SHORT rows and the
  new rows (T)/(T0) for `ν ∈ pG`, `p = 5, 7, 11`), budget `max(E, P7)` on 9 pieces for
  `p = 7`, `ν ∉ 7G`, `max(E, P11)` on the 13 pieces `seg11` for `p = 11`, `ν ∉ 11G`; budget `E`
  for every `p ≥ 13` and every sparse source; `p = 5`, `ν ∉ 5G` by the extension bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
noncomputable section
open Erdos361.Final Erdos361.W0Contract
open Classical

namespace Shortcut.G44G45
open CoreJiaR7Counted Leanify.UpperStab

/-! ## Window facts -/

theorem window_cases {d : ℝ} (h1 : 1 / 3 ≤ d) :
    CoreJiaR7.WStar d ∨ 17 / 36 ≤ d ∨ Gap d := by
  unfold CoreJiaR7.WStar Gap
  by_cases a : d < 2 / 5
  · exact Or.inr (Or.inr (Or.inl ⟨h1, a⟩))
  by_cases b : d ≤ 167 / 400
  · exact Or.inl ⟨not_lt.mp a, b⟩
  by_cases c : d < 17 / 36
  · exact Or.inr (Or.inr (Or.inr ⟨not_le.mp b, c⟩))
  · exact Or.inr (Or.inl (not_lt.mp c))

theorem P5_le_envelope_tail {d : ℝ} (h1 : 17 / 36 ≤ d) (h2 : d ≤ 1 / 2) :
    CoreJiaR7.P5 d ≤ envelope d := by
  have h := (envelope_lower (d := d) (by linarith) h2).2
  unfold CoreJiaR7.P5
  linarith

/-! ## Pieces for `p = 7`, `ν ∉ 7G` (budget `max(E, P7)`) -/

def GP7 (j : ℕ) (d : ℝ) : Prop :=
  ((p7Lo j).1 : ℝ) / (p7Lo j).2 ≤ d ∧ d ≤ ((p7Hi j).1 : ℝ) / (p7Hi j).2

theorem gap_p7 {d : ℝ} (h : Gap d) : ∃ j, j < 9 ∧ GP7 j d := by
  unfold Gap at h
  have key : ∀ j : ℕ, j < 9 → ((p7Lo j).1 : ℝ) / (p7Lo j).2 ≤ d →
      d ≤ ((p7Hi j).1 : ℝ) / (p7Hi j).2 → ∃ j, j < 9 ∧ GP7 j d := fun j hj a b => ⟨j, hj, a, b⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases a : d ≤ 9 / 25
    · exact key 0 (by norm_num) (by simp only [p7Lo]; norm_num; linarith)
        (by simp only [p7Hi]; norm_num; linarith)
    by_cases b : d ≤ 13 / 36
    · exact key 1 (by norm_num) (by simp only [p7Lo]; norm_num; linarith)
        (by simp only [p7Hi]; norm_num; linarith)
    by_cases c : d ≤ 23 / 60
    · exact key 2 (by norm_num) (by simp only [p7Lo]; norm_num; linarith)
        (by simp only [p7Hi]; norm_num; linarith)
    · exact key 3 (by norm_num) (by simp only [p7Lo]; norm_num; linarith)
        (by simp only [p7Hi]; norm_num; linarith)
  · by_cases a : d ≤ 59 / 140
    · exact key 4 (by norm_num) (by simp only [p7Lo]; norm_num; linarith)
        (by simp only [p7Hi]; norm_num; linarith)
    by_cases b : d ≤ 3 / 7
    · exact key 5 (by norm_num) (by simp only [p7Lo]; norm_num; linarith)
        (by simp only [p7Hi]; norm_num; linarith)
    by_cases c : d ≤ 37 / 84
    · exact key 6 (by norm_num) (by simp only [p7Lo]; norm_num; linarith)
        (by simp only [p7Hi]; norm_num; linarith)
    by_cases e : d ≤ 11 / 24
    · exact key 7 (by norm_num) (by simp only [p7Lo]; norm_num; linarith)
        (by simp only [p7Hi]; norm_num; linarith)
    · exact key 8 (by norm_num) (by simp only [p7Lo]; norm_num; linarith)
        (by simp only [p7Hi]; norm_num; linarith)

theorem p7_facts {j : ℕ} (hj : j < 9) {d : ℝ} (h : GP7 j d) :
    1 / 3 ≤ d ∧ d ≤ 17 / 36 ∧ 60 * Hfun d ≤ (p7A j : ℝ) * d + p7B j ∧
      twoB (p7S j) (p7I j) d ≤ 2 * max (envelope d) (CoreJiaR7.P7 d) := by
  obtain ⟨h1, h2⟩ := h
  have hE : ∀ x : ℝ, x ≤ 2 * envelope d → x ≤ 2 * max (envelope d) (CoreJiaR7.P7 d) :=
    fun x hx => hx.trans (by linarith [le_max_left (envelope d) (CoreJiaR7.P7 d)])
  have hP : ∀ x : ℝ, x ≤ 2 * CoreJiaR7.P7 d → x ≤ 2 * max (envelope d) (CoreJiaR7.P7 d) :=
    fun x hx => hx.trans (by linarith [le_max_right (envelope d) (CoreJiaR7.P7 d)])
  unfold twoB
  interval_cases j <;> simp only [p7Lo, p7Hi, p7A, p7B, p7S, p7I] at h1 h2 ⊢ <;>
    norm_num at h1 h2 <;> push_cast <;>
    obtain ⟨e12, eD, e5a, e5b, e7a, e7b⟩ := env_facts (d := d) (by linarith) (by linarith) <;>
    refine ⟨by linarith, by linarith, Hfun_le (by linarith) (by linarith) (by linarith), ?_⟩ <;>
    first
    | exact hE _ (by linarith)
    | exact hP _ (by unfold CoreJiaR7.P7; linarith)

/-! ## `seg11` for `p = 11`, `ν ∉ 11G` (copies from `Leanify.CoreJiaLiveBase_Mg1`) -/

def InSeg11 (j : ℕ) (d : ℝ) : Prop :=
  ((seg11 j).lo.1 : ℝ) / (seg11 j).lo.2 ≤ d ∧ d ≤ ((seg11 j).hi.1 : ℝ) / (seg11 j).hi.2

theorem gap_seg11 {d : ℝ} (h : Gap d) : ∃ j, j < 13 ∧ InSeg11 j d := by
  unfold Gap at h
  have mk : ∀ j : ℕ, j < 13 → ((seg11 j).lo.1 : ℝ) / (seg11 j).lo.2 ≤ d →
      d ≤ ((seg11 j).hi.1 : ℝ) / (seg11 j).hi.2 → ∃ j, j < 13 ∧ InSeg11 j d :=
    fun j hj a b => ⟨j, hj, a, b⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases a : d ≤ 9 / 25
    · exact mk 0 (by norm_num) (by simp only [seg11]; norm_num; linarith)
        (by simp only [seg11]; norm_num; linarith)
    by_cases b : d ≤ 91 / 240
    · exact mk 1 (by norm_num) (by simp only [seg11]; norm_num; linarith)
        (by simp only [seg11]; norm_num; linarith)
    by_cases c : d ≤ 23 / 60
    · exact mk 2 (by norm_num) (by simp only [seg11]; norm_num; linarith)
        (by simp only [seg11]; norm_num; linarith)
    by_cases e : d ≤ 27 / 70
    · exact mk 3 (by norm_num) (by simp only [seg11]; norm_num; linarith)
        (by simp only [seg11]; norm_num; linarith)
    · exact mk 4 (by norm_num) (by simp only [seg11]; norm_num; linarith)
        (by simp only [seg11]; norm_num; linarith)
  · by_cases a : d ≤ 21 / 50
    · exact mk 5 (by norm_num) (by simp only [seg11]; norm_num; linarith)
        (by simp only [seg11]; norm_num; linarith)
    by_cases b : d ≤ 59 / 140
    · exact mk 6 (by norm_num) (by simp only [seg11]; norm_num; linarith)
        (by simp only [seg11]; norm_num; linarith)
    by_cases c : d ≤ 71 / 168
    · exact mk 7 (by norm_num) (by simp only [seg11]; norm_num; linarith)
        (by simp only [seg11]; norm_num; linarith)
    by_cases e : d ≤ 3 / 7
    · exact mk 8 (by norm_num) (by simp only [seg11]; norm_num; linarith)
        (by simp only [seg11]; norm_num; linarith)
    by_cases f : d ≤ 61 / 140
    · exact mk 9 (by norm_num) (by simp only [seg11]; norm_num; linarith)
        (by simp only [seg11]; norm_num; linarith)
    by_cases g : d ≤ 37 / 84
    · exact mk 10 (by norm_num) (by simp only [seg11]; norm_num; linarith)
        (by simp only [seg11]; norm_num; linarith)
    by_cases g' : d ≤ 4 / 9
    · exact mk 11 (by norm_num) (by simp only [seg11]; norm_num; linarith)
        (by simp only [seg11]; norm_num; linarith)
    · exact mk 12 (by norm_num) (by simp only [seg11]; norm_num; linarith)
        (by simp only [seg11]; norm_num; linarith)

theorem seg11_facts {j : ℕ} (hj : j < 13) {d : ℝ} (h : InSeg11 j d) :
    60 * Hfun d ≤ ((seg11 j).hA : ℝ) * d + (seg11 j).hB ∧
    (((seg11 j).qS : ℝ) * d + (seg11 j).qI) / 420 ≤ 2 * envelope d ∧
    (((seg11 j).oA : ℝ) * d + (seg11 j).oB) / 420 ≤ 22 * max (envelope d) (stair 11 d) := by
  obtain ⟨h1, h2⟩ := h
  have hE : ∀ x : ℝ, x ≤ 22 * envelope d → x ≤ 22 * max (envelope d) (stair 11 d) :=
    fun x hx => hx.trans (by linarith [le_max_left (envelope d) (stair 11 d)])
  have hP : ∀ x : ℝ, x ≤ 22 * stair 11 d → x ≤ 22 * max (envelope d) (stair 11 d) :=
    fun x hx => hx.trans (by linarith [le_max_right (envelope d) (stair 11 d)])
  interval_cases j <;> simp only [seg11] at h1 h2 ⊢ <;> norm_num at h1 h2 <;>
    obtain ⟨e12, eD, e5a, e5b, e7a, e7b⟩ := env_facts (d := d) (by linarith) (by linarith)
  · exact ⟨Hfun_le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith),
      by push_cast; linarith, hE _ (by push_cast; linarith)⟩
  · exact ⟨Hfun_le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith),
      by push_cast; linarith, hE _ (by push_cast; linarith)⟩
  · exact ⟨Hfun_le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith),
      by push_cast; linarith, hP _ (by
        rw [stair11_low (by linarith) (by linarith)]; push_cast; linarith)⟩
  · exact ⟨Hfun_le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith),
      by push_cast; linarith [e5a (by linarith)], hP _ (by
        rw [stair11_low (by linarith) (by linarith)]; push_cast; linarith)⟩
  · exact ⟨Hfun_le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith),
      by push_cast; linarith [e5a (by linarith)],
      hE _ (by push_cast; linarith [e5a (by linarith)])⟩
  · exact ⟨Hfun_le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith),
      by push_cast; linarith [e5b (by linarith)],
      hE _ (by push_cast; linarith [e5b (by linarith)])⟩
  · exact ⟨Hfun_le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith),
      by push_cast; linarith [e5b (by linarith)], hP _ (by
        rw [stair11_high (by linarith) (by linarith)]; push_cast; linarith)⟩
  · exact ⟨Hfun_le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith),
      by push_cast; linarith [e7a (by linarith) (by linarith)], hP _ (by
        rw [stair11_high (by linarith) (by linarith)]; push_cast; linarith)⟩
  · exact ⟨Hfun_le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith),
      by push_cast; linarith [e7a (by linarith) (by linarith)],
      hE _ (by push_cast; linarith [e7a (by linarith) (by linarith)])⟩
  · exact ⟨Hfun_le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith),
      by push_cast; linarith [e7b (by linarith)],
      hE _ (by push_cast; linarith [e7b (by linarith)])⟩
  · exact ⟨Hfun_le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith),
      by push_cast; linarith [e7b (by linarith)], hP _ (by
        rw [stair11_high (by linarith) (by linarith)]; push_cast; linarith)⟩
  · exact ⟨Hfun_le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith),
      by push_cast; linarith, hP _ (by
        rw [stair11_high (by linarith) (by linarith)]; push_cast; linarith)⟩
  · exact ⟨Hfun_le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith),
      by push_cast; linarith, hE _ (by push_cast; linarith)⟩

theorem seg11_pos (j : ℕ) (hj : j < 13) : 0 < (seg11 j).lo.2 ∧ 0 < (seg11 j).hi.2 := by
  interval_cases j <;> simp [seg11]

/-! ## Values on the gap -/

section Value
variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {M : G → Set ℝ} {η : G} {d : ℝ}

/-- Sparse sources on the gap, budget `E` (any target, any `p ≥ 5`). -/
theorem gap_sparse_value (hπ : Function.Surjective π) (hM : CoreJiaR7.RelSource M)
    (hp : (Nat.card π.ker).Prime) (B5c : B5Cap H) (hH6 : Nat.Coprime (Fintype.card H) 6)
    (B5G : B5Cap G)
    (hAs : ∀ k, k < 8 → k ≠ 6 → SArith sparseMode (Nat.card π.ker - 1) false (segLo k) (segHi k)
      (hA k) (hB k) (eS k) (eI k))
    (hgap : Gap d) {B : ℝ} (hEB : envelope d ≤ B) (hqt : 2 * B < L π M d 0)
    (hsp : L π M d 0 ≤ d / 2) (hj : 0 < prefixMass (CoreJiaR7.safe M η) d) :
    prefixMass M d + prefixMass (CoreJiaR7.safe M η) d ≤ 2 * B := by
  obtain ⟨k, hk, hseg⟩ := gap_seg hgap
  obtain ⟨hd3, hd17, _, hE2, _, _, _⟩ := gseg_facts (by omega) hseg
  have hk' : ∃ k', k' < 8 ∧ k' ≠ 6 ∧ GSeg k' d ∧
      twoB (eS k') (eI k') d = twoB (eS k) (eI k) d := by
    by_cases h6 : k = 6
    · subst h6; exact ⟨7, by norm_num, by norm_num, sparse_seg6 hseg (by linarith) hsp, rfl⟩
    · exact ⟨k, by omega, h6, hseg, rfl⟩
  obtain ⟨k', hk'8, hk'6, hseg', he⟩ := hk'
  obtain ⟨_, _, hH', _, hc1', hc2', hc3'⟩ := gseg_facts (by omega) hseg'
  have := gvalue_sparse hπ hM hp B5c hH6 B5G (hAs k' hk'8 hk'6) hd3 (by linarith) hseg'.1 hseg'.2
    hH' hc1' hc2' hc3' (by rw [he]; linarith) hsp hj
  rw [he] at this
  linarith

/-- Budget `E` on the gap: dense by the segments of `Systems` (with SHORT and (T) if `sh`). -/
theorem gapE_value (hπ : Function.Surjective π) (hM : CoreJiaR7.RelSource M)
    (hp : (Nat.card π.ker).Prime) (B5c : B5Cap H) (hH6 : Nat.Coprime (Fintype.card H) 6)
    (B5G : B5Cap G) {sh : Bool}
    (hAd : ∀ k, k < 7 → SArithT denseMode (Nat.card π.ker - 1) sh (segLo k) (segHi k) (hA k)
      (hB k) (eS k) (eI k))
    (hAs : ∀ k, k < 8 → k ≠ 6 → SArith sparseMode (Nat.card π.ker - 1) false (segLo k) (segHi k)
      (hA k) (hB k) (eS k) (eI k))
    (hpd : sh = true → 1 / (Nat.card π.ker : ℝ) ≤ d)
    (hsh : sh = true → ∃ g₁ : G, Nat.card π.ker • g₁ = η)
    (hgap : Gap d) {B : ℝ} (hEB : envelope d ≤ B) (hqt : 2 * B < L π M d 0)
    (hj : 0 < prefixMass (CoreJiaR7.safe M η) d) :
    prefixMass M d + prefixMass (CoreJiaR7.safe M η) d ≤ 2 * B := by
  by_cases hdense : d / 2 < L π M d 0
  · obtain ⟨k, hk, hseg⟩ := gap_seg hgap
    obtain ⟨hd3, hd17, hH, hE2, _, _, _⟩ := gseg_facts (by omega) hseg
    have := gvalue_dense hπ hM hp B5c B5G (hAd k hk) hd3 (by linarith) hseg.1 hseg.2 hH hpd hsh
      (by linarith) hdense hj
    linarith
  · exact gap_sparse_value hπ hM hp B5c hH6 B5G hAs hgap hEB hqt (not_lt.mp hdense) hj

/-- `p = 7`, budget `max(E, P7)` on the gap. -/
theorem gap7_value (hπ : Function.Surjective π) (hM : CoreJiaR7.RelSource M)
    (hp7 : Nat.card π.ker = 7) (B5c : B5Cap H) (hH6 : Nat.Coprime (Fintype.card H) 6)
    (B5G : B5Cap G) (hgap : Gap d) {B : ℝ} (hEB : max (envelope d) (CoreJiaR7.P7 d) ≤ B)
    (hqt : 2 * B < L π M d 0) (hj : 0 < prefixMass (CoreJiaR7.safe M η) d) :
    prefixMass M d + prefixMass (CoreJiaR7.safe M η) d ≤ 2 * B := by
  have hp : (Nat.card π.ker).Prime := by rw [hp7]; norm_num
  by_cases hdense : d / 2 < L π M d 0
  · obtain ⟨j, hj9, hseg⟩ := gap_p7 hgap
    obtain ⟨hd3, hd17, hH, hP⟩ := p7_facts hj9 hseg
    have := gvalue_dense (sh := false) hπ hM hp B5c B5G (by rw [hp7]; exact ad_p7 j hj9) hd3
      (by linarith) hseg.1 hseg.2 hH (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (by linarith) hdense hj
    linarith
  · exact gap_sparse_value hπ hM hp B5c hH6 B5G (by rw [hp7]; exact as_all 7 (by norm_num) (by norm_num))
      hgap ((le_max_left _ _).trans hEB) hqt (not_lt.mp hdense) hj

/-- `p = 11`, dense, budget `max(E, P11)` on `seg11` (as `Leanify.UpperStab.dense11_active`). -/
theorem gap11_dense_value (hπ : Function.Surjective π) (hM : CoreJiaR7.RelSource M)
    (hp11 : Nat.card π.ker = 11) (B5c : B5Cap H) (B5G : B5Cap G)
    (hgap : Gap d) (hdense : d / 2 < L π M d 0) {B : ℝ}
    (hEB : max (envelope d) (stair 11 d) ≤ B) (hqt : 2 * B < L π M d 0)
    (hj : 0 < prefixMass (CoreJiaR7.safe M η) d) :
    prefixMass M d + prefixMass (CoreJiaR7.safe M η) d ≤ 2 * B := by
  have hp : (Nat.card π.ker).Prime := by rw [hp11]; norm_num
  obtain ⟨j, hj13, hseg⟩ := gap_seg11 hgap
  have hd3 : 1 / 3 ≤ d := by rcases hgap with h | h <;> linarith [h.1]
  have hd17 : d < 17 / 36 := by rcases hgap with h | h <;> linarith [h.2]
  have hd0 : 0 < d := by linarith
  have hd2 : d < 1 / 2 := by linarith
  obtain ⟨hH, hQ, hO⟩ := seg11_facts hj13 hseg
  have hres : (((seg11 j).qS : ℝ) * d + (seg11 j).qI) / 420 ≤ L π M d 0 := by
    linarith [le_max_left (envelope d) (stair 11 d)]
  have hL0 : 0 < L π M d 0 := by linarith
  obtain ⟨I, R, hI, _, L_zero, V_zero, hLI, hVR⟩ := top_indices hπ hM hL0 hj
  obtain ⟨hS, hRm, hRI⟩ := sys_dense (η := η) hM hp B5c hd3 hd2.le hdense hI L_zero V_zero hLI hVR
  have hV0 : 0 < V π M η d 0 := lt_of_lt_of_le hVR (V_anti (Nat.zero_le R))
  have hW := whole_counted (η := η) hπ hM B5G hd0 hd2 hV0
  rw [hp11] at hS hI hRm hW
  obtain ⟨cells, hok⟩ := ok11 j hj13
  obtain ⟨hlod, hhid⟩ := seg11_pos j hj13
  have hbd := directX_sound hok hlod hhid hS hI hRI (by omega) hseg.1 hseg.2 hH hres
    (by norm_num; exact hW)
  have hSx := exact_S (η := η) (d := d) hπ hM
  rw [hp11] at hSx
  norm_num at hbd hSx
  rw [hSx] at hbd
  have h22 : (((seg11 j).oA : ℝ) * d + (seg11 j).oB) / 420 ≤ 22 * B := hO.trans (by linarith)
  have e : ∑ i ∈ Finset.range 11, (L π M d i + V π M η d i) =
      ∑ i ∈ Finset.range 11, L π M d i + ∑ i ∈ Finset.range 11, V π M η d i :=
    Finset.sum_add_distrib
  linarith

end Value

/-! ## The kernel step on the gap -/

section Step
variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {d : ℝ}

theorem gap_bounds {d : ℝ} (h : Gap d) : 0 ≤ d ∧ d < 1 := by
  rcases h with h | h <;> constructor <;> linarith [h.1, h.2]

theorem gapE_relSup (hπ : Function.Surjective π) (hp : (Nat.card π.ker).Prime) (B5c : B5Cap H)
    (hH6 : Nat.Coprime (Fintype.card H) 6) (B5G : B5Cap G) (η : G) {sh : Bool}
    (hAd : ∀ k, k < 7 → SArithT denseMode (Nat.card π.ker - 1) sh (segLo k) (segHi k) (hA k)
      (hB k) (eS k) (eI k))
    (hAs : ∀ k, k < 8 → k ≠ 6 → SArith sparseMode (Nat.card π.ker - 1) false (segLo k) (segHi k)
      (hA k) (hB k) (eS k) (eI k))
    (hpd : sh = true → 1 / (Nat.card π.ker : ℝ) ≤ d)
    (hsh : sh = true → ∃ g₁ : G, Nat.card π.ker • g₁ = η) (hgap : Gap d) :
    CoreJiaR7.relSup η d ≤ CoreJiaR7.relSup (π η) d := by
  obtain ⟨hd0, hd1⟩ := gap_bounds hgap
  exact relSup_le_of_big hπ η hd0 hd1 le_rfl (fun M hM hj hqt =>
    gapE_value hπ hM hp B5c hH6 B5G hAd hAs hpd hsh hgap (envelope_le_relSup _ hd0) hqt hj)

theorem gap7_relSup (hπ : Function.Surjective π) (hp7 : Nat.card π.ker = 7) (B5c : B5Cap H)
    (hH6 : Nat.Coprime (Fintype.card H) 6) (B5G : B5Cap G) (η : G) (hgap : Gap d) :
    CoreJiaR7.relSup η d ≤ max (CoreJiaR7.relSup (π η) d) (CoreJiaR7.P7 d) := by
  obtain ⟨hd0, hd1⟩ := gap_bounds hgap
  exact relSup_le_of_big hπ η hd0 hd1 (le_max_left _ _) (fun M hM hj hqt =>
    gap7_value hπ hM hp7 B5c hH6 B5G hgap
      (max_le_max (envelope_le_relSup _ hd0) le_rfl) hqt hj)

theorem gap11_relSup (hπ : Function.Surjective π) (hp11 : Nat.card π.ker = 11) (B5c : B5Cap H)
    (hH6 : Nat.Coprime (Fintype.card H) 6) (B5G : B5Cap G) (η : G) (hgap : Gap d) :
    CoreJiaR7.relSup η d ≤ max (CoreJiaR7.relSup (π η) d) (stair 11 d) := by
  obtain ⟨hd0, hd1⟩ := gap_bounds hgap
  have hp : (Nat.card π.ker).Prime := by rw [hp11]; norm_num
  have hEB : envelope d ≤ max (CoreJiaR7.relSup (π η) d) (stair 11 d) :=
    (envelope_le_relSup _ hd0).trans (le_max_left _ _)
  exact relSup_le_of_big hπ η hd0 hd1 (le_max_left _ _) (fun M hM hj hqt => by
    by_cases hdense : d / 2 < L π M d 0
    · exact gap11_dense_value hπ hM hp11 B5c B5G hgap hdense
        (max_le_max (envelope_le_relSup _ hd0) le_rfl) hqt hj
    · exact gap_sparse_value hπ hM hp B5c hH6 B5G
        (by rw [hp11]; exact as_all 11 (by norm_num) (by norm_num)) hgap hEB hqt
        (not_lt.mp hdense) hj)

end Step

/-! ## Theorem 8.53 on `[1/3, 1/2]` -/

/-- **Cut theorem (G44).** Same statement as `Leanify.UpperStab.upperStab`
(`Leanify.CyclicB5.CyclicB5Cap`, `Leanify.Extension.ExtensionCyc`, `Leanify.B5.ScalarRelM1S`,
`Leanify.Upper.UpperStab` unfolded). -/
theorem upperStab_short
    (hB : ∀ (H : Type) [AddCommGroup H] [Fintype H], IsAddCyclic H →
      Nat.Coprime (Fintype.card H) 6 → B5Cap H)
    (hE : ∀ (G : Type) [AddCommGroup G] [Fintype G], IsAddCyclic G →
      Nat.Coprime (Fintype.card G) 6 → ∀ (ν : G) (d : ℝ), 1 / 3 ≤ d → d ≤ 1 / 2 →
        CoreJiaR7.relSup ν d ≤ max (CoreJiaR7.relSup (0 : Unit) d) (CoreJiaR7.P5 d))
    (hS : ∀ d : ℝ, 1 / 3 ≤ d → d ≤ 1 / 2 → CoreJiaR7.relSup (0 : Unit) d ≤ envelope d) :
    ∀ (p : ℕ), p.Prime → 5 ≤ p → ∀ (G H : Type) [AddCommGroup G] [Fintype G]
      [AddCommGroup H] [Fintype H] (π : G →+ H), IsAddCyclic G → Function.Surjective π →
      Nat.card π.ker = p → Nat.Coprime (Fintype.card G) 6 → ∀ (ν : G) (d : ℝ),
      1 / 3 ≤ d → d ≤ 1 / 2 →
      CoreJiaR7.relSup ν d ≤ max (CoreJiaR7.relSup (π ν) d)
        (if CoreJiaR7.InMul p ν then envelope d else stair p d) := by
  intro p hp hp5 G H _ _ _ _ π hc hπ hk h6 ν d h1 h2
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have := hc
  have hcH : IsAddCyclic H := CoreJiaR7.isAddCyclic_of_surj π hπ
  have hH6 := coprime_quot hπ h6
  have B5c := hB H hcH hH6
  have B5G := hB G hc h6
  have hpk : (Nat.card π.ker).Prime := by rw [hk]; exact hp
  have hEH : envelope d ≤ CoreJiaR7.relSup (π ν) d := envelope_le_relSup (π ν) hd0
  have hEP : CoreJiaR7.relSup ν d ≤ max (envelope d) (CoreJiaR7.P5 d) :=
    (hE G hc h6 ν d h1 h2).trans (max_le_max (hS d h1 h2) le_rfl)
  have tail : 17 / 36 ≤ d → CoreJiaR7.relSup ν d ≤ CoreJiaR7.relSup (π ν) d := fun ht =>
    (hEP.trans (max_le le_rfl (P5_le_envelope_tail ht h2))).trans hEH
  have five_in : ¬ CoreJiaR7.InMul 5 ν → p = 5 →
      CoreJiaR7.relSup ν d ≤ max (CoreJiaR7.relSup (π ν) d) (stair p d) := by
    rintro _ rfl
    rw [stair_five_eq (by linarith) h2]
    exact hEP.trans (max_le (hEH.trans (le_max_left _ _)) (le_max_right _ _))
  have hpd : ∀ q : ℕ, Nat.card π.ker = q → 1 / (q : ℝ) ≤ 1 / 5 → 1 / (Nat.card π.ker : ℝ) ≤ d :=
    fun q hq h5 => by rw [hq]; linarith
  have hshq : CoreJiaR7.InMul p ν → ∃ g₁ : G, Nat.card π.ker • g₁ = ν := by
    rintro ⟨g, hg⟩; exact ⟨g, by rw [hk]; exact hg⟩
  rcases window_cases h1 with hW | ht | hg
  · -- `W*`
    by_cases h57 : p = 5 ∨ p = 7
    · by_cases ha : CoreJiaR7.InMul p ν
      · exact (stable_cyc_short hB p h57 G H π hc hπ hk h6 ν d hW ha).le.trans (le_max_left _ _)
      · simp only [ha, ↓reduceIte]
        rcases h57 with rfl | rfl
        · exact five_in ha rfl
        · rw [stair_seven_eq h1 h2]
          exact relSup_le_seven hπ hk B5c hH6 B5G ν hW
    · have hp11 : 11 ≤ p := by
        by_contra hlt
        have hle : p ≤ 10 := by omega
        interval_cases p <;> first | omega | (exact absurd hp (by norm_num))
      exact (large_cyc_short hB p hp hp11 G H π hc hπ hk h6 ν d hW).le.trans (le_max_left _ _)
  · exact (tail ht).trans (le_max_left _ _)
  · -- the gap
    by_cases h13 : 13 ≤ p
    · exact (gapE_relSup (sh := false) hπ hpk B5c hH6 B5G ν (by rw [hk]; exact ad_large p hp h13)
        (by rw [hk]; exact as_all p hp hp5) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) hg).trans (le_max_left _ _)
    have h5711 : p = 5 ∨ p = 7 ∨ p = 11 := by
      have hle : p ≤ 12 := by omega
      interval_cases p <;> first | omega | (exact absurd hp (by norm_num))
    by_cases ha : CoreJiaR7.InMul p ν
    · refine le_trans ?_ (le_max_left _ _)
      rcases h5711 with rfl | rfl | rfl
      · exact gapE_relSup (sh := true) hπ hpk B5c hH6 B5G ν (by rw [hk]; exact ad_short5)
          (by rw [hk]; exact as_all 5 hp hp5) (fun _ => hpd 5 hk (by norm_num))
          (fun _ => hshq ha) hg
      · exact gapE_relSup (sh := true) hπ hpk B5c hH6 B5G ν (by rw [hk]; exact ad_short7)
          (by rw [hk]; exact as_all 7 hp hp5) (fun _ => hpd 7 hk (by norm_num))
          (fun _ => hshq ha) hg
      · exact gapE_relSup (sh := true) hπ hpk B5c hH6 B5G ν (by rw [hk]; exact ad_short11)
          (by rw [hk]; exact as_all 11 hp hp5) (fun _ => hpd 11 hk (by norm_num))
          (fun _ => hshq ha) hg
    · simp only [ha, ↓reduceIte]
      rcases h5711 with rfl | rfl | rfl
      · exact five_in ha rfl
      · rw [stair_seven_eq h1 h2]
        exact gap7_relSup hπ hk B5c hH6 B5G ν hg
      · exact gap11_relSup hπ hk B5c hH6 B5G ν hg

end Shortcut.G44G45

#print axioms Shortcut.G44G45.upperStab_short
#print axioms Shortcut.G44G45.stable_cyc_short
#print axioms Shortcut.G44G45.large_cyc_short
