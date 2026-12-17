module
public import Shortcut.W8T.Model.SmallIdx
public import Shortcut.W8T.Model.DoublePrime
public import Shortcut.W8LOW.Low.UnirecRed
public import Shortcut.W8LOW.Low.ThirdLongModel
public import Shortcut.W8.Reduction

@[expose] public section


/-!
# The index hypothesis `hQ0` of `prop:cj-unirec`, and the window `1/6 ≤ d ≤ 73/252`

* `RC.of_reduced`: the clauses `RC` from `Shortcut.W8.Reduced`;
* `hQ0_seven`, `hQ0_big`: for `1/7 ≤ d ≤ 1/3` every half-full `H ∋ σ`, `ν ∉ H` has index `≥ 21` (`ℓ ≥ 7`), `≥ 24`
  (`ℓ > 7`) — `lem:cj-d23-indices`, `lem:cj-primeidx`, `lem:cj-doubleprime`, `prop:cj-smallidx`;
* `hQ0_row`: hypothesis `hQ0` of `Low.unirec_red` / `Low.unirec_full` for all rows with `Q₀ ≠ 25`;
* `window_mid`: a reduced model with `1/6 ≤ d ≤ 73/252` is paid (`prop:cj-merge`, middle range);
* `window_low_cond`: the rows `1/8 ≤ d ≤ 1/6`, conditional on the part `index ≥ 25` of `prop:cj-lowcut`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Finset
open scoped Classical

namespace Shortcut.W8T.Model
open CoreJia Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.P8

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ] {X : Model q ℓ} {a : ℝ} {ρ : ZMod q}

/-- a half-full subgroup dominates a minimal one -/
theorem exists_min_half (hH : ∃ H : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H ∧
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H ∧ ∃ y, HalfFull (lift X) a X.d H y) :
    ∃ H : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H ∧
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H ∧ (∃ y, HalfFull (lift X) a X.d H y) ∧
      ∀ K : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ K →
        ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ K → (∃ y, HalfFull (lift X) a X.d K y) → H.index ≤ K.index := by
  let P : ℕ → Prop := fun n => ∃ H : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H ∧
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H ∧ (∃ y, HalfFull (lift X) a X.d H y) ∧ H.index = n
  have hP : ∃ n, P n := by
    obtain ⟨H, h1, h2, h3⟩ := hH
    exact ⟨_, H, h1, h2, h3, rfl⟩
  obtain ⟨H, h1, h2, h3, h4⟩ := Nat.find_spec hP
  exact ⟨H, h1, h2, h3, fun K k1 k2 k3 => h4 ▸ Nat.find_min' hP ⟨K, k1, k2, k3, rfl⟩⟩

theorem allowed_lt21 : ∀ n < 21, allowedI n 7 3 = true →
    n = 8 ∨ n = 9 ∨ n = 2 * 7 ∨ n = 16 ∨ n = 18 ∨ n.Prime := by decide +kernel

theorem allowed_lt24 : ∀ n < 24, allowedI n 11 3 = true →
    n = 8 ∨ n = 9 ∨ n = 16 ∨ n = 18 ∨ n = 2 * 11 ∨ n.Prime := by decide +kernel

/-- **`hQ0`, `ℓ ≥ 7`**: index `≥ 21` -/
theorem hQ0_seven (R : RC X a ρ) (hℓ : 7 ≤ ℓ) (hd7 : 1 / 7 ≤ X.d) (hd3 : X.d ≤ 1 / 3)
    (H : AddSubgroup (ZMod q × ZMod ℓ)) (hσ : ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H)
    (hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H) (y) (hy : HalfFull (lift X) a X.d H y) : 21 ≤ H.index := by
  obtain ⟨M, m1, m2, ⟨z, hz⟩, hmin⟩ := exists_min_half ⟨H, hσ, hν, y, hy⟩
  refine le_trans ?_ (hmin H hσ hν ⟨y, hy⟩)
  by_contra hlt
  have h1 := idx_allowed X R.unpaid R.div (L := 7) (h' := 3) hℓ le_rfl le_rfl (by push_cast; linarith) M m2
  have h2 := smallidx R hℓ hd7 hd3 M m1 m2 z hz
    (fun K k1 k2 hlt k hk => absurd (hmin K k1 k2 ⟨k, hk⟩) (by omega))
  rcases allowed_lt21 _ (by omega) h1 with h | h | h | h | h | h
  · exact h2.1 h
  · exact h2.2.1 h
  · exact doubleprime R hd3 (Or.inl rfl) M m1 m2 h z hz
  · exact h2.2.2.1 h
  · exact h2.2.2.2 h
  · exact primeidx X R.ha R.had R.root R.top hd3 R.div M m1 m2 h z hz

/-- a model prime `> 7` is `≥ 11` -/
theorem ell_ge (X : Model q ℓ) (hℓ : 8 ≤ ℓ) : 11 ≤ ℓ := by
  by_contra h
  have := X.prime
  interval_cases ℓ <;> revert this <;> decide

/-- **`hQ0`, `ℓ > 7`**: index `≥ 24` -/
theorem hQ0_big (R : RC X a ρ) (hℓ : 8 ≤ ℓ) (hd7 : 1 / 7 ≤ X.d) (hd3 : X.d ≤ 1 / 3)
    (H : AddSubgroup (ZMod q × ZMod ℓ)) (hσ : ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H)
    (hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H) (y) (hy : HalfFull (lift X) a X.d H y) : 24 ≤ H.index := by
  have hℓ11 := ell_ge X hℓ
  obtain ⟨M, m1, m2, ⟨z, hz⟩, hmin⟩ := exists_min_half ⟨H, hσ, hν, y, hy⟩
  refine le_trans ?_ (hmin H hσ hν ⟨y, hy⟩)
  by_contra hlt
  have h1 := idx_allowed X R.unpaid R.div (L := 11) (h' := 3) hℓ11 (by norm_num) le_rfl
    (by push_cast; linarith) M m2
  have h2 := smallidx R (by omega) hd7 hd3 M m1 m2 z hz
    (fun K k1 k2 hlt k hk => absurd (hmin K k1 k2 ⟨k, hk⟩) (by omega))
  rcases allowed_lt24 _ (by omega) h1 with h | h | h | h | h | h
  · exact h2.1 h
  · exact h2.2.1 h
  · exact h2.2.2.1 h
  · exact h2.2.2.2 h
  · exact doubleprime R hd3 (Or.inr rfl) M m1 m2 h z hz
  · exact primeidx X R.ha R.had R.root R.top hd3 R.div M m1 m2 h z hz

/-- **hypothesis `hQ0` of `Low.unirec_red`/`Low.unirec_full`**, for every row with `Q₀ ≠ 25` -/
theorem hQ0_row (R : RC X a ρ) {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR) (hx25 : x.1.1 ≠ 25)
    (hd1 : (x.2.1.1 : ℝ) ≤ X.d) (hd2 : X.d ≤ (x.2.1.2 : ℝ)) (hl1 : x.2.2.1 ≤ ℓ) :
    ∀ H : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H →
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H → ∀ y, HalfFull (lift X) a X.d H y → x.1.1 ≤ H.index := by
  intro H hσ hν y hy
  simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hx25 | norm_num at hd1 hd2 hl1 ⊢
  · exact le_trans (by norm_num) (hQ0_big R hl1 (by linarith) (by linarith) H hσ hν y hy)
  · exact le_trans (by norm_num) (hQ0_big R hl1 (by linarith) (by linarith) H hσ hν y hy)
  · exact le_trans (by norm_num) (hQ0_seven R hl1 (by linarith) (by linarith) H hσ hν y hy)
  · exact le_trans (by norm_num) (hQ0_seven R hl1 (by linarith) (by linarith) H hσ hν y hy)
  · exact le_trans (by norm_num) (hQ0_seven R hl1 (by linarith) (by linarith) H hσ hν y hy)
  · exact hQ0_big R (by omega) (by linarith) (by linarith) H hσ hν y hy
  · exact hQ0_big R (by omega) (by linarith) (by linarith) H hσ hν y hy
  · exact hQ0_big R (by omega) (by linarith) (by linarith) H hσ hν y hy
  · exact hQ0_big R (by omega) (by linarith) (by linarith) H hσ hν y hy

/-! ### from `Shortcut.W8.Reduced` -/

omit [NeZero ℓ] in
/-- the clauses of an unpaid reduced model -/
theorem RC.of_reduced (hR : Shortcut.W8.Reduced X) (hu : ¬ X.Paid) : ∃ a ρ, RC X a ρ := by
  obtain ⟨a, ρ, h1, h2, h3, h4⟩ := hR.clock
  exact ⟨a, ρ, hu, fun p hp hpq => (hR.primes p hp hpq).2, hR.zero_time, h1, h2, h3, h4, hR.top_pos⟩

omit [NeZero ℓ] in
/-- `d ≤ 1/3` forces `ℓ ≥ 7` in a reduced model -/
theorem ell_ge_seven (hR : Shortcut.W8.Reduced X) (hd3 : X.d ≤ 1 / 3) : 7 ≤ ℓ := by
  have hc := hR.cutoff_gt
  have h5 := X.large
  by_contra h
  have hℓ : ℓ = 5 ∨ ℓ = 6 := by omega
  rcases hℓ with rfl | rfl
  · norm_num at hc; linarith
  · exact absurd X.prime (by norm_num)


/-- one row of `prop:cj-unirec`, with `hQ0` discharged -/
theorem row_paid (hR : Shortcut.W8.Reduced X) {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR)
    (hx25 : x.1.1 ≠ 25) (hd1 : (x.2.1.1 : ℝ) ≤ X.d) (hd2 : X.d ≤ (x.2.1.2 : ℝ)) (hl1 : x.2.2.1 ≤ ℓ)
    (hl2 : x.2.2.2 = 0 ∨ ℓ ≤ x.2.2.2) : X.Paid := by
  by_contra hu
  obtain ⟨a, ρ, R⟩ := RC.of_reduced hR hu
  exact hu (unirec_red X R.div R.z0 hR.generates R.ha R.had R.root R.least R.top hx hd1 hd2 hl1 hl2
    (hQ0_row R hx hx25 hd1 hd2 hl1))

/-- **the window `1/6 ≤ d ≤ 73/252`** (`prop:cj-merge`, middle range) -/
theorem window_mid (hR : Shortcut.W8.Reduced X) (hd1 : 1 / 6 ≤ X.d) (hd2 : X.d ≤ 73 / 252) : X.Paid := by
  have hℓ7 := ell_ge_seven hR (by linarith)
  rcases hℓ7.eq_or_lt with h7 | h8
  · -- `ℓ = 7`, so `d > 1/5`
    have hc := hR.cutoff_gt
    have h5 : 1 / 5 < X.d := by
      have e : ((ℓ - 2 : ℕ) : ℝ) = 5 := by rw [← h7]; norm_num
      rwa [e] at hc
    rcases le_total X.d (1 / 4) with h | h
    · rcases le_total X.d (2 / 9) with h' | h'
      · exact row_paid hR (x := ((14, 9/2, 1/6, 7), (1/5, 2/9), (7, 7))) (by simp [rowsR]) (by norm_num)
          (by push_cast; linarith) (by push_cast; linarith) hℓ7 (Or.inr h7.symm.le)
      · exact row_paid hR (x := ((14, 4, 5/28, 7), (2/9, 1/4), (7, 7))) (by simp [rowsR]) (by norm_num)
          (by push_cast; linarith) (by push_cast; linarith) hℓ7 (Or.inr h7.symm.le)
    · exact row_paid hR (x := ((14, 252/73, 4/21, 7), (1/4, 73/252), (7, 7))) (by simp [rowsR]) (by norm_num)
        (by push_cast; linarith) (by push_cast; linarith) hℓ7 (Or.inr h7.symm.le)
  · have h11 := ell_ge X h8
    rcases le_total X.d (1 / 5) with h | h
    · exact row_paid hR (x := ((24, 42/8, 1/8, 11), (1/6, 1/5), (8, 0))) (by simp [rowsR]) (by norm_num)
        (by push_cast; linarith) (by push_cast; linarith) h8 (Or.inl rfl)
    rcases le_total X.d (1 / 4) with h' | h'
    · have hℓ : ℓ = 11 ∨ ℓ = 13 ∨ 17 ≤ ℓ := by
        by_contra hcon
        have hp := X.prime
        have : ℓ = 12 ∨ ℓ = 14 ∨ ℓ = 15 ∨ ℓ = 16 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> exact absurd hp (by norm_num)
      rcases hℓ with h1 | h1 | h1
      · exact row_paid hR (x := ((24, 17/4, 3/20, 11), (1/5, 1/4), (11, 11))) (by simp [rowsR]) (by norm_num)
          (by push_cast; linarith) (by push_cast; linarith) h1.symm.le (Or.inr h1.le)
      · exact row_paid hR (x := ((24, 175/41, 6/41, 13), (1/5, 1/4), (13, 13))) (by simp [rowsR]) (by norm_num)
          (by push_cast; linarith) (by push_cast; linarith) h1.symm.le (Or.inr h1.le)
      · exact row_paid hR (x := ((24, 30/7, 1/7, 17), (1/5, 1/4), (17, 0))) (by simp [rowsR]) (by norm_num)
          (by push_cast; linarith) (by push_cast; linarith) h1 (Or.inl rfl)
    rcases le_total X.d (2 / 7) with h2 | h2
    · exact row_paid hR (x := ((22, 7/2, 14/79, 11), (1/4, 2/7), (8, 0))) (by simp [rowsR]) (by norm_num)
        (by push_cast; linarith) (by push_cast; linarith) h8 (Or.inl rfl)
    · exact row_paid hR (x := ((22, 252/73, 27/146, 11), (2/7, 73/252), (8, 0))) (by simp [rowsR]) (by norm_num)
        (by push_cast; linarith) (by push_cast; linarith) h8 (Or.inl rfl)

/-- **the window `1/8 ≤ d ≤ 1/6`, conditional**: `hlow` (no half-full index `≤ 24`) is the part of `prop:cj-lowcut`
used in `prop:cj-merge` (which excludes all indices `≤ 27` there) -/
theorem window_low_cond (hR : Shortcut.W8.Reduced X) (hd1 : 1 / 8 ≤ X.d) (hd2 : X.d ≤ 1 / 6)
    (hlow : ∀ a ρ, RC X a ρ → ∀ H : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H →
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H → ∀ y, HalfFull (lift X) a X.d H y → 25 ≤ H.index) : X.Paid := by
  by_contra hu
  obtain ⟨a, ρ, R⟩ := RC.of_reduced hR hu
  have hc := hR.cutoff_gt
  have h8 : 8 ≤ ℓ := by
    have h7 := ell_ge_seven hR (by linarith)
    by_contra h
    have : ℓ = 7 := by omega
    have e : ((ℓ - 2 : ℕ) : ℝ) = 5 := by rw [this]; norm_num
    rw [e] at hc; linarith
  rcases le_total X.d (1 / 7) with h | h
  · exact hu (unirec_red X R.div R.z0 hR.generates R.ha R.had R.root R.least R.top
      (x := ((25, 72/10, 1/10, 11), (1/8, 1/7), (8, 0))) (by simp [rowsR])
      (by push_cast; linarith) (by push_cast; linarith) h8 (Or.inl rfl) (hlow a ρ R))
  · exact hu (unirec_red X R.div R.z0 hR.generates R.ha R.had R.root R.least R.top
      (x := ((25, 56/9, 1/9, 11), (1/7, 1/6), (8, 0))) (by simp [rowsR])
      (by push_cast; linarith) (by push_cast; linarith) h8 (Or.inl rfl) (hlow a ρ R))

/-- **third window, `ℓ = 7`** (8.184): `73/252 ≤ d < 1/3` -/
theorem third_seven (hR : Shortcut.W8.Reduced X) (hℓ : ℓ = 7) (hd1 : 73 / 252 ≤ X.d) (hd2 : X.d < 1 / 3) :
    X.Paid := by
  by_contra hu
  obtain ⟨a, ρ, R⟩ := RC.of_reduced hR hu
  exact hu (unirec_ell7_paid X hℓ R.div R.z0 R.ha R.had R.root R.least R.top hd1 hd2 fun H hσ hν y hy =>
    le_trans (by norm_num) (hQ0_seven R hℓ.ge (by linarith) hd2.le H hσ hν y hy))

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.window_mid
#print axioms Shortcut.W8T.Model.third_seven
