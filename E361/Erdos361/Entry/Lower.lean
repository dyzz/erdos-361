module
public import Erdos361.Entry.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section


/-!
# Unconditional lower bound `G(n, ⌊dn⌋) ≥ (S(d) - ε) n`

The discrete construction is the integer trace of the scalar band system `gamma k`:
`A = {x ≤ dn : x / n ∈ gamma k}`.  Everything here is proved; no entry-reduction
hypothesis is used.
-/
noncomputable section
open MeasureTheory Set
namespace Erdos361.Entry
open Erdos361.W0Contract Erdos361.W0Foundations

theorem gamma_add {k : ℕ} {s t : ℝ} (hs : s ∈ gamma k) (ht : t ∈ gamma k) :
    s + t ∈ gamma k := by
  simp only [gamma, mem_iUnion, mem_Ioo] at hs ht ⊢
  obtain ⟨i, hi1, hi2⟩ := hs
  obtain ⟨j, hj1, hj2⟩ := ht
  refine ⟨i + j + 1, ?_, ?_⟩
  · have e : (((i + j + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 2)
        = ((i : ℝ) + 1) / ((k : ℝ) + 2) + ((j : ℝ) + 1) / ((k : ℝ) + 2) := by
      push_cast; ring
    rw [e]; linarith
  · have e : (((i + j + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)
        = ((i : ℝ) + 1) / ((k : ℝ) + 1) + ((j : ℝ) + 1) / ((k : ℝ) + 1) := by
      push_cast; ring
    rw [e]; linarith

theorem one_notMem_gamma (k : ℕ) : (1 : ℝ) ∉ gamma k := by
  simp only [gamma, mem_iUnion, mem_Ioo, not_exists, not_and]
  intro j h1 h2
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_lt_one hk2] at h1
  rw [one_lt_div hk1] at h2
  have a : j + 1 < k + 2 := by exact_mod_cast h1
  have b : k + 1 < j + 1 := by exact_mod_cast h2
  omega

/-- Integers whose rescaling by `n` lies in `gamma k`, together with `0`. -/
def gammaMonoid (k n : ℕ) : AddSubmonoid ℕ where
  carrier := {x | x = 0 ∨ ((x : ℝ) / n) ∈ gamma k}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | ha) (rfl | hb)
    · left; rfl
    · right; simpa using hb
    · right; simpa using ha
    · right
      have e : (((a + b : ℕ) : ℝ) / n) = (a : ℝ) / n + (b : ℝ) / n := by
        push_cast; ring
      rw [e]
      exact gamma_add ha hb

/-- The integer trace of `gamma k` at scale `n`, truncated at `m`. -/
def gammaSet (k n m : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun x => ((x : ℝ) / n) ∈ gamma k) (Classical.decPred _) (Finset.Icc 1 m)

theorem mem_gammaSet {k n m x : ℕ} :
    x ∈ gammaSet k n m ↔ (1 ≤ x ∧ x ≤ m) ∧ ((x : ℝ) / n) ∈ gamma k := by
  classical
  simp [gammaSet]

theorem gammaSet_gAdm (k : ℕ) {n : ℕ} (hn : 0 < n) (m : ℕ) : GAdm n m (gammaSet k n m) := by
  refine ⟨fun x hx => Finset.mem_Icc.mpr (mem_gammaSet.mp hx).1, fun hmem => ?_⟩
  have hle : AddSubmonoid.closure (gammaSet k n m : Set ℕ) ≤ gammaMonoid k n := by
    rw [AddSubmonoid.closure_le]
    intro x hx
    exact Or.inr (mem_gammaSet.mp hx).2
  rcases hle hmem with h0 | h1
  · omega
  · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [div_self hnR] at h1
    exact one_notMem_gamma k h1

/-- Discretization: the mass of `gamma k` up to `d` is at most the density of its integer
trace plus a boundary error `(k + 2) / n`. -/
theorem mass_le_card (k : ℕ) {n : ℕ} (hn : 0 < n) {d : ℝ} (hd1 : d ≤ 1) :
    intervalMass (gamma k) d ≤ (((gammaSet k n ⌊d * n⌋₊).card : ℝ) + k + 2) / n := by
  set A := gammaSet k n ⌊d * n⌋₊ with hA
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcover : gamma k ∩ Icc 0 d ⊆
      ((⋃ x ∈ A, Ioc (((x : ℝ) - 1) / n) ((x : ℝ) / n)) ∪
        (⋃ j ∈ Finset.range (k + 1),
          Ioc (((j : ℝ) + 1) / ((k : ℝ) + 1) - 1 / n) (((j : ℝ) + 1) / ((k : ℝ) + 1)))) ∪
        Ioc (d - 1 / n) d := by
    rintro t ⟨htg, -, htd⟩
    have htg' := htg
    simp only [gamma, mem_iUnion, mem_Ioo] at htg'
    obtain ⟨j, hj1, hj2⟩ := htg'
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have htpos : 0 < t := lt_of_le_of_lt (by positivity) hj1
    have htn : 0 < t * n := mul_pos htpos hnR
    set x := ⌈t * n⌉₊ with hx
    have hx_ge : t * n ≤ x := Nat.le_ceil _
    have hx_lt : (x : ℝ) < t * n + 1 := Nat.ceil_lt_add_one htn.le
    have hxpos : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      rw [h0] at hx_ge
      norm_num at hx_ge
      linarith)
    have h_t_le : t ≤ (x : ℝ) / n := by rw [le_div_iff₀ hnR]; exact hx_ge
    have e1 : ((x : ℝ) - 1) / n = (x : ℝ) / n - 1 / n := by ring
    have h_lt_t : ((x : ℝ) - 1) / n < t := by rw [div_lt_iff₀ hnR]; linarith
    by_cases hb : (x : ℝ) / n < ((j : ℝ) + 1) / ((k : ℝ) + 1)
    · by_cases hm : x ≤ ⌊d * n⌋₊
      · left; left
        simp only [mem_iUnion]
        refine ⟨x, ?_, h_lt_t, h_t_le⟩
        rw [hA, mem_gammaSet]
        refine ⟨⟨hxpos, hm⟩, ?_⟩
        simp only [gamma, mem_iUnion, mem_Ioo]
        exact ⟨j, lt_of_lt_of_le hj1 h_t_le, hb⟩
      · right
        have hdx : d * n < x := Nat.lt_of_floor_lt (not_le.mp hm)
        have hdx' : d < (x : ℝ) / n := by rw [lt_div_iff₀ hnR]; exact hdx
        exact ⟨by rw [e1] at h_lt_t; linarith, htd⟩
    · left; right
      have hjk : j < k + 1 := by
        have h1 : ((j : ℝ) + 1) / ((k : ℝ) + 2) < 1 := lt_of_lt_of_le hj1 (htd.trans hd1)
        rw [div_lt_one hk2] at h1
        have : j + 1 < k + 2 := by exact_mod_cast h1
        omega
      simp only [mem_iUnion]
      refine ⟨j, Finset.mem_range.mpr hjk, ?_, hj2.le⟩
      rw [e1] at h_lt_t
      linarith [not_lt.mp hb]
  have hvol : volume (gamma k ∩ Icc 0 d) ≤ ENNReal.ofReal ((((A.card : ℝ) + k + 2)) / n) := by
    have h1 : volume (⋃ x ∈ A, Ioc (((x : ℝ) - 1) / n) ((x : ℝ) / n))
        ≤ (A.card : ENNReal) * ENNReal.ofReal (1 / (n : ℝ)) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      have : ∀ x ∈ A, volume (Ioc (((x : ℝ) - 1) / n) ((x : ℝ) / n))
          ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
        intro x _
        rw [Real.volume_Ioc]
        apply ENNReal.ofReal_le_ofReal
        apply le_of_eq; ring
      calc _ ≤ ∑ _x ∈ A, ENNReal.ofReal (1 / (n : ℝ)) := Finset.sum_le_sum this
        _ = _ := by simp
    have h2 : volume (⋃ j ∈ Finset.range (k + 1),
          Ioc (((j : ℝ) + 1) / ((k : ℝ) + 1) - 1 / n) (((j : ℝ) + 1) / ((k : ℝ) + 1)))
        ≤ ((k + 1 : ℕ) : ENNReal) * ENNReal.ofReal (1 / (n : ℝ)) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      have : ∀ j ∈ Finset.range (k + 1),
          volume (Ioc (((j : ℝ) + 1) / ((k : ℝ) + 1) - 1 / n) (((j : ℝ) + 1) / ((k : ℝ) + 1)))
          ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
        intro j _
        rw [Real.volume_Ioc]
        apply ENNReal.ofReal_le_ofReal
        apply le_of_eq; ring
      calc _ ≤ ∑ _j ∈ Finset.range (k + 1), ENNReal.ofReal (1 / (n : ℝ)) :=
            Finset.sum_le_sum this
        _ = _ := by simp
    have h3 : volume (Ioc (d - 1 / n) d) ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
      rw [Real.volume_Ioc]
      apply ENNReal.ofReal_le_ofReal
      apply le_of_eq; ring
    have hinv : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    calc volume (gamma k ∩ Icc 0 d) ≤ _ := measure_mono hcover
      _ ≤ (A.card : ENNReal) * ENNReal.ofReal (1 / (n : ℝ))
            + ((k + 1 : ℕ) : ENNReal) * ENNReal.ofReal (1 / (n : ℝ))
            + ENNReal.ofReal (1 / (n : ℝ)) :=
          (measure_union_le _ _).trans
            (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) h3)
      _ = ENNReal.ofReal ((((A.card : ℝ) + k + 2)) / n) := by
          rw [← ENNReal.ofReal_natCast A.card, ← ENNReal.ofReal_natCast (k + 1),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          push_cast
          ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol

/-- **Unconditional lower bound.**  For every `d ≤ 1` and `ε > 0`, all large `n` satisfy
`(S(d) - ε) n ≤ G(n, ⌊dn⌋)`. -/
theorem G_lower {d : ℝ} (hd1 : d ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n → (envelope d - ε) * n ≤ G n ⌊d * n⌋₊ := by
  have hne : (Set.range fun k : ℕ => intervalMass (gamma k) d).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup hne
    (show envelope d - ε / 2 < sSup _ by unfold envelope; linarith)
  refine ⟨max 1 ⌈2 * ((k : ℝ) + 2) / ε⌉₊, fun n hn => ?_⟩
  have hn1 : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_left _ _).trans hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnbig : 2 * ((k : ℝ) + 2) / ε ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hmass := mass_le_card k hn1 hd1
  have hG : ((gammaSet k n ⌊d * n⌋₊).card : ℝ) ≤ G n ⌊d * n⌋₊ := by
    exact_mod_cast le_G (gammaSet_gAdm k hn1 _)
  rw [le_div_iff₀ hnR] at hmass
  rw [div_le_iff₀ hε] at hnbig
  nlinarith


end Erdos361.Entry
