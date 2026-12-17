module
public import Erdos361.Entry.Unified.Bridges
public import Erdos361.W0.EnvelopeLower

@[expose] public section


/-!
# `CandidateLowerBound`: matching constructions for all three families

* multiples of a nondivisor `q` give `d / q`;
* the mod-`p` staircase gives `stair p d` for primes `p ∤ n`, with error `2p / n`;
* for large `p`, `stair p d ≤ d² / 2 + 1 / p ≤ S(d) + 1 / p`, and `S(d)` is reached by
  the interval staircase (`G_lower`).
-/
noncomputable section
open Finset
namespace Erdos361.Unified
open Erdos361.Final Erdos361.Entry Erdos361.W0Contract Erdos361.W0Foundations

/-- Every block of `p` consecutive integers contains a solution of `p ∣ x + c`. -/
theorem card_class_ge (p a b c : ℕ) (hp : 0 < p) :
    (b - a) / p ≤ ((Ioc a b).filter (fun x => p ∣ x + c)).card := by
  have h := card_le_card_of_injOn (s := range ((b - a) / p))
    (t := (Ioc a b).filter (fun x => p ∣ x + c))
    (fun t => a + t * p + (p - (a + c) % p)) ?_ ?_
  · simpa using h
  · intro t ht
    have ht' : t + 1 ≤ (b - a) / p := mem_range.mp ht
    have h1 : (t + 1) * p ≤ b - a := (Nat.le_div_iff_mul_le hp).mp ht'
    have h2 : (t + 1) * p = t * p + p := by ring
    have hs : (a + c) % p < p := Nat.mod_lt _ hp
    have hdm := Nat.div_add_mod (a + c) p
    simp only [coe_filter, Set.mem_setOf_eq, mem_Ioc]
    refine ⟨⟨by omega, by omega⟩, ⟨(a + c) / p + t + 1, ?_⟩⟩
    rw [show p * ((a + c) / p + t + 1) = p * ((a + c) / p) + t * p + p by ring]
    omega
  · intro t _ t' _ h
    simp only at h
    have : t * p = t' * p := by omega
    exact Nat.eq_of_mul_eq_mul_right hp this

theorem natDiv_cast_gt (x p : ℕ) (hp : 0 < p) : (x : ℝ) / p - 1 < ((x / p : ℕ) : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 := Nat.div_add_mod x p
  have h2 := Nat.mod_lt x hp
  have h3 : x < p * (x / p) + p := by omega
  have h4 : (x : ℝ) < p * ((x / p : ℕ) : ℝ) + p := by exact_mod_cast h3
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hpR]
  nlinarith only [h4]

/-! ## Multiples of a nondivisor -/

theorem G_ge_multiples {q n : ℕ} (hq : 0 < q) (hqn : ¬ q ∣ n) (m : ℕ) : m / q ≤ G n m := by
  classical
  set A := (Ioc 0 m).filter (fun x => q ∣ x + 0) with hA
  have hadm : GAdm n m A := by
    refine ⟨fun x hx => ?_, fun hmem => ?_⟩
    · have := mem_Ioc.mp (mem_filter.mp hx).1
      exact mem_Icc.mpr ⟨by omega, this.2⟩
    · let T : AddSubmonoid ℕ :=
        { carrier := {y | q ∣ y}
          zero_mem' := dvd_zero q
          add_mem' := fun ha hb => dvd_add ha hb }
      have hle : AddSubmonoid.closure (A : Set ℕ) ≤ T := by
        rw [AddSubmonoid.closure_le]
        intro x hx
        exact (by simpa using (mem_filter.mp hx).2 : q ∣ x)
      exact hqn (hle hmem)
  have h := card_class_ge q 0 m 0 hq
  simp only [Nat.sub_zero] at h
  exact h.trans (le_G hadm)

/-! ## The mod-`p` staircase -/

/-- Integer staircase `⟨p, r⟩`: level `j` is the class `x ≡ -j n (mod p)` above `j n / (p-1)`. -/
def stairSet (p n m : ℕ) : Finset ℕ :=
  (Icc 1 m).filter (fun x => ∃ j, j < p - 1 ∧ p ∣ x + j * n ∧ j * n < (p - 1) * x)

theorem mem_stairSet {p n m x : ℕ} : x ∈ stairSet p n m ↔
    (1 ≤ x ∧ x ≤ m) ∧ ∃ j, j < p - 1 ∧ p ∣ x + j * n ∧ j * n < (p - 1) * x := by
  unfold stairSet
  rw [mem_filter, mem_Icc]

theorem stairSet_gAdm {p n : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) (hn : 0 < n) (m : ℕ) :
    GAdm n m (stairSet p n m) := by
  refine ⟨fun x hx => mem_Icc.mpr (mem_stairSet.mp hx).1, fun hmem => ?_⟩
  let T : AddSubmonoid ℕ :=
    { carrier := {y | ∃ J, p ∣ y + J * n ∧ ((y = 0 ∧ J = 0) ∨ J * n < (p - 1) * y)}
      zero_mem' := ⟨0, by simp, Or.inl ⟨rfl, rfl⟩⟩
      add_mem' := by
        rintro y y' ⟨J, hd, hc⟩ ⟨J', hd', hc'⟩
        refine ⟨J + J', ?_, ?_⟩
        · have e : y + y' + (J + J') * n = (y + J * n) + (y' + J' * n) := by ring
          rw [e]; exact dvd_add hd hd'
        · have e1 : (J + J') * n = J * n + J' * n := by ring
          have e2 : (p - 1) * (y + y') = (p - 1) * y + (p - 1) * y' := by ring
          rcases hc with ⟨rfl, rfl⟩ | hc <;> rcases hc' with ⟨rfl, rfl⟩ | hc'
          · exact Or.inl ⟨rfl, rfl⟩
          · right; simpa using hc'
          · right; simpa using hc
          · right; rw [e1, e2]; omega }
  have hle : AddSubmonoid.closure (stairSet p n m : Set ℕ) ≤ T := by
    rw [AddSubmonoid.closure_le]
    intro x hx
    obtain ⟨-, j, -, hj2, hj3⟩ := mem_stairSet.mp hx
    exact ⟨j, hj2, Or.inr hj3⟩
  obtain ⟨J, hd, hc⟩ := hle hmem
  have e : n + J * n = (J + 1) * n := by ring
  rw [e] at hd
  have hJ : p ∣ J + 1 := (hp.dvd_mul.mp hd).resolve_right hpn
  have hpJ : p ≤ J + 1 := Nat.le_of_dvd (by omega) hJ
  rcases hc with ⟨h0, -⟩ | hc
  · omega
  · have : (p - 1) * n ≤ J * n := Nat.mul_le_mul_right n (by omega)
    omega

theorem stairSet_card_ge {p n : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) (m : ℕ) :
    ∑ j ∈ range (p - 1), (m - j * n / (p - 1)) / p ≤ (stairSet p n m).card := by
  classical
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  set piece : ℕ → Finset ℕ := fun j =>
    (Ioc (j * n / (p - 1)) m).filter (fun x => p ∣ x + j * n) with hpiece
  have hsub : (range (p - 1)).biUnion piece ⊆ stairSet p n m := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hxj
    have hx3 := mem_Ioc.mp hx1
    have hlt : j * n < x * (p - 1) := (Nat.div_lt_iff_lt_mul hp1).mp hx3.1
    have hx0 : 1 ≤ x := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hx3.1)
    exact mem_stairSet.mpr ⟨⟨hx0, hx3.2⟩, j, mem_range.mp hj, hx2,
      by rw [mul_comm (p - 1) x]; exact hlt⟩
  have hdisj : (range (p - 1) : Set ℕ).PairwiseDisjoint piece := by
    intro j hj j' hj' hne
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hx').2
    have hj1 : j < p - 1 := mem_range.mp hj
    have hj1' : j' < p - 1 := mem_range.mp hj'
    have key : ∀ a b : ℕ, a < b → b < p - 1 → p ∣ x + a * n → p ∣ x + b * n → False := by
      intro a b hab hb ha1 hb1
      have h3 : p ∣ (x + b * n) - (x + a * n) := Nat.dvd_sub hb1 ha1
      have e : (x + b * n) - (x + a * n) = (b - a) * n := by
        rw [Nat.sub_mul]; omega
      rw [e] at h3
      have h4 : p ∣ b - a := (hp.dvd_mul.mp h3).resolve_right hpn
      have := Nat.le_of_dvd (by omega) h4
      omega
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key j j' h hj1' h1 h2
    · exact key j' j h hj1 h2 h1
  calc ∑ j ∈ range (p - 1), (m - j * n / (p - 1)) / p
      ≤ ∑ j ∈ range (p - 1), (piece j).card :=
        sum_le_sum fun j _ => card_class_ge p _ m (j * n) hp.pos
    _ = ((range (p - 1)).biUnion piece).card := (card_biUnion hdisj).symm
    _ ≤ _ := card_le_card hsub

/-- The staircase reaches `stair p d` up to `2p / n`. -/
theorem stair_le_gNorm {p n : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) (hn : 0 < n) (d : ℝ) : stair p d ≤ gNorm d n + 2 * p / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hNR : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hp1
  set m := ⌊d * n⌋₊ with hm
  have hm_gt : d * n < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcard := stairSet_card_ge hp hpn m (n := n)
  have hG : ((stairSet p n m).card : ℝ) ≤ G n m := by
    exact_mod_cast le_G (stairSet_gAdm hp hpn hn m)
  have hterm : ∀ j ∈ range (p - 1),
      n * (max 0 (d - (j : ℝ) / ((p - 1 : ℕ) : ℝ)) / p) - 2
        ≤ (((m - j * n / (p - 1)) / p : ℕ) : ℝ) := by
    intro j _
    have hnn : (0 : ℝ) ≤ (((m - j * n / (p - 1)) / p : ℕ) : ℝ) := Nat.cast_nonneg _
    rcases le_total (d - (j : ℝ) / ((p - 1 : ℕ) : ℝ)) 0 with h0 | h0
    · rw [max_eq_left h0]; simp; linarith only []
    · rw [max_eq_right h0]
      have h1 := natDiv_cast_gt (m - j * n / (p - 1)) p hp.pos
      have h2 : (m : ℝ) ≤ ((m - j * n / (p - 1) : ℕ) : ℝ) + ((j * n / (p - 1) : ℕ) : ℝ) := by
        exact_mod_cast (le_tsub_add : m ≤ m - j * n / (p - 1) + j * n / (p - 1))
      have h3 : ((j * n / (p - 1) : ℕ) : ℝ) ≤ ((j * n : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) :=
        Nat.cast_div_le
      push_cast at h3
      have h4 : ((m - j * n / (p - 1) : ℕ) : ℝ) / p
          ≥ (d * n - 1 - (j : ℝ) * n / ((p - 1 : ℕ) : ℝ)) / p := by
        apply div_le_div_of_nonneg_right _ hpR.le
        linarith only [h2, h3, hm_gt]
      have h5 : (n : ℝ) * ((d - (j : ℝ) / ((p - 1 : ℕ) : ℝ)) / p)
          = (d * n - (j : ℝ) * n / ((p - 1 : ℕ) : ℝ)) / p := by
        field_simp
      have h6 : (1 : ℝ) / p ≤ 1 := by
        rw [div_le_one hpR]; exact_mod_cast hp.pos
      have h7 : (d * n - 1 - (j : ℝ) * n / ((p - 1 : ℕ) : ℝ)) / p
          = (d * n - (j : ℝ) * n / ((p - 1 : ℕ) : ℝ)) / p - 1 / p := by ring
      linarith only [h1, h4, h5, h6, h7]
  have hsum : (n : ℝ) * stair p d - 2 * ((p - 1 : ℕ) : ℝ)
      ≤ ((∑ j ∈ range (p - 1), (m - j * n / (p - 1)) / p : ℕ) : ℝ) := by
    have h := sum_le_sum hterm
    rw [sum_sub_distrib, ← mul_sum] at h
    simp only [sum_const, card_range, nsmul_eq_mul] at h
    push_cast
    have e : (n : ℝ) * stair p d
        = n * ∑ j ∈ range (p - 1), max 0 (d - (j : ℝ) / ((p - 1 : ℕ) : ℝ)) / p := by
      unfold stair; rw [sum_div]
    rw [e]
    linarith only [h]
  have hcardR : ((∑ j ∈ range (p - 1), (m - j * n / (p - 1)) / p : ℕ) : ℝ)
      ≤ ((stairSet p n m).card : ℝ) := by exact_mod_cast hcard
  have hp1le : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  rw [gNorm_eq, ← hm]
  have e : (G n m : ℝ) / n + 2 * p / n = ((G n m : ℝ) + 2 * p) / n := by ring
  rw [e, le_div_iff₀ hnR]
  nlinarith only [hG, hcardR, hp1le, hsum]

/-! ## Large primes: comparison with the interval envelope -/

theorem sum_range_succ_real (r : ℕ) :
    ∑ i ∈ range r, ((i : ℝ) + 1) = (r : ℝ) * (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `S(d) ≥ d² / 2`. -/
theorem envelope_ge_half_sq {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) : d ^ 2 / 2 ≤ envelope d := by
  have key : ∀ k : ℕ, d ^ 2 / 2 - 1 / ((k : ℝ) + 2) ≤ envelope d := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    set r := ⌊((k : ℝ) + 1) * d⌋₊ with hr
    have hr_le : (r : ℝ) ≤ ((k : ℝ) + 1) * d := Nat.floor_le (by positivity)
    have hr_gt : ((k : ℝ) + 1) * d < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr_k : (r : ℝ) ≤ (k : ℝ) + 1 := hr_le.trans (by nlinarith only [hd1])
    have h := Erdos361.W0EnvelopeLower.intervals_le_envelope (n := r) k hd
      (fun i => ((i : ℝ) + 1) / ((k : ℝ) + 2)) (fun i => ((i : ℝ) + 1) / ((k : ℝ) + 1))
      (fun i => by positivity)
      (fun i => div_le_div_of_nonneg_left (by positivity) hk1 (by linarith only []))
      (fun i => by
        have hi : ((i : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast i.2
        rw [div_le_iff₀ hk1]; nlinarith only [hi, hr_le])
      (fun i => by
        intro t ht
        simp only [gamma, Set.mem_iUnion]
        exact ⟨i, ht⟩)
      (by
        have main : ∀ i j : Fin r, i < j →
            Disjoint (Set.Ioo (((i : ℝ) + 1) / ((k : ℝ) + 2)) (((i : ℝ) + 1) / ((k : ℝ) + 1)))
              (Set.Ioo (((j : ℝ) + 1) / ((k : ℝ) + 2)) (((j : ℝ) + 1) / ((k : ℝ) + 1))) := by
          intro i j hij
          rw [Set.disjoint_left]
          intro t ht ht'
          have hij' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
          have hi : ((i : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast i.2
          have hle : (((i : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) ≤ (((j : ℕ) : ℝ) + 1) / ((k : ℝ) + 2) := by
            rw [div_le_div_iff₀ hk1 hk2]; nlinarith only [hi, hij', hr_k]
          linarith only [ht.2, ht'.1, hle, ht, ht']
        intro i j hij
        rcases lt_or_gt_of_ne hij with h | h
        · exact main i j h
        · exact (main j i h).symm)
    have hsum : ∑ i : Fin r, (((i : ℝ) + 1) / ((k : ℝ) + 1) - ((i : ℝ) + 1) / ((k : ℝ) + 2))
        = (r : ℝ) * (r + 1) / 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      have e : ∀ i : Fin r, (((i : ℝ) + 1) / ((k : ℝ) + 1) - ((i : ℝ) + 1) / ((k : ℝ) + 2))
          = ((i : ℝ) + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        intro i; field_simp; ring
      simp_rw [e]
      rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1)) r,
        sum_range_succ_real]
    rw [hsum] at h
    refine le_trans ?_ h
    rw [le_div_iff₀ (by positivity), sub_mul]
    have e : 1 / ((k : ℝ) + 2) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) = (k : ℝ) + 1 := by
      field_simp
    rw [e]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    nlinarith only [mul_nonneg hr0 hr0, mul_nonneg hd hd, hd1, hr_gt, hr_le]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have h := key k
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have : 1 / ((k : ℝ) + 2) ≤ ε := by
    rw [div_le_iff₀ hk2]
    rw [div_lt_iff₀ hε] at hk
    nlinarith only [hk, hε]
  linarith only [h, this]

/-- `P_p(d) ≤ d² / 2 + 1 / p`, by telescoping squares. -/
theorem stair_le_quad {p : ℕ} (hp : 2 ≤ p) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    stair p d ≤ d ^ 2 / 2 + 1 / p := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hN1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p - 1)
  set Nr : ℝ := ((p - 1 : ℕ) : ℝ) with hNr
  have hNpos : (0 : ℝ) < Nr := by linarith only [hN1]
  have hNp : Nr + 1 = p := by
    rw [hNr]; exact_mod_cast (by omega : p - 1 + 1 = p)
  set f : ℕ → ℝ := fun j => Nr / 2 * (max 0 (d - ((j : ℝ) - 1) / Nr)) ^ 2 with hf
  have hstep : ∀ j ∈ range (p - 1), max 0 (d - (j : ℝ) / Nr) ≤ f j - f (j + 1) := by
    intro j _
    have e1 : d - ((j : ℝ) - 1) / Nr = (d - (j : ℝ) / Nr) + 1 / Nr := by ring
    have e2 : d - (((j + 1 : ℕ) : ℝ) - 1) / Nr = d - (j : ℝ) / Nr := by push_cast; ring_nf
    simp only [hf]
    rw [e2, e1]
    have hinv : (0 : ℝ) < 1 / Nr := by positivity
    rcases le_total (d - (j : ℝ) / Nr) 0 with h0 | h0
    · rw [max_eq_left h0]
      have : (0 : ℝ) ≤ Nr / 2 * (max 0 (d - (j : ℝ) / Nr + 1 / Nr)) ^ 2 := by positivity
      simpa using this
    · rw [max_eq_right h0, max_eq_right (by linarith only [h0, hinv])]
      have e3 : Nr / 2 * (d - (j : ℝ) / Nr + 1 / Nr) ^ 2 - Nr / 2 * (d - (j : ℝ) / Nr) ^ 2
          = (d - (j : ℝ) / Nr) + 1 / (2 * Nr) := by
        field_simp; ring
      have : (0 : ℝ) < 1 / (2 * Nr) := by positivity
      linarith only [e3, this]
  have htel : ∑ j ∈ range (p - 1), (f j - f (j + 1)) = f 0 - f (p - 1) :=
    Finset.sum_range_sub' f (p - 1)
  have hfN : 0 ≤ f (p - 1) := by simp only [hf]; positivity
  have hf0 : f 0 = Nr / 2 * (d + 1 / Nr) ^ 2 := by
    simp only [hf]
    have e : d - (((0 : ℕ) : ℝ) - 1) / Nr = d + 1 / Nr := by push_cast; ring
    rw [e, max_eq_right (by positivity)]
  have hsum : ∑ j ∈ range (p - 1), max 0 (d - (j : ℝ) / Nr) ≤ Nr / 2 * (d + 1 / Nr) ^ 2 := by
    calc _ ≤ ∑ j ∈ range (p - 1), (f j - f (j + 1)) := sum_le_sum hstep
      _ = f 0 - f (p - 1) := htel
      _ ≤ _ := by rw [hf0]; linarith only [hfN]
  have hexp : Nr / 2 * (d + 1 / Nr) ^ 2 = Nr * d ^ 2 / 2 + d + 1 / (2 * Nr) := by
    field_simp; ring
  have hsmall : 1 / (2 * Nr) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hN1]
  unfold stair
  rw [div_le_iff₀ hpR]
  have e : (d ^ 2 / 2 + 1 / (p : ℝ)) * p = d ^ 2 / 2 * p + 1 := by field_simp
  rw [e]
  have hd2 : 0 ≤ d ^ 2 := by positivity
  nlinarith only [hNp, hd1, hexp, hsmall, hsum]

/-! ## The contract -/

/-- `CandidateLowerBound`: `M′_n(d) ≤ G(n, ⌊dn⌋)/n + ε` for all large `n`. -/
theorem candidateLowerBound : CandidateLowerBound := by
  intro d hd hd2 ε hε
  obtain ⟨N1, hN1⟩ := G_lower (d := d) (by linarith only [hd, hd2]) (half_pos hε)
  set B : ℕ := ⌈2 / ε⌉₊ + 2 with hB
  have hBε : 2 / ε < B := by
    have := Nat.le_ceil (2 / ε)
    rw [hB]; push_cast; linarith only [hd, hd2, this]
  refine ⟨max N1 (⌈2 * (B : ℝ) / ε⌉₊ + 1), fun n hn hn0 => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnN1 : N1 ≤ n := (le_max_left _ _).trans hn
  have hnbig : 2 * (B : ℝ) / ε < n := by
    have h1 := Nat.le_ceil (2 * (B : ℝ) / ε)
    have h2 : ((⌈2 * (B : ℝ) / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (le_max_right _ _).trans hn
    push_cast at h2; linarith only [h1, h2, hd, hd2]
  have hBn : 2 * (B : ℝ) / n < ε := by
    rw [div_lt_iff₀ hε] at hnbig
    rw [div_lt_iff₀ hnR]; linarith only [hnbig]
  have hBR : (2 : ℝ) ≤ B := by rw [hB]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) ⌈2 / ε⌉₊]
  have hg0 : 0 ≤ gNorm d n := by rw [gNorm_eq]; positivity
  -- interval staircase
  have henv : envelope d ≤ gNorm d n + ε / 2 := by
    have h := hN1 n hnN1
    rw [gNorm_eq, ← sub_le_iff_le_add, le_div_iff₀ hnR]
    exact h
  -- multiples of the least nondivisor
  have hsnd : d / (snd n : ℝ) ≤ gNorm d n + ε := by
    obtain ⟨hq, hqn⟩ := snd_spec hn0
    set q := snd n with hqdef
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : ((⌊d * n⌋₊ / q : ℕ) : ℝ) ≤ G n ⌊d * n⌋₊ := by
      exact_mod_cast G_ge_multiples hq hqn _
    have h2 := natDiv_cast_gt ⌊d * n⌋₊ q hq
    have h3 : d * n < (⌊d * n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h4 : (d * n - 1) / q ≤ (⌊d * n⌋₊ : ℝ) / q :=
      div_le_div_of_nonneg_right (by linarith only [h3]) hqR.le
    have h5 : (d * n - 1) / q = n * (d / q) - 1 / q := by field_simp
    have h6 : (1 : ℝ) / q ≤ 1 := by rw [div_le_one hqR]; exact hq1
    have h7 : 2 / (n : ℝ) < ε := by
      have : 2 / (n : ℝ) ≤ 2 * (B : ℝ) / n := by
        apply div_le_div_of_nonneg_right _ hnR.le; linarith only [hBR, hd, hd2]
      linarith only [hBn, this]
    rw [div_lt_iff₀ hnR] at h7
    rw [gNorm_eq, ← sub_le_iff_le_add, le_div_iff₀ hnR]
    nlinarith only [h1, h2, h4, h5, h6, h7]
  -- staircases
  have hprime : primeEnvelope n d ≤ gNorm d n + ε := by
    refine csSup_le (primeValues_nonempty n d) ?_
    rintro x (rfl | ⟨p, hp, hpn, rfl⟩)
    · linarith only [hg0, hε]
    · by_cases hpB : B ≤ p
      · have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
        have h1 := stair_le_quad hp.two_le hd.le hd2
        have h2 := envelope_ge_half_sq hd.le (by linarith only [hd, hd2])
        have h3 : (1 : ℝ) / p ≤ ε / 2 := by
          have hBp : (B : ℝ) ≤ p := by exact_mod_cast hpB
          rw [div_le_iff₀ hpR]
          rw [div_lt_iff₀ hε] at hBε
          nlinarith only [hBp, hBε, hd, hd2, hε]
        linarith only [h1, h2, h3, henv]
      · have h1 := stair_le_gNorm hp hpn hn0 d
        have hpB' : (p : ℝ) ≤ B := by exact_mod_cast (not_le.mp hpB).le
        have h2 : 2 * (p : ℝ) / n ≤ 2 * (B : ℝ) / n :=
          div_le_div_of_nonneg_right (by linarith only [hpB']) hnR.le
        linarith only [h1, h2, hBn]
  unfold mPrime
  exact max_le hsnd (max_le hprime (by linarith only [henv, hε]))


end Erdos361.Unified
