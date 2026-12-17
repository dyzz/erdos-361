module
public import Shortcut.WIN.IndexAux
public import Shortcut.W8.Basic
public import Shortcut.W8LOW.Low.Rows
public import Shortcut.W8LOW.Low.Conductor
public import Shortcut.W8LOW.Cyc.CyclicOrdinary
public import Shortcut.W8LOW.Low.WinQuot
public import Shortcut.WIN.Ray.Main
public import Shortcut.W8LOW.Low.DenseModel
public import Shortcut.W8LOW.Low.Norm
public import Shortcut.W8LOW.Low.FamWord
public import Shortcut.WIN.Ray.RankBase
public import Shortcut.W8T.Model.SmallIdx

@[expose] public section

-- Shortcut.WIN.Prep
section
/-! # P6: ordinary window preprocessing (E361_Window §1)

* `radical_of_trunc`: it suffices to treat families whose positive times are `≥ ε > 0` and whose time `0`
  occurs only at label `0` (W8RED `trunc`);
* `clock_of_excess`: such a family with positive excess has a first clock `(a, σ)`, `a ≤ d`;
* `fmax_of_excess`: 8.36 (`Cyc.cyclic_ordinary_upper`) and the budget give `F(d) ≤ d/(n+1)`,
  hence every subgroup avoiding `ν` has index `≥ n+2` (`idx_of_excess`). -/

set_option autoImplicit false
open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract
namespace Shortcut.WIN.Prep
open Shortcut.WIN.Summit

/-- The radical statement for truncated families. -/
def RadicalTrunc : Prop :=
  ∀ (q : ℕ) [NeZero q] (ν : ZMod q) (A : ZMod q → Set ℝ), TargetAdmissible A ν → ν ≠ 0 →
    (∀ p : ℕ, p.Prime → p ∣ q → p ∣ ν.val) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ g t, t ∈ A g → 0 < t → ε ≤ t) → (∀ x, (0 : ℝ) ∈ A x → x = 0) →
    ∀ d : ℝ, 0 < d → d ≤ 1/3 → prefixMass A d ≤ cyclicCandidate q ν.val d

theorem radical_of_trunc (h : RadicalTrunc) : Radical := by
  intro q _ ν A hA hν rad d hd h3
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := Shortcut.W8.prefixMass_le_trunc_add A hε.le d
  have h2 := h q ν _ (Shortcut.W8.trunc_admissible hε.le hA) hν rad
    ⟨ε, hε, fun g t ht h0 => by
      rcases ht with ⟨-, ht⟩ | ⟨-, rfl⟩
      · exact ht
      · exact absurd h0 (lt_irrefl 0)⟩
    (Shortcut.W8.trunc_zero hε A) d hd h3
  linarith

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- The first clock of a truncated family with positive mass. -/
theorem clock_of_excess {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    (hε : ∃ ε : ℝ, 0 < ε ∧ ∀ g t, t ∈ Ω g → 0 < t → ε ≤ t) {d : ℝ}
    (hpos : 0 < prefixMass Ω d) :
    ∃ (a : ℝ) (σ : Q), Shortcut.W8LOW.Low.Clock Ω ν σ a d := by
  obtain ⟨ε, hε0, hεt⟩ := hε
  obtain ⟨g, t, ht, ht0, htd⟩ := Shortcut.W8LOW.Cond.prefix_positive_point Ω hpos
  rcases Shortcut.W8LOW.Cond.small_clocks_or_minimum Ω hΩ.closed ⟨g, t, ht0, ht⟩ with hs | hmin
  · obtain ⟨g', t', ht'0, ht'ε, ht'⟩ := hs ε hε0
    exact absurd (hεt g' t' ht' ht'0) (not_le.mpr ht'ε)
  · obtain ⟨a, σ, ha, haσ, hleast⟩ := hmin
    exact ⟨a, σ, ⟨hΩ, ha, (hleast g t ht ht0).trans htd, haσ, hleast⟩⟩

/-- `h(d) := sup_k (2(k+1)d-1)/((k+1)(k+2)) ≤ d/(n+1)` when `n d ≤ 1`. -/
theorem hd_le {n : ℕ} {d : ℝ} (hd : 0 < d) (hnd : (n : ℝ) * d ≤ 1) (k : ℕ) :
    (2 * ((k : ℝ) + 1) * d - 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ d / ((n : ℝ) + 1) := by
  have hk : (0 : ℝ) < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  rw [div_le_div_iff₀ hk (by positivity)]
  -- `d (k+1)(k-2n) + (n+1) ≥ 0`
  have key : 0 ≤ d * ((k : ℝ) + 1) * ((k : ℝ) - 2 * n) + ((n : ℝ) + 1) := by
    rcases le_total (2 * (n : ℝ)) k with h | h
    · have : 0 ≤ d * ((k : ℝ) + 1) * ((k : ℝ) - 2 * n) := by
        apply mul_nonneg (by positivity); linarith
      linarith
    · -- `(k+1)(2n-k) ≤ n(n+1)`
      have hz : ((n : ℤ) - k) ≤ ((n : ℤ) - k) ^ 2 := by
        rcases le_or_gt ((n : ℤ) - k) 0 with h' | h'
        · nlinarith
        · nlinarith
      have hz' : ((n : ℝ) - k) ≤ ((n : ℝ) - k) ^ 2 := by exact_mod_cast hz
      have h1 : ((k : ℝ) + 1) * (2 * n - k) ≤ (n : ℝ) * (n + 1) := by nlinarith
      have h2 : d * (((k : ℝ) + 1) * (2 * n - k)) ≤ d * ((n : ℝ) * (n + 1)) :=
        mul_le_mul_of_nonneg_left h1 hd.le
      have h3 : d * ((n : ℝ) * (n + 1)) ≤ (n : ℝ) + 1 := by nlinarith
      nlinarith
  nlinarith

/-- **`F(d) ≤ d/(n+1)`** under strict excess over a budget that pays every avoiding index. -/
theorem fmax_of_excess [IsAddCyclic Q] {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    {d b : ℝ} (hd : 0 < d) {n : ℕ} (hnd : (n : ℝ) * d ≤ 1)
    (hdiv : ∀ K : AddSubgroup Q, ν ∉ K → d / (K.index : ℝ) ≤ b) (hb0 : 0 ≤ b)
    (hex : b < prefixMass Ω d) : prefixMass Ω d ≤ d / ((n : ℝ) + 1) := by
  have h836 := Shortcut.W8LOW.Cyc.cyclic_ordinary_upper ‹IsAddCyclic Q› Ω ν hΩ.origin hΩ.additive
    (hΩ.closed ν) hΩ.avoids d hd
  have hpm : prefixMass Ω d = (∑ g, volume.real (Ω g ∩ Set.Icc 0 d)) / (Fintype.card Q : ℝ) := rfl
  rw [← hpm] at h836
  have hfirst : sSup (Set.range fun k : ℕ =>
      (2 * ((k : ℝ) + 1) * d - 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤ d / ((n : ℝ) + 1) :=
    csSup_le (Set.range_nonempty _) (by rintro x ⟨k, rfl⟩; exact hd_le hd hnd k)
  have hsecond : sSup ({0} ∪ {x : ℝ | ∃ H : AddSubgroup Q,
      ν ∉ H ∧ x = (Nat.card H : ℝ) / (Nat.card Q : ℝ)}) * d ≤ b := by
    have : sSup ({0} ∪ {x : ℝ | ∃ H : AddSubgroup Q,
        ν ∉ H ∧ x = (Nat.card H : ℝ) / (Nat.card Q : ℝ)}) ≤ b / d := by
      apply csSup_le ⟨0, Or.inl rfl⟩
      rintro x (hx | ⟨H, hH, rfl⟩)
      · rw [Set.mem_singleton_iff.mp hx]; exact div_nonneg hb0 hd.le
      · have hi := H.index_mul_card
        have hI : (0 : ℝ) < H.index := by
          exact_mod_cast Nat.pos_of_ne_zero H.index_ne_zero_of_finite
        have hQ : (0 : ℝ) < Nat.card Q := by exact_mod_cast Nat.card_pos
        have e : (Nat.card H : ℝ) / Nat.card Q = 1 / H.index := by
          rw [div_eq_div_iff hQ.ne' hI.ne', one_mul, ← hi]; push_cast; ring
        rw [e, le_div_iff₀ hd]
        have := hdiv H hH
        calc 1 / (H.index : ℝ) * d = d / H.index := by ring
          _ ≤ b := this
    calc _ ≤ b / d * d := mul_le_mul_of_nonneg_right this hd.le
      _ = b := by field_simp
  rcases le_total (d / ((n : ℝ) + 1)) b with h | h
  · exfalso
    have := h836.trans (max_le (hfirst.trans h) hsecond)
    linarith
  · exact h836.trans (max_le hfirst (hsecond.trans h))

/-- Every subgroup avoiding the target has index `≥ n+2`. -/
theorem idx_of_excess {ν : Q} {Ω : Q → Set ℝ} {d b : ℝ} (hd : 0 < d) {n : ℕ}
    (hdiv : ∀ K : AddSubgroup Q, ν ∉ K → d / (K.index : ℝ) ≤ b)
    (hex : b < prefixMass Ω d) (hf : prefixMass Ω d ≤ d / ((n : ℝ) + 1)) :
    ∀ K : AddSubgroup Q, ν ∉ K → n + 2 ≤ K.index := by
  intro K hK
  have h1 := hdiv K hK
  have hI : (0 : ℝ) < K.index := by exact_mod_cast Nat.pos_of_ne_zero K.index_ne_zero_of_finite
  have : d / (K.index : ℝ) < d / ((n : ℝ) + 1) := by linarith
  rw [div_lt_div_iff_of_pos_left hd hI (by positivity)] at this
  have : (n : ℝ) + 1 < K.index := this
  have : n + 1 < K.index := by exact_mod_cast this
  omega

/-- The radical target, in the form used by the cores. -/
theorem hrad_zmod {q : ℕ} [NeZero q] {ν : ZMod q} (rad : ∀ p : ℕ, p.Prime → p ∣ q → p ∣ ν.val) :
    ∀ p : ℕ, p.Prime → p ∣ Fintype.card (ZMod q) → ∃ x : ZMod q, p • x = ν := by
  intro p hp hpq
  rw [ZMod.card] at hpq
  obtain ⟨k, hk⟩ := rad p hp hpq
  exact ⟨(k : ZMod q), by rw [nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]⟩

/-- The budget pays every subgroup avoiding the target. -/
theorem div_of_budget {q : ℕ} [NeZero q] {ν : ZMod q} {d B : ℝ} (hb : Budget q ν.val d B) :
    ∀ K : AddSubgroup (ZMod q), ν ∉ K → d / (K.index : ℝ) ≤ B := by
  intro K hK
  obtain ⟨h0, hq, hn⟩ := index_not_dvd K hK
  exact hb.div _ h0 hq hn

theorem intervalMass_le {A : Set ℝ} {d : ℝ} (hd : 0 ≤ d) : intervalMass A d ≤ d := by
  unfold intervalMass
  have : volume (A ∩ Set.Icc 0 d) ≤ volume (Set.Icc (0 : ℝ) d) := measure_mono Set.inter_subset_right
  rw [Real.volume_Icc, sub_zero] at this
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
  rwa [ENNReal.toReal_ofReal hd] at h


theorem intervalMass_zero_of_empty {A : Set ℝ} {d : ℝ} (h : ¬ (A ∩ Set.Icc 0 d).Nonempty) :
    intervalMass A d = 0 := by
  unfold intervalMass
  rw [Set.not_nonempty_iff_eq_empty.mp h]; simp

/-- **Generation** (§1): the labels occurring by time `d` generate `Q`. -/
theorem gen_of_excess [IsAddCyclic Q] {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    {d b : ℝ} (hd : 0 < d) {n : ℕ} (hn1 : 1 ≤ n) (hnd : (n : ℝ) * d ≤ 1)
    (hdiv : ∀ K : AddSubgroup Q, ν ∉ K → d / (K.index : ℝ) ≤ b) (hb3 : d / ((n : ℝ) + 3) ≤ b)
    (hex : b < prefixMass Ω d) :
    AddSubgroup.closure ((Shortcut.W8LOW.Low.At Ω d : Finset Q) : Set Q) = ⊤ := by
  by_contra hK
  set K := AddSubgroup.closure ((Shortcut.W8LOW.Low.At Ω d : Finset Q) : Set Q) with hKdef
  have hm2 : 2 ≤ K.index := by
    have h0 := K.index_ne_zero_of_finite
    have h1 : K.index ≠ 1 := fun h => hK (AddSubgroup.index_eq_one.mp h)
    omega
  have hsupp : ∀ g, g ∉ K → intervalMass (Ω g) d = 0 := by
    intro g hg
    apply intervalMass_zero_of_empty
    intro hne
    apply hg
    apply AddSubgroup.subset_closure
    simp [Shortcut.W8LOW.Low.At, hne]
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hKQ : (Nat.card K : ℝ) * K.index = Fintype.card Q := by
    have := K.card_mul_index; rw [Nat.card_eq_fintype_card (α := Q)] at this; exact_mod_cast this
  have hKpos : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
  have hIpos : (0 : ℝ) < K.index := by exact_mod_cast (show 0 < K.index by omega)
  -- the total over `Q` is the total over `K`
  have hsumK : ∑ g, intervalMass (Ω g) d = ∑ u : K, intervalMass (Ω (u : Q)) d := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ K)))
      (fun g _ hg => hsupp g (by simpa using hg))]
    exact (Finset.sum_subtype _ (fun g => by simp) _)
  have hf : prefixMass Ω d = (∑ u : K, intervalMass (Ω (u : Q)) d) / Fintype.card Q := by
    unfold prefixMass; rw [hsumK]
  by_cases hνK : ν ∈ K
  · -- restriction to `K`, 8.36 there
    let ΩK : K → Set ℝ := fun u => Ω u
    have h836 := Shortcut.W8LOW.Cyc.cyclic_ordinary_upper (G := K) inferInstance ΩK ⟨ν, hνK⟩
      hΩ.origin (fun g h s t hs ht => hΩ.additive _ _ _ _ hs ht) (hΩ.closed ν) hΩ.avoids d hd
    have hfirst : sSup (Set.range fun k : ℕ =>
        (2 * ((k : ℝ) + 1) * d - 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤ b * K.index := by
      apply csSup_le (Set.range_nonempty _)
      rintro x ⟨k, rfl⟩
      refine (hd_le hd hnd k).trans ?_
      have hm : (2 : ℝ) ≤ K.index := by exact_mod_cast hm2
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      calc d / ((n : ℝ) + 1) ≤ d / ((n : ℝ) + 3) * 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        _ ≤ b * 2 := by gcongr
        _ ≤ b * K.index := by
            have : 0 ≤ b := le_trans (by positivity) hb3
            gcongr
    have hsecond : sSup ({0} ∪ {x : ℝ | ∃ H : AddSubgroup K,
        (⟨ν, hνK⟩ : K) ∉ H ∧ x = (Nat.card H : ℝ) / (Nat.card K : ℝ)}) * d ≤ b * K.index := by
      have hb0 : 0 ≤ b := le_trans (by positivity) hb3
      have : sSup ({0} ∪ {x : ℝ | ∃ H : AddSubgroup K,
          (⟨ν, hνK⟩ : K) ∉ H ∧ x = (Nat.card H : ℝ) / (Nat.card K : ℝ)}) ≤ b * K.index / d := by
        apply csSup_le ⟨0, Or.inl rfl⟩
        rintro x (hx | ⟨H, hH, rfl⟩)
        · rw [Set.mem_singleton_iff.mp hx]; positivity
        · set H' := H.map K.subtype
          have hH' : ν ∉ H' := by
            rintro ⟨u, hu, hu'⟩
            apply hH
            have : u = ⟨ν, hνK⟩ := Subtype.ext hu'
            rwa [← this]
          have hi := AddSubgroup.index_map_subtype (H := K) H
          have hI : (0 : ℝ) < H.index := by
            exact_mod_cast Nat.pos_of_ne_zero H.index_ne_zero_of_finite
          have hcH := H.card_mul_index
          have e : (Nat.card H : ℝ) / Nat.card K = 1 / H.index := by
            rw [div_eq_div_iff hKpos.ne' hI.ne', one_mul, ← hcH]; push_cast; ring
          rw [e, le_div_iff₀ hd]
          have := hdiv H' hH'
          rw [hi] at this; push_cast at this
          rw [div_le_iff₀ (by positivity)] at this
          rw [div_mul_eq_mul_div, div_le_iff₀ hI]
          nlinarith
      calc _ ≤ b * K.index / d * d := mul_le_mul_of_nonneg_right this hd.le
        _ = b * K.index := by field_simp
    have hmK : (∑ g : K, volume.real (ΩK g ∩ Set.Icc 0 d)) / (Fintype.card K : ℝ) ≤ b * K.index :=
      h836.trans (max_le hfirst hsecond)
    have e1 : (∑ g : K, volume.real (ΩK g ∩ Set.Icc 0 d)) = ∑ u : K, intervalMass (Ω (u : Q)) d := rfl
    rw [e1, Fintype.card_eq_nat_card, div_le_iff₀ hKpos] at hmK
    rw [hf, ← hKQ, lt_div_iff₀ (by positivity)] at hex
    nlinarith
  · -- the target is outside `K`: `F(d) ≤ d/[Q:K] ≤ b`
    have h1 : ∑ u : K, intervalMass (Ω (u : Q)) d ≤ Nat.card K * d := by
      calc _ ≤ ∑ _u : K, d := Finset.sum_le_sum fun u _ => intervalMass_le hd.le
        _ = Nat.card K * d := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Fintype.card_eq_nat_card]
    have h2 := hdiv K hνK
    rw [hf, ← hKQ] at hex
    have h3 : (∑ u : K, intervalMass (Ω (u : Q)) d) / (Nat.card K * K.index) ≤ d / K.index := by
      rw [div_le_div_iff₀ (by positivity) hIpos]
      have := mul_le_mul_of_nonneg_right h1 hIpos.le
      nlinarith
    have h4 : d / K.index ≤ b := h2
    linarith

end Shortcut.WIN.Prep
end

-- Shortcut.WIN.DenseOrd
section
/-! # P5: E361_Window §3 — the dense zero class for ORDINARY input

Replaces the only layered step of prop:cj-lowcut (8.56): W8LOW's `ray_le_bound` (layered capacity) by the
ray-price lemma `Ray.ray_price` on `C = Q/U` with `h = 1/d`, `B = b/d`, `w = p/(d P')`.

* `ray_ordinary`: `raySum Ω d U P' ≤ J b` for `0 < P' < p(ν̄)`;
* `L3_ordinary`: every `U` with `φ_0 > d/2` (any such `U`, no selection; `ν ∉ U` from 8.17 `kernel_ray`) has
  `(n+1)(n+2) < 2((n+3) r - J)`, i.e. W8LOW's hypothesis `hL3` (second branch), with an ordinary budget `b`.
No layered prime, no `Model`. -/

set_option autoImplicit false
open scoped Pointwise Classical
open Finset Erdos361.Final Erdos361.W0Contract
namespace Shortcut.WIN.Dense
open Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

theorem ray_ordinary (C : Clock Ω ν σ a d) [IsAddCyclic Q] {n : ℕ} (hn6 : 6 ≤ n)
    (hnd : (n : ℝ) * d ≤ 1)
    (hrad : ∀ p : ℕ, p.Prime → p ∣ Fintype.card Q → ∃ x : Q, p • x = ν)
    (hidx : ∀ K : AddSubgroup Q, ν ∉ K → n + 2 ≤ K.index) {b : ℝ}
    (hb1 : d / ((n : ℝ) + 3) ≤ b) (hb2 : d - 1 / ((n : ℝ) + 1) ≤ b)
    (hdiv : ∀ K : AddSubgroup Q, ν ∉ K → d / (K.index : ℝ) ≤ b)
    {U : AddSubgroup Q} (hνU : ν ∉ U) :
    ∀ P', 0 < P' → P' < wcost Ω d U (ν : Q ⧸ U) → raySum Ω d U P' ≤ U.index * b := by
  intro P' hP' hlt
  have hd : 0 < d := C.ha.trans_le C.had
  haveI : IsAddCyclic (Q ⧸ U) :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' U) (QuotientAddGroup.mk'_surjective U)
  have hmk := QuotientAddGroup.mk'_surjective U
  have hcard : Fintype.card (Q ⧸ U) = U.index := by
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hdP : 0 < d * P' := mul_pos hd hP'
  set w : Q ⧸ U → ℝ := fun y => wcost Ω d U y / (d * P') with hwdef
  have key := Shortcut.WIN.Ray.ray_price (G := Q ⧸ U) (ν := (ν : Q ⧸ U))
    (by rw [Ne, QuotientAddGroup.eq_zero_iff]; exact hνU)
    (by
      intro p hp hpC
      have hpQ : p ∣ Fintype.card Q := by
        have := U.index_mul_card
        rw [Nat.card_eq_fintype_card (α := Q), ← hcard] at this
        rw [← this]; exact Dvd.dvd.mul_right hpC _
      obtain ⟨x, hx⟩ := hrad p hp hpQ
      exact ⟨(x : Q ⧸ U), by rw [← hx]; rfl⟩)
    hn6
    (by
      intro L hL
      rw [← AddSubgroup.index_comap_of_surjective L hmk]
      exact hidx _ (by simpa [AddSubgroup.mem_comap] using hL))
    (h := 1 / d) (B := b / d)
    (by rw [le_div_iff₀ hd]; linarith)
    (by
      rw [le_div_iff₀ hd]
      have : 1 / ((n : ℝ) + 3) * d = d / ((n : ℝ) + 3) := by ring
      rw [this]; exact hb1)
    (by
      rw [le_div_iff₀ hd]
      have : (1 - 1 / d / ((n : ℝ) + 1)) * d = d - 1 / ((n : ℝ) + 1) := by field_simp
      rw [this]; exact hb2)
    (by
      intro L hL
      rw [← AddSubgroup.index_comap_of_surjective L hmk]
      have := hdiv (L.comap (QuotientAddGroup.mk' U)) (by
        rw [AddSubgroup.mem_comap]; exact hL)
      rw [le_div_iff₀ hd]
      have hI : (0 : ℝ) < (L.comap (QuotientAddGroup.mk' U)).index := index_pos _
      calc 1 / ((L.comap (QuotientAddGroup.mk' U)).index : ℝ) * d
          = d / (L.comap (QuotientAddGroup.mk' U)).index := by ring
        _ ≤ b := this)
    (w := w)
    (fun y => div_nonneg (wcost_nonneg C y) hdP.le)
    (by simp only [hwdef, wcost_zero C, zero_div])
    (fun y z => by
      simp only [hwdef]; rw [← add_div]; exact div_le_div_of_nonneg_right (wcost_add C y z) hdP.le)
    (by
      simp only [hwdef]
      rw [div_le_div_iff₀ hd hdP]
      nlinarith)
  -- rescale
  unfold raySum
  have hterm : ∀ y : Q ⧸ U, max 0 (d - wcost Ω d U y / P') = d * max 0 (1 - w y) := by
    intro y
    rw [mul_max_of_nonneg _ _ hd.le, mul_zero]
    congr 1
    simp only [hwdef]; field_simp
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  calc d * ∑ y, max 0 (1 - w y) ≤ d * (b / d * Fintype.card (Q ⧸ U)) :=
        mul_le_mul_of_nonneg_left (by convert key) hd.le
    _ = U.index * b := by rw [hcard]; field_simp

/-- `ν ∉ U` whenever the zero `U`-class is dense (8.17: kernel ray `[2E,∞)` with `2E < d ≤ 1`). -/
theorem not_mem_of_dense (C : Clock Ω ν σ a d) (hd1 : d ≤ 1) {U : AddSubgroup Q}
    (hφ : d / 2 < phi Ω d U 0) : ν ∉ U := by
  intro hνU
  have hray := kernel_ray C hφ ν hνU
  have hd : 0 < d := C.ha.trans_le C.had
  apply C.adm.avoids
  apply hray
  rw [Set.mem_Ici]; linarith

/-- `d/(n+3) ≤ S(d)` and `d - 1/(n+1) ≤ S(d)` for `n = ⌊1/d⌋`. -/
theorem env_bounds {n : ℕ} (hn1 : 1 ≤ n) {d : ℝ} (hd : 0 < d) (hnd : (n : ℝ) * d ≤ 1)
    (hnd' : 1 < ((n : ℝ) + 1) * d) :
    d / ((n : ℝ) + 3) ≤ envelope d ∧ d - 1 / ((n : ℝ) + 1) ≤ envelope d ∧
      1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ envelope d := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hA := env_ge_band n (d := d) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hB := env_ge_gap hn1 (d := d) (by rw [div_le_iff₀ (by positivity)]; linarith)
    (by rw [le_div_iff₀ hn]; linarith)
  refine ⟨?_, hB, hA⟩
  set D : ℝ := ((n : ℝ) + 1) * ((n : ℝ) + 2)
  have hD : 0 < D := by positivity
  rcases le_total d (((n : ℝ) + 3) / D) with h | h
  · calc d / ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) / D / ((n : ℝ) + 3) :=
          div_le_div_of_nonneg_right h (by positivity)
      _ = 1 / D := by field_simp
      _ ≤ envelope d := hA
  · have : d / ((n : ℝ) + 3) ≤ d - 1 / ((n : ℝ) + 1) := by
      rw [div_le_iff₀ (by positivity)]
      have h' : ((n : ℝ) + 3) ≤ d * D := by rw [div_le_iff₀ hD] at h; linarith
      have e : (d - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 3) = d * ((n : ℝ) + 3) - ((n : ℝ) + 3) / ((n : ℝ) + 1) := by
        ring
      rw [e]
      have : ((n : ℝ) + 3) / ((n : ℝ) + 1) ≤ d * ((n : ℝ) + 2) := by
        rw [div_le_iff₀ (by positivity)]; simp only [D] at h'; nlinarith
      nlinarith
    linarith

/-- **(L3) for ordinary input** (E361_Window §3): for every `U` with dense zero class,
`(n+1)(n+2) < 2((n+3) r - J)`. -/
theorem L3_ordinary (C : Clock Ω ν σ a d) [IsAddCyclic Q] {n : ℕ} (hn6 : 6 ≤ n)
    (hnd : (n : ℝ) * d ≤ 1) (hnd' : 1 < ((n : ℝ) + 1) * d)
    (hrad : ∀ p : ℕ, p.Prime → p ∣ Fintype.card Q → ∃ x : Q, p • x = ν)
    (hidx : ∀ K : AddSubgroup Q, ν ∉ K → n + 2 ≤ K.index) {b : ℝ} (henv : envelope d ≤ b)
    (hdiv : ∀ K : AddSubgroup Q, ν ∉ K → d / (K.index : ℝ) ≤ b) (hbf : b < prefixMass Ω d)
    {U : AddSubgroup Q} (hφ : d / 2 < phi Ω d U 0) :
    ((n : ℝ) + 1) * (n + 2) < 2 * ((n + 3) * ((actSet Ω d U).card : ℝ) - U.index) := by
  have hd : 0 < d := C.ha.trans_le C.had
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd1 : d ≤ 1 := by
    have : (6 : ℝ) ≤ n := by exact_mod_cast hn6
    nlinarith
  obtain ⟨hE1, hE2, hA⟩ := env_bounds (by omega) hd hnd hnd'
  have hνU := not_mem_of_dense C hd1 hφ
  set r := (actSet Ω d U).card
  have hrd : 1 / 2 < r * d - U.index * b := by
    by_contra hc; push Not at hc
    exact dense_core C hd1 (kernel_ray C hφ) hφ
      (ray_ordinary C hn6 hnd hrad hidx (hE1.trans henv) (hE2.trans henv) hdiv hνU) hbf hc
  -- the arithmetic of W8LOW `L3_model` (lines 76–112), with `X.bound := b`
  have hJr : (r : ℝ) ≤ U.index := by
    have := cls_card_le_index (Ω := Ω) U d
    rwa [← actSet_eq_cls C.adm] at this
  have hJ := index_pos U
  set J : ℝ := (U.index : ℝ)
  set D : ℝ := ((n : ℝ) + 1) * (n + 2)
  have hD : 0 < D := by positivity
  have hA' : J / D ≤ J * b := by
    have : 1 / D ≤ b := by simp only [D]; linarith
    calc J / D = J * (1 / D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hJ.le
  have hB' : J * (d - 1 / ((n : ℝ) + 1)) ≤ J * b := mul_le_mul_of_nonneg_left (by linarith) hJ.le
  set ds : ℝ := ((n : ℝ) + 3) / D
  rcases le_total d ds with h1 | h1
  · have : (r : ℝ) * d ≤ r * ds := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h2 : J / D < r * ds - 1 / 2 := by linarith
    simp only [ds] at h2
    rw [div_lt_iff₀ hD] at h2
    have : (r : ℝ) * ((n + 3) / D) * D = r * (n + 3) := by field_simp
    nlinarith
  · have h2 : (J - r) * ds ≤ (J - r) * d := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : (J - r) * d < J / ((n : ℝ) + 1) - 1 / 2 := by
      have : J * (d - 1 / ((n : ℝ) + 1)) = J * d - J / ((n : ℝ) + 1) := by ring
      nlinarith
    have h4 : (J - r) * ((n : ℝ) + 3) < J * (n + 2) - D / 2 := by
      have e1 : (J - r) * ds * D = (J - r) * ((n : ℝ) + 3) := by simp only [ds]; field_simp
      have e2 : (J / ((n : ℝ) + 1) - 1 / 2) * D = J * (n + 2) - D / 2 := by simp only [D]; field_simp
      have := mul_lt_mul_of_pos_right (h2.trans_lt h3) hD
      linarith
    simp only [D] at h4 ⊢
    nlinarith

/-- W8LOW's `hL3` hypothesis of `lowcut_i_core` / `lowcut_ii_core`, for ordinary input. -/
theorem hL3_ordinary (C : Clock Ω ν σ a d) [IsAddCyclic Q] {n : ℕ} (hn6 : 6 ≤ n)
    (hnd : (n : ℝ) * d ≤ 1) (hnd' : 1 < ((n : ℝ) + 1) * d)
    (hrad : ∀ p : ℕ, p.Prime → p ∣ Fintype.card Q → ∃ x : Q, p • x = ν)
    (hidx : ∀ K : AddSubgroup Q, ν ∉ K → n + 2 ≤ K.index) {b : ℝ} (henv : envelope d ≤ b)
    (hdiv : ∀ K : AddSubgroup Q, ν ∉ K → d / (K.index : ℝ) ≤ b) (hbf : b < prefixMass Ω d) :
    ∀ U : AddSubgroup Q, σ ∈ U → d / 2 < phi Ω d U 0 →
      n + 3 ≤ (actSet Ω d U).card ∨
        ((n : ℝ) + 1) * (n + 2) < 2 * ((n + 3) * ((actSet Ω d U).card : ℝ) - U.index) :=
  fun U _ hφ => Or.inr (L3_ordinary C hn6 hnd hnd' hrad hidx henv hdiv hbf hφ)

end Shortcut.WIN.Dense
end

-- Shortcut.WIN.Window
section
/-! # P6: the ordinary window input (E361_Window §1)

`WindowInput` bundles what every window argument of §8 receives for ordinary (radical) input:
a class-level clock, a radical nonzero target, zero time only at label `0`, `n = ⌊1/d⌋`, and an
ordinary budget `b` (envelope, every avoiding index) that is strictly exceeded.
The derived facts (generation, `F(d) ≤ d/(n+1)`, avoiding indices `≥ n+2`, familyword, (L3)) are
proved here once.  `radicalTrunc_of_window` reduces `RadicalTrunc` (hence `Radical`) to the
nonexistence of window inputs with `d < 1/3`; the endpoint `d = 1/3` is W8UP's `upper_window`.

The structure name is provisional; it will be aligned with the paper's "window input" definition. -/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract
namespace Shortcut.WIN

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- The ordinary window input. -/
structure WindowInput (Ω : Q → Set ℝ) (ν σ : Q) (a d b : ℝ) (n : ℕ) : Prop where
  clock : Shortcut.W8LOW.Low.Clock Ω ν σ a d
  ne : ν ≠ 0
  rad : ∀ p : ℕ, p.Prime → p ∣ Fintype.card Q → ∃ x : Q, p • x = ν
  zero : ∀ x : Q, (0 : ℝ) ∈ Ω x → x = 0
  n3 : 3 ≤ n
  nd : (n : ℝ) * d ≤ 1
  nd' : 1 < ((n : ℝ) + 1) * d
  b0 : 0 ≤ b
  env : envelope d ≤ b
  div : ∀ K : AddSubgroup Q, ν ∉ K → d / (K.index : ℝ) ≤ b
  ex : b < prefixMass Ω d

namespace WindowInput

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d b : ℝ} {n : ℕ}

theorem adm (W : WindowInput Ω ν σ a d b n) : TargetAdmissible Ω ν := W.clock.adm

theorem d_pos (W : WindowInput Ω ν σ a d b n) : 0 < d := W.clock.ha.trans_le W.clock.had

theorem d_le_third (W : WindowInput Ω ν σ a d b n) : d ≤ 1 / 3 := by
  have h1 := W.nd
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast W.n3
  have := W.d_pos
  rw [le_div_iff₀ (by norm_num)]; nlinarith

theorem fmax [IsAddCyclic Q] (W : WindowInput Ω ν σ a d b n) :
    prefixMass Ω d ≤ d / ((n : ℝ) + 1) :=
  Prep.fmax_of_excess W.adm W.d_pos W.nd W.div W.b0 W.ex

theorem idx [IsAddCyclic Q] (W : WindowInput Ω ν σ a d b n) :
    ∀ K : AddSubgroup Q, ν ∉ K → n + 2 ≤ K.index :=
  Prep.idx_of_excess W.d_pos W.div W.ex W.fmax

theorem envs (W : WindowInput Ω ν σ a d b n) :
    d / ((n : ℝ) + 3) ≤ b ∧ d - 1 / ((n : ℝ) + 1) ≤ b ∧ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ b := by
  obtain ⟨h1, h2, h3⟩ := Dense.env_bounds (by have := W.n3; omega) W.d_pos W.nd W.nd'
  exact ⟨h1.trans W.env, h2.trans W.env, h3.trans W.env⟩

/-- generation of `A(d)`. -/
theorem gen [IsAddCyclic Q] (W : WindowInput Ω ν σ a d b n) :
    AddSubgroup.closure ((Shortcut.W8LOW.Low.At Ω d : Finset Q) : Set Q) = ⊤ :=
  Prep.gen_of_excess W.adm W.d_pos (by have := W.n3; omega) W.nd W.div W.envs.1 W.ex

/-- `hf` of the cores. -/
theorem hf (W : WindowInput Ω ν σ a d b n) : d / ((n : ℝ) + 3) < prefixMass Ω d :=
  W.envs.1.trans_lt W.ex

/-- (L3), W8LOW's `hL3` form, for `n ≥ 6`. -/
theorem hL3 [IsAddCyclic Q] (W : WindowInput Ω ν σ a d b n) (hn6 : 6 ≤ n) :
    ∀ U : AddSubgroup Q, σ ∈ U → d / 2 < Shortcut.W8LOW.Low.phi Ω d U 0 →
      n + 3 ≤ (Shortcut.W8LOW.Low.actSet Ω d U).card ∨
        ((n : ℝ) + 1) * (n + 2) < 2 * ((n + 3) * ((Shortcut.W8LOW.Low.actSet Ω d U).card : ℝ) - U.index) :=
  Dense.hL3_ordinary W.clock hn6 W.nd W.nd' W.rad W.idx W.env W.div W.ex

/-- familyword (`hfam` of `unirec_model`): an unpaid window input avoids every legal family word. -/
theorem fam (W : WindowInput Ω ν σ a d b n) :
    ∀ (j : ℕ) (t : ℝ), 0 ≤ t → (j + 2) * t ≤ 1 + a → Shortcut.W8LOW.Low.FamAvoid Ω σ ν j t := by
  intro j t ht hjt
  by_contra hν
  have := Shortcut.W8LOW.Low.familyword W.adm W.zero W.clock.ha W.clock.root W.clock.least ht hjt hν
    W.d_pos (W.d_le_third.trans (by norm_num))
  linarith [W.env, W.ex]

end WindowInput

/-- The endpoint `d = 1/3` of `Radical` (supplied at the root by W8UP's `upper_window`). -/
def ThirdEndpoint : Prop :=
  ∀ (q : ℕ) [NeZero q] (ν : ZMod q) (A : ZMod q → Set ℝ), TargetAdmissible A ν →
    (∀ p : ℕ, p.Prime → p ∣ q → p ∣ ν.val) → prefixMass A (1 / 3) ≤ cyclicCandidate q ν.val (1 / 3)

/-- `RadicalTrunc` from the endpoint `d = 1/3` and the nonexistence of window inputs with `d < 1/3` on `ZMod q`. -/
theorem radicalTrunc_of_window (hthird : ThirdEndpoint)
    (hW : ∀ (q : ℕ) [NeZero q] (Ω : ZMod q → Set ℝ) (ν σ : ZMod q) (a d b : ℝ) (n : ℕ),
      d < 1 / 3 → WindowInput Ω ν σ a d b n → False) :
    Prep.RadicalTrunc := by
  intro q _ ν A hA hν rad hε hz d hd h3
  have hb := Summit.candidate_budget q ν.val d
  rcases eq_or_lt_of_le h3 with rfl | h3'
  · exact hthird q ν A hA rad
  by_contra hex
  push Not at hex
  obtain ⟨a, σ, C⟩ := Prep.clock_of_excess hA hε (hb.zero.trans_lt hex)
  set n := ⌊1 / d⌋₊ with hn
  have hn1 : (n : ℝ) ≤ 1 / d := Nat.floor_le (by positivity)
  have hn2 : 1 / d < n + 1 := Nat.lt_floor_add_one _
  have h3n : 3 ≤ n := by
    rw [hn]; apply Nat.le_floor
    rw [le_div_iff₀ hd]; push_cast; linarith
  exact hW q A ν σ a d _ n h3' ⟨C, hν, Prep.hrad_zmod rad, hz, h3n,
    by rw [le_div_iff₀ hd] at hn1; linarith,
    by rw [div_lt_iff₀ hd] at hn2; linarith,
    hb.zero, hb.env, Prep.div_of_budget hb, hex⟩

end Shortcut.WIN
end
end

-- Shortcut.WIN.SmallIdxOrd
section
/-! # P8 (part): ordinary 8.62 (`prop:cj-smallidx`) and the prime-power form of avoiding indices

* `WindowInput.ppow`: every subgroup avoiding the (radical) target has a prime-power factor `p^e` of its index with
  `e ≥ 2`, `p^e ≥ n+2` (`Ray.min_avoid` on the quotient); hence `idx8` (index `≥ 8`), `not_prime`.
* `WindowInput.dvd_small`: the target vanishes in every quotient of order `≤ 4`.
* `WindowInput.smallidx`: the ordinary port of W8T `Model.smallidx` (8.62): the minimal half-full index is not
  `8, 9, 16, 18`.  The class-level cores `smallidx_high`, `trows`, `smallidx_low`, `halfZ_inj` are reused unchanged;
  only the model accessors (`gate_i`, `env_le_bound`, `B_le_one`, `RC.dvd_small`, `RC.score_gt`) are replaced by
  the window input. -/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8T.Model
namespace Shortcut.WIN

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q]

theorem quot_coord (H : AddSubgroup Q) :
    ∃ _ : NeZero H.index, Nonempty ((Q ⧸ H) ≃+ ZMod H.index) := by
  have hcyc : IsAddCyclic (Q ⧸ H) :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)
  exact ⟨⟨AddSubgroup.index_ne_zero_of_finite⟩, ⟨(zmodAddCyclicAddEquiv hcyc).symm⟩⟩

theorem ppow_ge8 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (h5 : 5 ≤ p ^ e) : 8 ≤ p ^ e := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · by_contra h
    have : e < 3 := by
      by_contra h'
      exact h (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h')))
    interval_cases e <;> norm_num at h5
  · have h3 : 3 ≤ p := by have := hp.two_le; rcases hodd with ⟨k, hk⟩; omega
    calc 8 ≤ 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left h3 2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he

namespace WindowInput

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d b : ℝ} {n : ℕ}

/-- every avoiding index has a prime-power factor `p^e`, `e ≥ 2`, `p^e ≥ n+2` -/
theorem ppow (W : WindowInput Ω ν σ a d b n) (K : AddSubgroup Q) (hK : ν ∉ K) :
    ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ p ^ e ∣ K.index ∧ n + 2 ≤ p ^ e := by
  obtain ⟨_, ⟨e⟩⟩ := quot_coord K
  set I := K.index
  have hI : 0 < I := Nat.pos_of_ne_zero (NeZero.ne I)
  set g := (e (ν : Q ⧸ K)).val
  have hg0 : e (ν : Q ⧸ K) ≠ 0 := by
    intro h
    rw [AddEquivClass.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff] at h
    exact hK h
  have hg : ¬ I ∣ g := by
    intro h
    apply hg0
    rw [← ZMod.val_eq_zero]
    exact Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)
  have hrad : ∀ p, p.Prime → p ∣ I → p ∣ g := by
    intro p hp hpI
    have hpQ : p ∣ Fintype.card Q := by
      refine hpI.trans ?_
      have := K.card_mul_index
      rw [Nat.card_eq_fintype_card (α := Q)] at this
      exact ⟨Nat.card K, by rw [← this]; ring⟩
    obtain ⟨x, hx⟩ := W.rad p hp hpQ
    have : e (ν : Q ⧸ K) = p • e (x : Q ⧸ K) := by
      rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, hx]
    simp only [g]
    rw [this, nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hpI).2 (Dvd.dvd.mul_right ((Nat.dvd_mod_iff hpI).2 dvd_rfl) _)
  have hdiv : ∀ k, k ∣ I → ¬ k ∣ g → n + 2 ≤ k := by
    intro k hk hkg
    have := W.idx (psi e k hk).ker (by
      rw [AddMonoidHom.mem_ker, psi_apply, ZMod.natCast_eq_zero_iff]; exact hkg)
    rwa [psi_index] at this
  obtain ⟨p, e', hp, he, hpI, -, hn, -⟩ := Ray.min_avoid hI hg hrad hdiv
  exact ⟨p, e', hp, he, hpI, hn⟩

theorem idx8 [IsAddCyclic Q] (W : WindowInput Ω ν σ a d b n) (K : AddSubgroup Q) (hK : ν ∉ K) :
    8 ≤ K.index := by
  obtain ⟨p, e, hp, he, hpI, hn⟩ := W.ppow K hK
  have := W.n3
  exact (ppow_ge8 hp he (by omega)).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero K.index_ne_zero_of_finite) hpI)

theorem not_prime (W : WindowInput Ω ν σ a d b n) (K : AddSubgroup Q) (hK : ν ∉ K) :
    ¬ K.index.Prime := by
  intro hpr
  obtain ⟨p, e, hp, he, hpI, -⟩ := W.ppow K hK
  have h2 : p ^ 2 ∣ K.index := (pow_dvd_pow p he).trans hpI
  have := (Nat.prime_dvd_prime_iff_eq hp hpr).1 ((dvd_pow_self p (by norm_num)).trans h2)
  rw [← this] at h2
  have := Nat.le_of_dvd hp.pos h2
  have : p < p ^ 2 := by nlinarith [hp.two_le]
  omega

/-- the target vanishes in every quotient of order `≤ 4` -/
theorem dvd_small (W : WindowInput Ω ν σ a d b n) (H : AddSubgroup Q) {N : ℕ} [NeZero N]
    (e : (Q ⧸ H) ≃+ ZMod N) (m : ℕ) (hm : m ∣ N) (hm4 : m ≤ 4) :
    m ∣ (e (ν : Q ⧸ H)).val := by
  by_contra hc
  have := W.idx (psi e m hm).ker (by
    rw [AddMonoidHom.mem_ker, psi_apply, ZMod.natCast_eq_zero_iff]; exact hc)
  rw [psi_index] at this
  have := W.n3
  omega

/-- **8.62 (`prop:cj-smallidx`), ordinary**: the minimal half-full index is not `8, 9, 16, 18`. -/
theorem smallidx (W : WindowInput Ω ν σ a d b n) (hn6 : n ≤ 6) (H : AddSubgroup Q) (hσH : σ ∈ H)
    (hνH : ν ∉ H) (y : Q ⧸ H) (hy : HalfFull Ω a d H y)
    (hmin : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < H.index → ∀ k, ¬ HalfFull Ω a d K k) :
    H.index ≠ 8 ∧ H.index ≠ 9 ∧ H.index ≠ 16 ∧ H.index ≠ 18 := by
  by_contra hcon
  have hn4 : H.index = 8 ∨ H.index = 9 ∨ H.index = 16 ∨ H.index = 18 := by tauto
  have hd := W.d_pos
  have C := W.clock
  have hn8 : 8 ≤ H.index := by omega
  set m := n with hmdef
  have hm3 := W.n3
  have hmd := W.nd
  have hmd1 : 1 ≤ ((m : ℝ) + 1) * d := W.nd'.le
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd1 : 1 / ((m : ℝ) + 1) ≤ d := by rw [div_le_iff₀ (by positivity)]; linarith
  have hd2 : d ≤ 1 / (m : ℝ) := by rw [le_div_iff₀ hm0]; linarith
  have hd3 := W.d_le_third
  obtain ⟨hE1, hE2, hE3⟩ := W.envs
  have hidx7 : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → 7 ≤ K.index :=
    fun K _ hK => le_trans (by norm_num) (W.idx8 K hK)
  have hHb : d ≤ H.index * b := by
    have := W.div H hνH
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < H.index by omega))] at this
    linarith
  rcases le_total d (2 * a) with hx | hx
  · have h := smallidx_high C hx hy hn8 hmin hidx7 hm3 hn6 hmd hmd1 (b := b) hHb hE2 hE3
    linarith [W.ex]
  · obtain ⟨N, hN⟩ : ∃ N, H.index = N := ⟨_, rfl⟩
    rw [hN] at hn4
    haveI : NeZero N := ⟨by rw [← hN]; exact H.index_ne_zero_of_finite⟩
    obtain ⟨_, ⟨e1⟩⟩ := quot_coord H
    let e0 : (Q ⧸ H) ≃+ ZMod N := e1.trans (ZMod.ringEquivCongr hN).toAddEquiv
    have hc0 : e0 (ν : Q ⧸ H) ≠ 0 := by
      intro h
      rw [AddEquivClass.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff] at h
      exact hνH h
    obtain ⟨e, c, hnc, hc⟩ := normalize4 hn4 e0 _ hc0
      (fun h => W.dvd_small H e0 2 h (by norm_num)) (fun h => W.dvd_small H e0 3 h (by norm_num))
      (fun h => W.dvd_small H e0 4 h (by norm_num))
    obtain ⟨K, L, T⟩ := trows C W.zero hσH hd3 e
    rw [hc] at T
    have hZ : (halfZ Ω a d H e).Nonempty := ⟨e y, by simpa [halfZ] using hy⟩
    set B := b / d with hBdef
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hm2 : (0 : ℝ) < ((m : ℝ) + 1) * (m + 2) := by positivity
    have r1 : (m : ℝ) + 1 - 1 / d ≤ (m + 1) * B := by
      rw [hBdef, mul_div_assoc', le_div_iff₀ hd, sub_mul, one_div, inv_mul_cancel₀ hd.ne']
      have := mul_le_mul_of_nonneg_left hE2 hm1.le
      rw [mul_sub, mul_one_div_cancel hm1.ne'] at this
      linarith
    have r2 : 1 / d ≤ ((m : ℝ) + 1) * (m + 2) * B := by
      rw [hBdef, mul_div_assoc', div_le_div_iff₀ hd hd, one_mul]
      have := mul_le_mul_of_nonneg_left hE3 hm2.le
      rw [mul_one_div_cancel hm2.ne'] at this
      nlinarith
    have r3 : m = 3 → 14 ≤ 79 * B ∧ 28 - 1 / d ≤ 138 * B := by
      intro h3
      rw [h3] at hd1
      have h := env_small3 (d := d) (by norm_num at hd1 ⊢; linarith) hd3
      constructor
      · rw [hBdef, mul_div_assoc', le_div_iff₀ hd]; linarith [W.env]
      · rw [hBdef, mul_div_assoc', le_div_iff₀ hd, sub_mul, one_div, inv_mul_cancel₀ hd.ne']
        linarith [W.env]
    have hB1 : B ≤ 1 := by
      rw [hBdef, div_le_one hd]
      have := W.fmax
      have h1 : d / ((n : ℝ) + 1) ≤ d := div_le_self hd.le (by linarith)
      linarith [W.ex]
    have hBn : 1 ≤ (N : ℝ) * B := by
      have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      rw [hBdef, mul_div_assoc', le_div_iff₀ hd, one_mul]
      rw [← hN]; linarith
    have hS := smallidx_low hnc hm3 hn6 T hZ ?_ (by rw [div_le_div_iff₀ hd (by norm_num)]; linarith)
      (by rw [le_div_iff₀ hd]; exact hmd) (by rw [div_le_iff₀ hd]; exact hmd1)
      (div_nonneg W.b0 hd.le) hB1 hBn
      (fun h => (r3 h).1) (fun h => by rw [h] at r1; push_cast at r1; linarith) (fun h => (r3 h).2)
      (fun _ => r2) (fun _ => r1)
    · have hI : (0 : ℝ) < H.index := by exact_mod_cast (show 0 < H.index by omega)
      have : (N : ℝ) * B < H.index * prefixMass Ω d / d := by
        rw [hBdef, ← hN, mul_div_assoc]
        exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right W.ex hd) hI
      linarith
    · intro hn' hc8 z hz z' hz' h
      have hnm : N = 2 * (N / 2) := by omega
      refine halfZ_inj C hσH hN hnm e ?_ (fun K hσK hνK hK k => hmin K hσK hνK (by omega) k) hz hz' h
      rw [hc]
      simp only [Prod.mk.injEq] at hnc
      rcases hnc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · decide
      · omega
      · decide

end WindowInput
end Shortcut.WIN
end
end
