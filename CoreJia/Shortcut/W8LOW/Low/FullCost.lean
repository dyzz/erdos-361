module
public import Shortcut.W8LOW.Low.Cost
public import W0Lean.Vendor.Kneser

@[expose] public section


/-! # W8LOW: Lemma 8.166 (full cost with a clock) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.Low

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `C(s) = {0} ∪ {y ∈ A \ {0} : c y < s}` -/
noncomputable def Cset (A : Finset G) (c : G → ℝ) (s : ℝ) : Finset G := insert 0 ((A.erase 0).filter fun y => c y < s)

theorem card_Cset (A : Finset G) (c : G → ℝ) (s : ℝ) :
    (Cset A c s).card = ((A.erase 0).filter fun y => c y < s).card + 1 := by
  unfold Cset
  rw [card_insert_of_notMem]
  simp

/-- a nonempty set whose stabilizer is not `{0}` has at least two elements -/
theorem two_le_card_of_stab {W : Finset G} (hW : W.Nonempty) (hst : W.addStab ≠ {0}) : 2 ≤ W.card := by
  have h0 : (0 : G) ∈ W.addStab := hW.zero_mem_addStab
  have h1 : 2 ≤ W.addStab.card := by
    by_contra hc
    push Not at hc
    have : W.addStab.card = 1 := by
      have := card_pos.2 ⟨0, h0⟩; omega
    obtain ⟨a, ha⟩ := card_eq_one.1 this
    rw [ha, mem_singleton] at h0
    subst h0
    exact hst ha
  exact le_trans h1 card_addStab_le_card

/-- **8.166**: under (a) `C(s)+C(s') ⊆ A` and (b) (nontrivial stabiliser ⇒ cost or Kneser bound) for `s+s' < 1`,
`∑_A c < (|A|+x)/2` implies `(|A|-1)/2 + c(0) ≤ ∑_A c`. -/
theorem full_cost (A : Finset G) (h0A : (0 : G) ∈ A) (c : G → ℝ) (hc : ∀ y, 0 ≤ c y) (x : ℝ) (hx : 0 ≤ x)
    (ha : ∀ s s' : ℝ, 0 < s → 0 < s' → s + s' < 1 → Cset A c s + Cset A c s' ⊆ A)
    (hb : ∀ s s' : ℝ, 0 < s → 0 < s' → s + s' < 1 → (Cset A c s + Cset A c s').addStab ≠ {0} →
      ((Cset A c s + Cset A c s').card : ℝ) * (1 / 2 + x / 4) ≤ ∑ y ∈ Cset A c s + Cset A c s', c y ∨
      (Cset A c s).card + (Cset A c s').card ≤ (Cset A c s + Cset A c s').card + 1)
    (hlt : ∑ y ∈ A, c y < ((A.card : ℝ) + x) / 2) :
    ((A.card : ℝ) - 1) / 2 + c 0 ≤ ∑ y ∈ A, c y := by
  set r := A.card with hr
  set D := ∑ y ∈ A, c y with hD
  set E := A.erase 0 with hE
  have hDS : D = c 0 + ∑ y ∈ E, c y := by rw [hD, hE, add_sum_erase _ _ h0A]
  set S := ∑ y ∈ E, c y with hS
  have hEcard : E.card = r - 1 := by rw [hE, card_erase_of_mem h0A]
  have hr1 : 1 ≤ r := card_pos.2 ⟨0, h0A⟩
  by_contra hcon
  push Not at hcon
  have hSlt : S < ((r : ℝ) - 1) / 2 := by linarith
  have hr2 : 2 ≤ r := by
    by_contra hc
    have : r = 1 := by omega
    have : E.card = 0 := by omega
    rw [card_eq_zero] at this
    rw [this, sum_empty] at hS
    rw [hS] at hSlt
    have : (r : ℝ) = 1 := by exact_mod_cast (by omega : r = 1)
    linarith
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  -- choose `ε`
  have hg1 : 0 < ((r : ℝ) + x) / 2 - D := by linarith
  have hg2 : 0 < ((r : ℝ) - 1) / 2 - S := by linarith
  obtain ⟨ε, hε0, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ((r : ℝ) - 2) / 2 * ε < ((r : ℝ) + x) / 2 - D ∧
      ((r : ℝ) - 1) / 2 * ε < ((r : ℝ) - 1) / 2 - S := by
    set g := min (((r : ℝ) + x) / 2 - D) (((r : ℝ) - 1) / 2 - S) with hg
    have hg0 : 0 < g := lt_min hg1 hg2
    have hrpos : (0 : ℝ) < r := by linarith
    refine ⟨min (1 / 2) (g / r), lt_min (by norm_num) (div_pos hg0 hrpos),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_, ?_⟩
    · have h1 : min (1 / 2) (g / r) ≤ g / r := min_le_right _ _
      have h2 : (r : ℝ) / 2 * (g / r) = g / 2 := by field_simp
      have h3 : ((r : ℝ) - 2) / 2 * min (1 / 2) (g / r) ≤ (r : ℝ) / 2 * (g / r) :=
        mul_le_mul (by linarith) h1 (le_min (by norm_num) (div_pos hg0 hrpos).le) (by linarith)
      linarith [min_le_left (((r : ℝ) + x) / 2 - D) (((r : ℝ) - 1) / 2 - S)]
    · have h1 : min (1 / 2) (g / r) ≤ g / r := min_le_right _ _
      have h2 : (r : ℝ) / 2 * (g / r) = g / 2 := by field_simp
      have h3 : ((r : ℝ) - 1) / 2 * min (1 / 2) (g / r) ≤ (r : ℝ) / 2 * (g / r) :=
        mul_le_mul (by linarith) h1 (le_min (by norm_num) (div_pos hg0 hrpos).le) (by linarith)
      linarith [min_le_right (((r : ℝ) + x) / 2 - D) (((r : ℝ) - 1) / 2 - S)]
  set u := 1 - ε with hu
  have hu0 : 0 < u := by linarith
  -- the Kneser claim on `(0,u)`
  have claim : ∀ t, 0 < t → t < u →
      (Cset A c t).card + (Cset A c (u - t)).card ≤ (Cset A c t + Cset A c (u - t)).card + 1 := by
    intro t ht0 htu
    set V := Cset A c t
    set U := Cset A c (u - t)
    set W := V + U with hW
    have hWA : W ⊆ A := ha t (u - t) ht0 (by linarith) (by linarith)
    have h0V : (0 : G) ∈ V := mem_insert_self _ _
    have h0U : (0 : G) ∈ U := mem_insert_self _ _
    have hVW : V ⊆ W := fun v hv => by
      have := add_mem_add hv h0U; rwa [add_zero] at this
    have hUW : U ⊆ W := fun v hv => by
      have := add_mem_add h0V hv; rwa [zero_add] at this
    have hWne : W.Nonempty := ⟨0, hVW h0V⟩
    by_cases hst : W.addStab = {0}
    · have hk := add_kneser V U
      have e : ∀ X : Finset G, X + {0} = X := fun X => by ext v; simp [mem_add]
      rw [← hW, hst, e, e, card_singleton] at hk
      omega
    · rcases hb t (u - t) ht0 (by linarith) (by linarith) hst with hcost | hk
      · exfalso
        have hW2 : 2 ≤ W.card := two_le_card_of_stab hWne hst
        -- elements outside `W` cost at least `u/2`
        have hout : ∀ y ∈ A \ W, u / 2 ≤ c y := by
          intro y hy
          rw [mem_sdiff] at hy
          have hy0 : y ≠ 0 := fun h => hy.2 (h ▸ hVW h0V)
          have h1 : t ≤ c y := by
            by_contra hc; push Not at hc
            exact hy.2 (hVW (mem_insert_of_mem (mem_filter.2 ⟨mem_erase.2 ⟨hy0, hy.1⟩, hc⟩)))
          have h2 : u - t ≤ c y := by
            by_contra hc; push Not at hc
            exact hy.2 (hUW (mem_insert_of_mem (mem_filter.2 ⟨mem_erase.2 ⟨hy0, hy.1⟩, hc⟩)))
          linarith
        have hsplit : D = ∑ y ∈ W, c y + ∑ y ∈ A \ W, c y := by
          rw [hD, ← sum_sdiff hWA]; ring
        have hout' : ((A \ W).card : ℝ) * (u / 2) ≤ ∑ y ∈ A \ W, c y := by
          have := sum_le_sum hout
          rwa [sum_const, nsmul_eq_mul] at this
        have hcardsd : ((A \ W).card : ℝ) = r - W.card := by
          rw [card_sdiff_of_subset hWA]; push_cast [card_le_card hWA]; ring
        rw [hcardsd] at hout'
        have hW2' : (2 : ℝ) ≤ W.card := by exact_mod_cast hW2
        have hcoef : 0 ≤ 1 / 2 + x / 4 - u / 2 := by linarith
        have : D ≥ (r : ℝ) * u / 2 + 2 * (1 / 2 + x / 4 - u / 2) := by
          nlinarith [mul_le_mul_of_nonneg_right hW2' hcoef]
        rw [hu] at this
        nlinarith
      · exact hk
  -- the cost line on `E`
  have hline := cost_line c hc hu0 E (by
    intro t ht0 htu
    have h1 := claim t ht0 htu
    rw [card_Cset, card_Cset, ← hE] at h1
    have h2 : (Cset A c t + Cset A c (u - t)).card ≤ A.card :=
      card_le_card (ha t (u - t) ht0 (by linarith) (by linarith))
    rw [hEcard]; omega)
  rw [hEcard] at hline
  have hr1' : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr1]; push_cast; ring
  rw [hr1'] at hline
  rw [hu] at hline
  nlinarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.full_cost
