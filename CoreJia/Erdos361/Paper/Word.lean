module
public import Erdos361.Paper.Defs

@[expose] public section


/-!
# The word inequality (L) and the elementary rows

Paper (E361_Unified): formula (L) of §10 (variants in §§8, 9, 12), the first paragraph of
"底层独占时的短反射" in §10, and the consequences of the transfer (T) of §6.

Times are not rescaled: the target is `(1, ν)` and the cutoff is `d`.  All final statements are
normalised (`r = 1/d`, `l i = L π M d i / d`, `v i = V π M ν d i / d`, `W = 2B/d`), as in `Rows`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJiaR7 (InMul relSup RelSource safe)
open CoreJiaR7Counted
open Shortcut.W8UP (miss miss_le miss_le_long half_of_hole layer_rel reflect_window pair_safe V0_pos)

namespace Erdos361.Paper

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {M : G → Set ℝ} {ν : G} {d : ℝ}

/-! ### The word inequality -/

/-- The top safe layer up to time `K` reflects into the complement of `X_0`. -/
private theorem word_top_le_miss (K : ℝ) :
    prefixMass (layer π (safe M ν) (Nat.card π.ker - 1)) K ≤
      mass (miss (layer π M 0) (π ν) K) := by
  have h := prefixMass_mono_set
    (X := fun h => layer π (safe M ν) (Nat.card π.ker - 1) h ∩ Icc 0 K)
    (Y := miss (layer π M 0) (π ν) K) (fun h t ht => ⟨ht.2, fun _ => top_hole ht.1⟩) K
  rw [prefixMass_inter_Icc] at h
  refine h.trans (le_of_eq ?_)
  have e : (fun h => miss (layer π M 0) (π ν) K h ∩ Icc 0 K) = miss (layer π M 0) (π ν) K :=
    funext fun h => inter_eq_left.mpr inter_subset_left
  exact congrArg mass e

/-- (L) before normalisation and before the vacancy bound is inserted. -/
private theorem word_raw (hp : (Nat.card π.ker).Prime) (hM : RelSource M) (hd : 0 < d)
    (j : ℕ) (w : List ℕ) (hV : 0 < V π M ν d j) (hw : ∀ i ∈ w, 0 < L π M d i)
    (htop : Nat.card π.ker - 1 ≤ j + w.sum) :
    V π M ν d j + (w.map (L π M d)).sum ≤
      (1 - prefixMass (layer π M 0) 1) + (((w.length : ℝ) + 1) * d - 1) / 2 +
        max 0 (((w.length : ℝ) + 1) * d - 1) / 2 := by
  obtain ⟨h1, h, t, ht, ht0, htK⟩ := word_growth hM hp hd.le j hV w hw
  rw [min_eq_right htop] at h1 ht
  push_cast at h1 htK
  set K : ℝ := ((w.length : ℝ) + 1) * d with hK
  have hK0 : 0 ≤ K := by positivity
  have hC := layer_rel hM hp
  have hCm : ∀ q, MeasurableSet (layer π M 0 q) := fun q => (hC.closed q).measurableSet
  have h2 := word_top_le_miss (π := π) (M := M) (ν := ν) K
  rcases le_total K 1 with hK1 | hK1
  · have h3 := miss_le hCm (π ν) hK0 hK1
    have h4 := half_of_hole hC (h := 1 - K) (by linarith) (by linarith) (top_hole ht)
    rw [max_eq_left (by linarith)]
    linarith
  · have h3 := miss_le_long hCm (π ν) hK1
    rw [max_eq_right (by linarith)]
    linarith

/-- **(L)**: a word of `w.length + 1` positive layers, one of them safe, with index sum at least
`m = p - 1`; field `word` of `Rows`. -/
theorem row_word (hp : (Nat.card π.ker).Prime) (hM : RelSource M) (hd : 0 < d) (_hd2 : d ≤ 1 / 2)
    (hvac : (1 - prefixMass (layer π M 0) 1) / d ≤
      Phi (L π M d 0 / d) (1 - L π M d 0 / d)) :
    ∀ (j : ℕ) (w : List ℕ), w ≠ [] → 0 < V π M ν d j / d → (∀ i ∈ w, 0 < L π M d i / d) →
      Nat.card π.ker - 1 ≤ j + w.sum →
      V π M ν d j / d + (w.map (fun i => L π M d i / d)).sum ≤
        Phi (L π M d 0 / d) (1 - L π M d 0 / d) + (((w.length : ℝ) + 1) - 1 / d) / 2 +
          max 0 (((w.length : ℝ) + 1) - 1 / d) / 2 := by
  intro j w _ hV hw htop
  have h := word_raw hp hM hd j w ((div_pos_iff_of_pos_right hd).mp hV)
    (fun i hi => (div_pos_iff_of_pos_right hd).mp (hw i hi)) htop
  have e1 : (w.map (fun i => L π M d i / d)).sum = (w.map (L π M d)).sum / d := by
    simp only [div_eq_mul_inv]
    exact List.sum_map_mul_right ..
  have e2 : ((w.length : ℝ) + 1) - 1 / d = (((w.length : ℝ) + 1) * d - 1) / d := by
    field_simp
  have e3 : max 0 ((((w.length : ℝ) + 1) * d - 1) / d) =
      max 0 (((w.length : ℝ) + 1) * d - 1) / d := by
    rw [← max_div_div_right hd.le, zero_div]
  have h' := div_le_div_of_nonneg_right h hd.le
  rw [e1, e2, e3]
  simp only [add_div] at h'
  rw [div_right_comm _ (2 : ℝ) d, div_right_comm _ (2 : ℝ) d] at h'
  linarith

/-! ### Elementary rows -/

theorem row_l_nonneg (hd : 0 < d) : ∀ i, 0 ≤ L π M d i / d :=
  fun i => div_nonneg (L_nonneg i) hd.le

theorem row_v_nonneg (hd : 0 < d) : ∀ i, 0 ≤ V π M ν d i / d :=
  fun i => div_nonneg (V_nonneg i) hd.le

theorem row_v_le_l (hd : 0 < d) : ∀ i, V π M ν d i / d ≤ L π M d i / d :=
  fun i => div_le_div_of_nonneg_right (contain i) hd.le

theorem row_l_anti (hd : 0 < d) : Antitone (fun i => L π M d i / d) :=
  fun _ _ hij => div_le_div_of_nonneg_right (L_anti hij) hd.le

theorem row_v_anti (hd : 0 < d) : Antitone (fun i => V π M ν d i / d) :=
  fun _ _ hij => div_le_div_of_nonneg_right (V_anti hij) hd.le

theorem row_l_le_one (hd : 0 < d) : ∀ i, L π M d i / d ≤ 1 :=
  fun i => (div_le_one hd).mpr (boxL hd.le i)

theorem row_l_zero : ∀ i, Nat.card π.ker ≤ i → L π M d i / d = 0 :=
  fun _ hi => by rw [L_zero_of_ge hi, zero_div]

/-! ### Transfer: rows of a hypothetical failure -/

private theorem l0_raw {B : ℝ} (hπ : Function.Surjective π) (hM : RelSource M) (hd : 0 < d)
    (hd2 : d ≤ 1 / 2) (hq : relSup (π ν) d ≤ B)
    (hfail : 2 * B < prefixMass M d + prefixMass (safe M ν) d) : 2 * B < L π M d 0 := by
  have h := hfail.trans_le (qt hπ hM hd.le (by linarith))
  rcases lt_max_iff.mp h with h | h
  · linarith
  · exact h

/-- (T): `L_0 > W`. -/
theorem row_l0 {B : ℝ} (hπ : Function.Surjective π) (hM : RelSource M) (hd : 0 < d)
    (hd2 : d ≤ 1 / 2) (hq : relSup (π ν) d ≤ B)
    (hfail : 2 * B < prefixMass M d + prefixMass (safe M ν) d) :
    2 * B / d < L π M d 0 / d :=
  div_lt_div_of_pos_right (l0_raw hπ hM hd hd2 hq hfail) hd

theorem row_v0 (hπ : Function.Surjective π) (hM : RelSource M) (hd : 0 < d)
    (hJ : 0 < prefixMass (safe M ν) d) : 0 < V π M ν d 0 / d :=
  div_pos (V0_pos hπ hM hJ) hd

/-- `V_m = 0`. -/
theorem row_v_top {B : ℝ} (hπ : Function.Surjective π) (hM : RelSource M) (hd : 0 < d)
    (hd2 : d ≤ 1 / 2) (hq : relSup (π ν) d ≤ B)
    (hfail : 2 * B < prefixMass M d + prefixMass (safe M ν) d) :
    ∀ i, Nat.card π.ker - 1 ≤ i → V π M ν d i / d = 0 := by
  intro i hi
  have h0 := l0_raw hπ hM hd hd2 hq hfail
  have hm : V π M ν d (Nat.card π.ker - 1) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have h := pair_safe hM hd.le (by linarith) (r := Nat.card π.ker - 1) (by omega) hpos
    rw [Nat.sub_self] at h
    linarith
  rw [le_antisymm ((V_anti hi).trans hm) (V_nonneg i), zero_div]

/-! ### Short reflection -/

/-- Short reflection beyond the cutoff: `L_0 + V_0 ≤ d` when `d < 1/p`. -/
private theorem short_far (hp : (Nat.card π.ker).Prime) (hM : RelSource M) (hd : 0 < d)
    {g₁ : G} (hg₁ : Nat.card π.ker • g₁ = ν) (hdp : d < 1 / (Nat.card π.ker : ℝ)) :
    L π M d 0 + V π M ν d 0 ≤ d := by
  rcases le_or_gt (L π M d 0) (d / 2) with hL | hL
  · have := contain (π := π) (M := M) (η := ν) (d := d) 0
    linarith
  have hray := conductor hM hp hd hL
  set c : ℝ := 1 / (Nat.card π.ker : ℝ) with hc
  -- safe points up to `d` are at times `≥ c - d`
  have hlow : ∀ h t, t ∈ layer π (safe M ν) 0 h → c - d ≤ t := by
    intro h t ht
    by_contra hlt
    push Not at hlt
    exact short_point hM hp.pos hg₁ ht (hray _ (show 2 * (d - L π M d 0) ≤ c - t by linarith))
  rcases le_or_gt (c - d) d with hcd | hcd
  · have hw := reflect_window (X := layer π (safe M ν) 0) (Y := layer π M 0)
      (layer_measurable π (safe_measurable hM) 0)
      (fun h => (C_closed hM 0 h).measurableSet) hcd (sub_add_cancel c d) (π g₁)
      (fun h s t hs ht _ _ hst => short_point hM hp.pos hg₁ hs (by
        rw [← hc, show c - s = t by linarith]; exact ht))
    have h1 := prefixMass_split (layer π M 0) (c - d) d
    have h2 := prefixMass_le_self (layer π M 0) (d := c - d) (by linarith)
    have h3 : V π M ν d 0 ≤ mass (fun h => layer π (safe M ν) 0 h ∩ Icc (c - d) d) := by
      have e : (fun h => layer π (safe M ν) 0 h ∩ Icc 0 d) =
          fun h => layer π (safe M ν) 0 h ∩ Icc (c - d) d := by
        funext h
        ext t
        exact ⟨fun ht => ⟨ht.1, hlow h t ht.1, ht.2.2⟩,
          fun ht => ⟨ht.1, by linarith [ht.2.1], ht.2.2⟩⟩
      exact le_of_eq (congrArg mass e)
    have h4 : L π M d 0 = prefixMass (layer π M 0) d := rfl
    linarith
  · have hV : V π M ν d 0 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      obtain ⟨h, t, ht, htd⟩ := exists_point_of_pos hpos
      linarith [hlow h t ht, htd.2]
    linarith [boxL (π := π) (M := M) hd.le 0]

/-- Short reflection, field `short` of `Rows`. -/
theorem row_short (hp : (Nat.card π.ker).Prime) (hM : RelSource M) (hd : 0 < d)
    (_hd2 : d ≤ 1 / 2) :
    InMul (Nat.card π.ker) ν →
      L π M d 0 / d + V π M ν d 0 / d ≤ max 1 (2 - 1 / d / (Nat.card π.ker : ℝ)) := by
  rintro ⟨g₁, hg₁⟩
  rw [← add_div]
  rcases le_or_gt (1 / (Nat.card π.ker : ℝ)) d with h | h
  · refine le_max_of_le_right ?_
    rw [div_le_iff₀ hd]
    have e : (2 - 1 / d / (Nat.card π.ker : ℝ)) * d = 2 * d - 1 / (Nat.card π.ker : ℝ) := by
      rw [div_right_comm, sub_mul, div_mul_cancel₀ _ hd.ne']
    rw [e]
    exact shortH hM hp hg₁ h
  · exact le_max_of_le_left ((div_le_one hd).mpr (short_far hp hM hd hg₁ h))

/-! ### Paid staircases -/

private theorem paid_scale (f : ℝ → ℝ) {B : ℝ} (hd : 0 < d) (h : f d ≤ B) :
    2 * (1 / d * f (1 / (1 / d))) ≤ 2 * B / d := by
  rw [one_div_one_div, show 2 * (1 / d * f d) = 2 * f d / d by ring]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

omit [Fintype G] in
/-- The prime staircase is paid, field `active` of `Rows`. -/
theorem row_active {p : ℕ} {B : ℝ} (hd : 0 < d) :
    ¬ InMul p ν → stair p d ≤ B → 2 * (1 / d * stair p (1 / (1 / d))) ≤ 2 * B / d :=
  fun _ h => paid_scale (stair p) hd h

/-- The interval staircase is paid, field `env` of `Rows`. -/
theorem row_env {B : ℝ} (hd : 0 < d) :
    envelope d ≤ B → 2 * (1 / d * envelope (1 / (1 / d))) ≤ 2 * B / d :=
  fun h => paid_scale envelope hd h

end Erdos361.Paper
end
