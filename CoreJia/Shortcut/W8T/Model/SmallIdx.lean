module
public import Shortcut.W8T.Model.Setup
public import Shortcut.W8T.Model.SmallLow
public import Shortcut.W8T.Model.SmallHigh
public import Shortcut.W8T.Model.Budget
public import Shortcut.W8LOW.Low.Cost

@[expose] public section


/-!
# `prop:cj-smallidx` (8.179) at model level

`smallidx`: an unpaid model with the clauses `RC` of a reduced counterexample, `1/7 ≤ d ≤ 1/3`: the minimal half-full
index is not `8, 9, 16, 18`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Finset
open scoped Classical

namespace Shortcut.W8T.Model
open CoreJia Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.W8

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

/-- normalising the target by a unit -/
theorem normalize4 {Q : Type*} [AddCommGroup Q] {n : ℕ} (hn : n = 8 ∨ n = 9 ∨ n = 16 ∨ n = 18) (e0 : Q ≃+ ZMod n)
    (y : Q) (h0 : e0 y ≠ 0) (h2 : 2 ∣ n → 2 ∣ (e0 y).val) (h3 : 3 ∣ n → 3 ∣ (e0 y).val)
    (h4 : 4 ∣ n → 4 ∣ (e0 y).val) :
    ∃ (e : Q ≃+ ZMod n) (c : ℕ), ((n, c) = (8, 4) ∨ (n, c) = (9, 3) ∨ (n, c) = (16, 4) ∨ (n, c) = (16, 8) ∨
      (n, c) = (18, 6)) ∧ e y = (c : ℕ) := by
  generalize ht : e0 y = t at h0 h2 h3 h4
  rcases hn with rfl | rfl | rfl | rfl
  · have key : ∀ t : ZMod 8, t ≠ 0 → 4 ∣ t.val → ∃ u v : ZMod 8, u * v = 1 ∧ u * t = 4 := by decide
    obtain ⟨u, v, huv, hut⟩ := key t h0 (h4 (by norm_num))
    exact ⟨e0.trans (mulE u v huv), 4, by simp, by simp only [AddEquiv.trans_apply, ht]; exact hut⟩
  · have key : ∀ t : ZMod 9, t ≠ 0 → 3 ∣ t.val → ∃ u v : ZMod 9, u * v = 1 ∧ u * t = 3 := by decide
    obtain ⟨u, v, huv, hut⟩ := key t h0 (h3 (by norm_num))
    exact ⟨e0.trans (mulE u v huv), 3, by simp, by simp only [AddEquiv.trans_apply, ht]; exact hut⟩
  · have key : ∀ t : ZMod 16, t ≠ 0 → 4 ∣ t.val →
        ∃ u v : ZMod 16, u * v = 1 ∧ (u * t = 4 ∨ u * t = 8) := by decide
    obtain ⟨u, v, huv, hut | hut⟩ := key t h0 (h4 (by norm_num))
    · exact ⟨e0.trans (mulE u v huv), 4, by simp, by simp only [AddEquiv.trans_apply, ht]; exact hut⟩
    · exact ⟨e0.trans (mulE u v huv), 8, by simp, by simp only [AddEquiv.trans_apply, ht]; exact hut⟩
  · have key : ∀ t : ZMod 18, t ≠ 0 → 2 ∣ t.val → 3 ∣ t.val → ∃ u v : ZMod 18, u * v = 1 ∧ u * t = 6 := by
      decide
    obtain ⟨u, v, huv, hut⟩ := key t h0 (h2 (by norm_num)) (h3 (by norm_num))
    exact ⟨e0.trans (mulE u v huv), 6, by simp, by simp only [AddEquiv.trans_apply, ht]; exact hut⟩

/-- `B ≤ 1` in an unpaid model with `d ≤ 1` -/
theorem B_le_one {X : Model q ℓ} (hu : ¬ X.Paid) (hd1 : X.d ≤ 1) : X.bound / X.d ≤ 1 := by
  have hd := X.positive
  have h1 := gate_ii X hu
  have h2 := hd_le X.d hd.le 1 le_rfl (by push_cast; linarith)
  rw [div_le_one hd]; push_cast at h2; linarith

/-- every `ν`-avoiding subgroup of an unpaid reduced model has index `≥ 7` (`d ≤ 1/3`) -/
theorem RC.idx7 {X : Model q ℓ} {a : ℝ} {ρ : ZMod q} (R : RC X a ρ) (hℓ : 7 ≤ ℓ) (hd3 : X.d ≤ 1 / 3)
    (K : AddSubgroup (ZMod q × ZMod ℓ)) (hK : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ K) : 7 ≤ K.index :=
  allowed_ge7 (idx_allowed X R.unpaid R.div (L := 7) (h' := 3) hℓ le_rfl le_rfl (by push_cast; linarith) K hK)

/-- **prop:cj-smallidx** (8.179), model level: the minimal half-full index is not `8, 9, 16, 18` -/
theorem smallidx {X : Model q ℓ} {a : ℝ} {ρ : ZMod q} (R : RC X a ρ) (hℓ : 7 ≤ ℓ) (hd7 : 1 / 7 ≤ X.d)
    (hd3 : X.d ≤ 1 / 3) (H : AddSubgroup (ZMod q × ZMod ℓ)) (hσH : ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H)
    (hνH : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H) (y : (ZMod q × ZMod ℓ) ⧸ H) (hy : HalfFull (lift X) a X.d H y)
    (hmin : ∀ K : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ K →
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ K → K.index < H.index → ∀ k, ¬ HalfFull (lift X) a X.d K k) :
    H.index ≠ 8 ∧ H.index ≠ 9 ∧ H.index ≠ 16 ∧ H.index ≠ 18 := by
  by_contra hcon
  have hn4 : H.index = 8 ∨ H.index = 9 ∨ H.index = 16 ∨ H.index = 18 := by tauto
  have hd := X.positive
  have C := R.clock
  have hn8 : 8 ≤ H.index := by omega
  -- the integer `m = ⌊h⌋`, at most `6`
  obtain ⟨m, hm3, hm6, hmd, hmd1⟩ : ∃ m : ℕ, 3 ≤ m ∧ m ≤ 6 ∧ (m : ℝ) * X.d ≤ 1 ∧ 1 ≤ ((m : ℝ) + 1) * X.d := by
    rcases le_total (1 / 4) X.d with h4 | h4
    · exact ⟨3, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
    rcases le_total (1 / 5) X.d with h5 | h5
    · exact ⟨4, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
    rcases le_total (1 / 6) X.d with h6 | h6
    · exact ⟨5, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨6, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd1 : 1 / ((m : ℝ) + 1) ≤ X.d := by rw [div_le_iff₀ (by positivity)]; linarith
  have hd2 : X.d ≤ 1 / (m : ℝ) := by rw [le_div_iff₀ hm0]; linarith
  rcases le_total X.d (2 * a) with hx | hx
  · -- `x ≥ 1/2`
    have h := smallidx_high C hx hy hn8 hmin (fun K _ hK => R.idx7 hℓ hd3 K hK) hm3 hm6 hmd hmd1
      (b := X.bound)
      (by
        have := gate_i X H hνH
        rw [div_le_iff₀ (index_pos H)] at this; linarith)
      ((env_ge_gap (by omega) hd1 hd2).trans (env_le_bound X))
      ((env_ge_band m hd1).trans (env_le_bound X))
    rw [prefixMass_lift] at h
    exact R.unpaid h
  · -- `x ≤ 1/2`
    obtain ⟨n, hn⟩ : ∃ n, H.index = n := ⟨_, rfl⟩
    rw [hn] at hn4
    obtain ⟨_, ⟨e0⟩⟩ := exists_coord X H hn
    obtain ⟨e, c, hnc, hc⟩ := normalize4 hn4 e0 _ (coord_ne_zero e0 hνH)
      (fun h => R.dvd_small hd3 H e0 2 h (by norm_num)) (fun h => R.dvd_small hd3 H e0 3 h (by norm_num))
      (fun h => R.dvd_small hd3 H e0 4 h (by norm_num))
    obtain ⟨K, L, T⟩ := trows C (lift_hz X R.z0) hσH hd3 e
    rw [hc] at T
    have hZ : (halfZ (lift X) a X.d H e).Nonempty := ⟨e y, by simpa [halfZ] using hy⟩
    have hBl := B_lower X (k := m) (by omega) hd1 hd2
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hm2 : (0 : ℝ) < ((m : ℝ) + 1) * (m + 2) := by positivity
    have r1 : (m : ℝ) + 1 - 1 / X.d ≤ (m + 1) * (X.bound / X.d) := by
      have := mul_le_mul_of_nonneg_left hBl.1 hm1.le
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ hm1.ne'] at this
    have r2 : 1 / X.d ≤ ((m : ℝ) + 1) * (m + 2) * (X.bound / X.d) := by
      have := mul_le_mul_of_nonneg_left hBl.2 hm2.le
      rwa [mul_div_cancel₀ _ hm2.ne'] at this
    have r3 : m = 3 → 14 ≤ 79 * (X.bound / X.d) ∧ 28 - 1 / X.d ≤ 138 * (X.bound / X.d) := by
      rintro rfl
      have h := env_small3 (d := X.d) (by norm_num at hd1 ⊢; linarith) hd3
      have hE := env_le_bound X
      constructor
      · rw [mul_div_assoc', le_div_iff₀ hd]; linarith
      · rw [mul_div_assoc', le_div_iff₀ hd, sub_mul, one_div, inv_mul_cancel₀ hd.ne']; linarith
    have hS := smallidx_low hnc hm3 hm6 T hZ ?_ (by rw [div_le_div_iff₀ hd (by norm_num)]; linarith)
      (by rw [le_div_iff₀ hd]; exact hmd) (by rw [div_le_iff₀ hd]; exact hmd1)
      (div_nonneg (bound_nonneg X) hd.le) (B_le_one R.unpaid (by linarith)) (B_index X H hνH hn)
      (fun h => (r3 h).1) (fun h => by subst h; push_cast at r1; linarith) (fun h => (r3 h).2)
      (fun _ => r2) (fun _ => r1)
    · exact absurd hS (not_le.2 (R.score_gt hn))
    · intro hn' hc8 z hz z' hz' h
      have hnm : n = 2 * (n / 2) := by omega
      refine halfZ_inj C hσH hn hnm e ?_ (fun K hσK hνK hK k => hmin K hσK hνK (by omega) k) hz hz' h
      rw [hc]
      simp only [Prod.mk.injEq] at hnc
      rcases hnc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · decide
      · omega
      · decide

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.smallidx
