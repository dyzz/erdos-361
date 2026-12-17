module
public import Shortcut.W8LOW.Low.DenseModel
public import Shortcut.W8LOW.Low.PrimeIdx
public import Shortcut.W8LOW.Low.Norm

@[expose] public section


/-! # W8LOW: (L3) of prop:cj-lowcut at model level

* `vert_of_lt`: top layer nonempty by `d`, `r < ℓ` ⇒ `0 × ℤ/ℓ ⊆ U`;
* `L3_model`: unpaid, dense zero `U`-class (`φ_0 > d/2`), `n = ⌊1/d⌋`, `ℓ ≥ n+3` ⇒
  `r ≥ n+3` or `(n+1)(n+2) < 2((n+3) r - J)`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Set CoreJia Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

local notation "G" => ZMod q × ZMod ℓ

theorem vert_of_lt (X : Model q ℓ) (htop : 0 < X.topMass) {U : AddSubgroup G}
    (hr : (actSet (lift X) X.d U).card < ℓ) : ∀ t : ZMod ℓ, ((0, t) : G) ∈ U := by
  obtain ⟨g, e, he, hed⟩ := top_point X htop
  have hadm := lift_admissible X
  have h1 : ((0, 1) : G) ∈ U := by
    by_contra h01
    -- `t ↦ (g,t) mod U` is injective into the active classes
    have hmem : ∀ t : ZMod ℓ, (((g, t) : G) : G ⧸ U) ∈ actSet (lift X) X.d U := by
      intro t
      rw [mem_actSet]
      refine ⟨(g, t), mem_lab.2 rfl, e, ?_, hed⟩
      exact X.valid.nested _ _ (val_le_pred t) le_rfl g he
    have hinj : Function.Injective fun t : ZMod ℓ => (((g, t) : G) : G ⧸ U) := by
      intro s t hst
      by_contra hne
      have hd : ((0, t - s) : G) ∈ U := by
        have := QuotientAddGroup.eq.1 hst
        have e : -((g, s) : G) + (g, t) = (0, t - s) := by ext <;> simp; abel
        rwa [e] at this
      have : Fact ℓ.Prime := ⟨X.prime⟩
      have hu : (t - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      apply h01
      have : ((0, 1) : G) = ((t - s)⁻¹).val • ((0, t - s) : G) := by
        ext
        · simp
        · simp only [Prod.smul_mk, nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id', id_eq]
          rw [inv_mul_cancel₀ hu]
      rw [this]; exact U.nsmul_mem hd _
    have hc : ℓ ≤ (actSet (lift X) X.d U).card := by
      have := Finset.card_le_card_of_injOn (fun t : ZMod ℓ => (((g, t) : G) : G ⧸ U))
        (s := Finset.univ) (fun t _ => hmem t) (hinj.injOn)
      simpa [ZMod.card] using this
    omega
  intro t
  have : ((0, t) : G) = t.val • ((0, 1) : G) := by ext <;> simp
  rw [this]; exact U.nsmul_mem h1 _

/-- **(L3)** -/
theorem L3_model (X : Model q ℓ) (hu : ¬ X.Paid) {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d)
    (hρ : a ∈ X.layers 0 ρ) (hleast : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t) (htop : 0 < X.topMass)
    {U : AddSubgroup G} (hφ : X.d / 2 < phi (lift X) X.d U 0)
    {n : ℕ} (hn1 : 1 ≤ n) (hnd : (n : ℝ) * X.d ≤ 1) (hnd' : 1 < ((n : ℝ) + 1) * X.d) (hℓ : n + 3 ≤ ℓ) :
    n + 3 ≤ (actSet (lift X) X.d U).card ∨
      ((n : ℝ) + 1) * (n + 2) < 2 * ((n + 3) * ((actSet (lift X) X.d U).card : ℝ) - U.index) := by
  set r := (actSet (lift X) X.d U).card
  rcases le_or_gt ℓ r with h | h
  · left; omega
  right
  have hU := vert_of_lt X htop h
  have hrd : 1 / 2 < r * X.d - U.index * X.bound := by
    by_contra hc; push Not at hc
    exact hu (dense_paid X ha had hρ hleast (X.half.trans (by norm_num)) hU hφ hc)
  have hd := X.positive
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hA := env_ge_band n (d := X.d) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hB := env_ge_gap hn1 (d := X.d) (by rw [div_le_iff₀ (by positivity)]; linarith)
    (by rw [le_div_iff₀ hn]; linarith)
  have hb := env_le_bound X
  have hJr : (r : ℝ) ≤ U.index := by
    have := cls_card_le_index (Ω := lift X) U X.d
    rwa [← actSet_eq_cls (lift_admissible X)] at this
  have hJ := index_pos U
  set J : ℝ := (U.index : ℝ)
  set D : ℝ := ((n : ℝ) + 1) * (n + 2)
  have hD : 0 < D := by positivity
  have hA' : J / D ≤ J * X.bound := by
    have : 1 / D ≤ X.bound := by simp only [D]; linarith
    calc J / D = J * (1 / D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hJ.le
  have hB' : J * (X.d - 1 / ((n : ℝ) + 1)) ≤ J * X.bound := mul_le_mul_of_nonneg_left (by linarith) hJ.le
  set ds : ℝ := ((n : ℝ) + 3) / D
  rcases le_total X.d ds with h1 | h1
  · -- `r d* - 1/2 > J/D`
    have : (r : ℝ) * X.d ≤ r * ds := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h2 : J / D < r * ds - 1 / 2 := by linarith
    simp only [ds] at h2
    rw [div_lt_iff₀ hD] at h2
    have : (r : ℝ) * ((n + 3) / D) * D = r * (n + 3) := by field_simp
    nlinarith
  · have h2 : (J - r) * ds ≤ (J - r) * X.d := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : (J - r) * X.d < J / ((n : ℝ) + 1) - 1 / 2 := by
      have : J * (X.d - 1 / ((n : ℝ) + 1)) = J * X.d - J / ((n : ℝ) + 1) := by ring
      nlinarith
    have h4 : (J - r) * ((n : ℝ) + 3) < J * (n + 2) - D / 2 := by
      have e1 : (J - r) * ds * D = (J - r) * ((n : ℝ) + 3) := by simp only [ds]; field_simp
      have e2 : (J / ((n : ℝ) + 1) - 1 / 2) * D = J * (n + 2) - D / 2 := by simp only [D]; field_simp
      have := mul_lt_mul_of_pos_right (h2.trans_lt h3) hD
      linarith
    simp only [D] at h4 ⊢
    nlinarith

end Shortcut.W8LOW.Low
