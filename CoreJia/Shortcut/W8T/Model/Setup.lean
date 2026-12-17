module
public import Shortcut.W8T.Model.TRows
public import Shortcut.W8T.Model.Merge
public import Shortcut.W8LOW.Low.IdxModel
public import Shortcut.W8LOW.Low.ThreeQuotModel

@[expose] public section


/-!
# Common model-level setup for §8.9

`RC X a ρ`: the clauses of a reduced counterexample used in §8.9 (unpaid, `p ∣ q ⇒ p ∣ η`, zero time only at the
origin, first clock `(a,ρ)`, positive top layer), in W8LOW's format. Coordinates `G/H ≃+ ℤ/n`, residues of the target,
budget rows `B = bound/d ≥ 1 - h/4`, `B ≥ 1/n`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Finset
open scoped Classical

namespace Shortcut.W8T.Model
open CoreJia Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations Shortcut.W8LOW.Low Shortcut.W8LOW.W8

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

/-- the clauses of a reduced unpaid model with first clock `(a, ρ)` -/
structure RC (X : Model q ℓ) (a : ℝ) (ρ : ZMod q) : Prop where
  unpaid : ¬ X.Paid
  div : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val
  z0 : ∀ i g, (0 : ℝ) ∈ X.layers i g → i = 0 ∧ g = 0
  ha : 0 < a
  had : a ≤ X.d
  root : a ∈ X.layers 0 ρ
  least : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t
  top : 0 < X.topMass


/-- coordinates on the cyclic quotient -/
theorem exists_coord (X : Model q ℓ) (H : AddSubgroup (ZMod q × ZMod ℓ)) {n : ℕ} (hn : H.index = n) :
    ∃ _ : NeZero n, Nonempty (((ZMod q × ZMod ℓ) ⧸ H) ≃+ ZMod n) := by
  have := model_cyclic X
  have hcyc : IsAddCyclic ((ZMod q × ZMod ℓ) ⧸ H) :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)
  exact ⟨⟨by rw [← hn]; exact AddSubgroup.index_ne_zero_of_finite⟩,
    ⟨(zmodAddCyclicAddEquiv hcyc).symm.trans (ZMod.ringEquivCongr hn).toAddEquiv⟩⟩

theorem coord_ne_zero {X : Model q ℓ} {H : AddSubgroup (ZMod q × ZMod ℓ)} {n : ℕ} [NeZero n]
    (e : ((ZMod q × ZMod ℓ) ⧸ H) ≃+ ZMod n) (hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H) :
    e (((X.eta, -1) : ZMod q × ZMod ℓ) : (ZMod q × ZMod ℓ) ⧸ H) ≠ 0 := by
  intro h
  rw [AddEquivClass.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff] at h
  exact hν h

namespace RC
variable {X : Model q ℓ} {a : ℝ} {ρ : ZMod q}

theorem clock (R : RC X a ρ) : Clock (lift X) (X.eta, -1) (ρ, 0) a X.d :=
  lift_clock X R.ha R.had R.root R.least

/-- the target vanishes in every quotient of order `≤ 5` -/
theorem dvd_small (R : RC X a ρ) (hd3 : X.d ≤ 1 / 3) (H : AddSubgroup (ZMod q × ZMod ℓ))
    {n : ℕ} [NeZero n] (e : ((ZMod q × ZMod ℓ) ⧸ H) ≃+ ZMod n) (m : ℕ) (hm : m ∣ n) (hm5 : m ≤ 5) :
    m ∣ (e (((X.eta, -1) : ZMod q × ZMod ℓ) : (ZMod q × ZMod ℓ) ⧸ H)).val := by
  by_contra hc
  refine indices_small X R.unpaid R.div (by linarith) m hm5 ⟨(psi e m hm).ker, ?_, psi_index e m hm⟩
  rw [AddMonoidHom.mem_ker, psi_apply, ZMod.natCast_eq_zero_iff]; exact hc

/-- `S = n·score/d > n·bound/d` -/
theorem score_gt (R : RC X a ρ) {H : AddSubgroup (ZMod q × ZMod ℓ)} {n : ℕ} (hn : H.index = n) :
    (n : ℝ) * (X.bound / X.d) < H.index * prefixMass (lift X) X.d / X.d := by
  have hd := X.positive
  have hI := index_pos H
  have h1 : X.bound < X.score X.d := lt_of_not_ge R.unpaid
  rw [prefixMass_lift, ← hn, mul_div_assoc]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h1 hd) hI

end RC

theorem bound_nonneg (X : Model q ℓ) : 0 ≤ X.bound := (envelope_nonneg X.d).trans (env_le_bound X)

/-- `B ≥ 1 - h/4` for `d ≤ 1/3` (eq:cj-Slow) -/
theorem B_quarter (X : Model q ℓ) (hd3 : X.d ≤ 1 / 3) : 1 - (1 / X.d) / 4 ≤ X.bound / X.d := by
  have hd := X.positive
  rcases le_total (1 / 4) X.d with h | h
  · have := (B_lower X (k := 3) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)).1
    norm_num at this ⊢; linarith
  · have h4 : (4 : ℝ) ≤ 1 / X.d := by rw [le_div_iff₀ hd]; linarith
    have := div_nonneg (bound_nonneg X) hd.le
    linarith

/-- `B ≥ 1/n` for an index `n` of a subgroup avoiding the target (lem:cj-gate (i)) -/
theorem B_index (X : Model q ℓ) (H : AddSubgroup (ZMod q × ZMod ℓ)) (hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H)
    {n : ℕ} (hn : H.index = n) : 1 ≤ (n : ℝ) * (X.bound / X.d) := by
  have hd := X.positive
  have hn0 : (0 : ℝ) < n := by rw [← hn]; exact index_pos H
  have gi := gate_i X H hν
  rw [hn, div_le_iff₀ hn0] at gi
  rw [show (n : ℝ) * (X.bound / X.d) = X.bound * n / X.d by ring, le_div_iff₀ hd]
  linarith

end Shortcut.W8T.Model
