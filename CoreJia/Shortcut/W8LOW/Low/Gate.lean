module
public import Shortcut.W8LOW.Cyc.CyclicOrdinary
public import Shortcut.W8LOW.Low.NormRows
public import Shortcut.W8LOW.Low.IndicesGroup
public import Shortcut.W8LOW.Low.Cost

@[expose] public section


/-!
# `lem:cj-gate` and `lem:cj-d23-indices` (i) at model level

* `index_le_ordinarySup` — lem:cj-compare (iii): the subgroup ray of `H ∌ ν` gives `d/[Q:H] ≤ V_Q(ν;d)`;
* `gate_i` — lem:cj-gate (i): `ν ∉ K ⇒ d/[G:K] ≤ bound(X)`;
* `score_le_cyc` — `score(X) ≤ max(h(d), δ_G(ν) d)` (eq:cj-gradelift + thm:cj-cyclic3c, the latter from the copy
  `Shortcut.W8LOW.Cyc.cyclic_ordinary_upper` of `Leanify.Cyclic3C`);
* `gate_ii` — lem:cj-gate (ii): an unpaid model has `bound(X) < h(d)`;
* `indices_i` — lem:cj-d23-indices (i): unpaid, `ν ∉ K`, `k d ≤ 1` ⇒ `[G:K] ≥ k+2`.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Finset

namespace Shortcut.W8LOW.Low
open CoreJia Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations

section Ray
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

open scoped Classical in
/-- the subgroup ray `Ω_g = [0,∞)` (`g ∈ H`), `∅` otherwise -/
def ray (H : AddSubgroup Q) (g : Q) : Set ℝ := if g ∈ H then Ici 0 else ∅

theorem ray_admissible (H : AddSubgroup Q) {ν : Q} (hν : ν ∉ H) : TargetAdmissible (ray H) ν where
  nonnegative g t ht := by
    unfold ray at ht; split_ifs at ht
    · exact ht
    · exact absurd ht (Set.notMem_empty t)
  closed g := by unfold ray; split_ifs; exacts [isClosed_Ici, isClosed_empty]
  origin := by unfold ray; rw [if_pos H.zero_mem]; exact Set.mem_Ici.mpr le_rfl
  additive g h s t hs ht := by
    unfold ray at *
    split_ifs at hs ht with h1 h2
    · rw [if_pos (H.add_mem h1 h2)]; exact Set.mem_Ici.mpr (add_nonneg (Set.mem_Ici.mp hs) (Set.mem_Ici.mp ht))
    all_goals exact absurd ‹_› (Set.notMem_empty _)
  avoids := by unfold ray; rw [if_neg hν]; exact Set.notMem_empty 1

theorem ray_mass (H : AddSubgroup Q) {d : ℝ} (hd : 0 ≤ d) : prefixMass (ray H) d = d / H.index := by
  classical
  unfold prefixMass
  have hterm : ∀ g, intervalMass (ray H g) d = if g ∈ H then d else 0 := by
    intro g
    unfold intervalMass ray
    split_ifs
    · rw [Set.inter_eq_right.mpr Set.Icc_subset_Ici_self, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter (· ∈ H)).card : ℝ) * H.index = Fintype.card Q := by
    have h1 := H.card_mul_index
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact_mod_cast h1
  have hI : (H.index : ℝ) ≠ 0 := by exact_mod_cast (AddSubgroup.index_ne_zero_of_finite (H := H))
  have hQ : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  rw [← hcard]
  ring

/-- **lem:cj-compare (iii)** -/
theorem index_le_ordinarySup (H : AddSubgroup Q) {ν : Q} (hν : ν ∉ H) {d : ℝ} (hd : 0 ≤ d) :
    d / H.index ≤ ordinarySup ν d := by
  rw [← ray_mass H hd]
  exact CoreJia.Ordinary.mass_le_ordinarySup (ray_admissible H hν) hd

end Ray

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

/-- **lem:cj-gate (i)** -/
theorem gate_i (X : Model q ℓ) (K : AddSubgroup (ZMod q × ZMod ℓ))
    (hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ K) : X.d / K.index ≤ X.bound := by
  have hd := X.positive
  have hI : 0 < K.index := Nat.pos_of_ne_zero (AddSubgroup.index_ne_zero_of_finite (H := K))
  by_cases hl : ℓ ∣ K.index
  · -- `d/[G:K] ≤ d/ℓ ≤ P_ℓ(d)`
    have hℓ : 0 < ℓ := by have := X.large; omega
    have h1 : (ℓ : ℝ) ≤ K.index := by exact_mod_cast Nat.le_of_dvd hI hl
    have h2 := stair_ge ℓ 1 (by have := X.large; omega) hℓ X.d
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_div, sub_zero] at h2
    have h3 : X.d / K.index ≤ X.d / ℓ := div_le_div_of_nonneg_left hd.le (by exact_mod_cast hℓ) h1
    exact h3.trans (h2.trans (stair_le_bound X))
  · obtain ⟨_, hmem, hη⟩ := gate_split X K hν hl
    set K₁ : AddSubgroup (ZMod q) := K.comap (AddMonoidHom.inl (ZMod q) (ZMod ℓ))
    have hK : K = K₁.prod ⊤ := by
      ext ⟨g, y⟩
      simp only [AddSubgroup.mem_prod, AddSubgroup.mem_top, and_true, K₁, AddSubgroup.mem_comap,
        AddMonoidHom.inl_apply]
      exact hmem g y
    have hidx : K.index = K₁.index := by rw [hK, AddSubgroup.index_prod, AddSubgroup.index_top, mul_one]
    have hη₁ : X.eta ∉ K₁ := by
      simp only [K₁, AddSubgroup.mem_comap, AddMonoidHom.inl_apply]; exact hη
    rw [hidx]
    exact (index_le_ordinarySup K₁ hη₁ hd.le).trans (le_max_right _ _)

/-- `score(X) ≤ max(h(d), δ_G(ν) d)`: eq:cj-gradelift and **thm:cj-cyclic3c** -/
theorem score_le_cyc (X : Model q ℓ) :
    X.score X.d ≤ max (hd X.d)
      (sSup ({0} ∪ {x : ℝ | ∃ H : AddSubgroup (ZMod q × ZMod ℓ),
          ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H ∧ x = (Nat.card H : ℝ) / (Nat.card (ZMod q × ZMod ℓ) : ℝ)}) *
        X.d) := by
  have hA := lift_admissible X
  have := Shortcut.W8LOW.Cyc.cyclic_ordinary_upper (model_cyclic X) (lift X) (X.eta, -1) hA.origin
    hA.additive (hA.closed _) hA.avoids X.d X.positive
  rw [← prefixMass_lift]
  exact this

/-- **lem:cj-gate (ii)**: an unpaid model has `bound(X) < h(d)` -/
theorem gate_ii (X : Model q ℓ) (hu : ¬ X.Paid) : X.bound < hd X.d := by
  have hu' : X.bound < X.score X.d := lt_of_not_ge hu
  have hd0 := X.positive
  have hB0 : 0 ≤ X.bound := (envelope_nonneg X.d).trans (env_le_bound X)
  have hδ : sSup ({0} ∪ {x : ℝ | ∃ H : AddSubgroup (ZMod q × ZMod ℓ),
          ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H ∧ x = (Nat.card H : ℝ) / (Nat.card (ZMod q × ZMod ℓ) : ℝ)}) *
        X.d ≤ X.bound := by
    rw [← le_div_iff₀ hd0]
    apply csSup_le ⟨0, Or.inl rfl⟩
    rintro x (hx | ⟨H, hH, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hx]; exact div_nonneg hB0 hd0.le
    · rw [le_div_iff₀ hd0]
      have h1 := gate_i X H hH
      have h2 : (Nat.card H : ℝ) / (Nat.card (ZMod q × ZMod ℓ) : ℝ) = 1 / H.index := by
        rw [← H.card_mul_index]
        have : (Nat.card H : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
        push_cast
        field_simp
      rw [h2]
      calc 1 / (H.index : ℝ) * X.d = X.d / H.index := by ring
        _ ≤ _ := h1
  have hs := score_le_cyc X
  rcases le_max_iff.mp hs with h | h
  · linarith
  · linarith

/-- **lem:cj-d23-indices (i)**: `ν ∉ K`, `k ≥ 1`, `k d ≤ 1` ⇒ `[G:K] ≥ k+2` for an unpaid model -/
theorem indices_i (X : Model q ℓ) (hu : ¬ X.Paid) (K : AddSubgroup (ZMod q × ZMod ℓ))
    (hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ K) (k : ℕ) (hk : 1 ≤ k) (hkd : (k : ℝ) * X.d ≤ 1) :
    k + 2 ≤ K.index := by
  have hd0 := X.positive
  have h1 := gate_i X K hν
  have h2 := gate_ii X hu
  have h3 := hd_le X.d hd0.le k hk hkd
  have hI : (0 : ℝ) < K.index := by
    exact_mod_cast Nat.pos_of_ne_zero (AddSubgroup.index_ne_zero_of_finite (H := K))
  have h4 : X.d / K.index < X.d / (k + 1) := by linarith
  have h5 : ((k : ℝ) + 1) < K.index := by
    by_contra hc
    push Not at hc
    have := div_le_div_of_nonneg_left hd0.le (by positivity) hc
    linarith
  have : k + 1 < K.index := by exact_mod_cast h5
  omega

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.gate_ii
#print axioms Shortcut.W8LOW.Low.indices_i
