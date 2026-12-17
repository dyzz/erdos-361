module
public import Shortcut.W8T.Model.TRows
public import Shortcut.W8LOW.Low.ThreeQuotModel

@[expose] public section


/-!
# Merging two half-full classes

If `H ∋ σ`, `[Q:H] = 2m`, the target is nonzero in the quotient of order `m`, and no subgroup `K ∋ σ`, `ν ∉ K` of
index `m` is half-full, then the half-full classes of `H` inject into `ℤ/m` (used in `prop:cj-smallidx` for
`(16,4), (18,6)` and in `lem:cj-doubleprime`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Finset
open scoped Classical

namespace Shortcut.W8T.Model
open Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {H : AddSubgroup Q}

/-- two distinct half-full `H`-classes in one `K`-class, `[Q:H] = 2[Q:K]` ⇒ the `K`-class is half-full -/
theorem halfFull_merge (C : Clock Ω ν σ a d) (hσH : σ ∈ H) {K : AddSubgroup Q} (hI : H.index = 2 * K.index)
    (hHK : H ≤ K) {g g' : Q} (hne : (g : Q ⧸ H) ≠ g') (hK : (g : Q ⧸ K) = g')
    (hz : HalfFull Ω a d H g) (hz' : HalfFull Ω a d H g') : HalfFull Ω a d K (g : Q ⧸ K) := by
  obtain ⟨v, hv0, hvd, hs⟩ := hz
  obtain ⟨v', hv0', hvd', hs'⟩ := hz'
  refine ⟨max v v', lt_max_of_lt_left hv0, max_le hvd hvd', ?_⟩
  have h1 := hs.trans_le (classstrips_i C.adm C.ha.le C.root hσH (g : Q ⧸ H) (le_max_left v v'))
  have h2 := hs'.trans_le (classstrips_i C.adm C.ha.le C.root hσH (g' : Q ⧸ H) (le_max_right v v'))
  have hKpos := index_pos K
  have hsub : ∀ y : Q, (y : Q ⧸ K) = g → lab H (y : Q ⧸ H) ⊆ lab K (g : Q ⧸ K) := by
    intro y hy x hx
    rw [mem_lab] at hx ⊢
    rw [← hy]
    exact QuotientAddGroup.eq.2 (hHK (QuotientAddGroup.eq.1 hx))
  have hdis : Disjoint (lab H (g : Q ⧸ H)) (lab H (g' : Q ⧸ H)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_lab] at hx hx'
    exact hne (hx ▸ hx')
  have hsum : str Ω a H (g : Q ⧸ H) (max v v') + str Ω a H (g' : Q ⧸ H) (max v v') ≤
      str Ω a K (g : Q ⧸ K) (max v v') := by
    unfold str
    rw [← add_div, ← Finset.sum_union hdis]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (hsub g rfl) (hsub g' hK.symm))
      (fun _ _ _ => ENNReal.toReal_nonneg)
  have hI' : (H.index : ℝ) = 2 * K.index := by exact_mod_cast hI
  have e1 : a / (2 * (K.index : ℝ)) = a / (2 * H.index) + a / (2 * H.index) := by
    rw [hI']; field_simp; ring
  rw [e1]
  linarith

/-- the half-full classes inject modulo `m = n/2` -/
theorem halfZ_inj (C : Clock Ω ν σ a d) (hσH : σ ∈ H) {n m : ℕ} [NeZero n] (hn : H.index = n) (hnm : n = 2 * m)
    (e : (Q ⧸ H) ≃+ ZMod n) (hc : ¬ m ∣ (e (ν : Q ⧸ H)).val)
    (hmin : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index = m → ∀ k, ¬ HalfFull Ω a d K k)
    {z z' : ZMod n} (hz : z ∈ halfZ Ω a d H e) (hz' : z' ∈ halfZ Ω a d H e)
    (h : z.val % m = z'.val % m) : z = z' := by
  by_contra hne
  have hmn : m ∣ n := ⟨2, by omega⟩
  have hidx := psi_index e m hmn
  have hHK : H ≤ (psi e m hmn).ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker, psi_apply, (QuotientAddGroup.eq_zero_iff x).2 hx, map_zero, ZMod.val_zero,
      Nat.cast_zero]
  simp only [halfZ, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
  obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective (e.symm z)
  obtain ⟨g', hg'⟩ := QuotientAddGroup.mk_surjective (e.symm z')
  rw [← hg] at hz
  rw [← hg'] at hz'
  refine hmin (psi e m hmn).ker (hHK hσH) ?_ hidx _
    (halfFull_merge C hσH (by rw [hn, hidx]; exact hnm) hHK (g := g) (g' := g') ?_ ?_ hz hz')
  · rw [AddMonoidHom.mem_ker, psi_apply, ZMod.natCast_eq_zero_iff]; exact hc
  · rw [hg, hg']; exact fun h => hne (e.symm.injective h)
  · apply QuotientAddGroup.eq.2
    rw [AddMonoidHom.mem_ker, map_add, map_neg, psi_apply, psi_apply, hg, hg', AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, neg_add_eq_zero, ZMod.natCast_eq_natCast_iff]
    exact h

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.halfZ_inj
