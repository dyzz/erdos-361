module
-- W8T: verbatim copy of CoreJia/Shortcut/G62/PartG/Sym.lean (only the namespace/module prefix renamed to
-- Shortcut.W8T.PG), so that W8T does not depend on G62 modules of the removal list.
public import Shortcut.W8T.PG.VertBridge

@[expose] public section


/-! # Part G: the symmetrization lemma (G62.18)

Indices are naturals `< n` (elements of `ℤ/n`).  A *word* is a multiplicity vector `k : ℕ → ℕ`
(only `k j`, `j < n`, matter); its value is `(∑ k j * j) % n`, its cost under `π` is `∑ k j * π j`.

Given `0 ≤ U ≤ 1` such that every word of value `τ` has `U`-cost at least `1`, we find a
symmetric subadditive `π ≤ U` (`SymSub n τ π`): minimize `∑ π` over the compact set
`{0 ≤ π ≤ U, every word of value τ has cost ≥ 1}` (finitely many constraints suffice: reduce the
multiplicities mod `n`); at a minimizer every `π i > 0` lies on a tight word, which gives
`π 0 = 0`, subadditivity and the reflection identity.
-/

set_option autoImplicit false

namespace Shortcut.W8T.PG.Sym

open Finset Bridge

variable {n τ : ℕ}

/-- value (before reduction) of a word -/
def wsum (n : ℕ) (k : ℕ → ℕ) : ℕ := ∑ j ∈ range n, k j * j

/-- cost of a word -/
noncomputable def cost (n : ℕ) (k : ℕ → ℕ) (π : ℕ → ℝ) : ℝ := ∑ j ∈ range n, (k j : ℝ) * π j

/-- one more letter `i` -/
def addE (k : ℕ → ℕ) (i : ℕ) : ℕ → ℕ := fun t => k t + if t = i then 1 else 0

theorem wsum_addE (k : ℕ → ℕ) {i : ℕ} (hi : i < n) : wsum n (addE k i) = wsum n k + i := by
  unfold wsum addE
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' (range n) i (fun j => j)]
  simp [hi]

theorem cost_addE (k : ℕ → ℕ) {i : ℕ} (hi : i < n) (π : ℕ → ℝ) :
    cost n (addE k i) π = cost n k π + π i := by
  unfold cost addE
  push_cast
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' (range n) i π]
  simp [hi]

/-- remove one letter `i` (if present) -/
def delE (k : ℕ → ℕ) (i : ℕ) : ℕ → ℕ := fun t => if t = i then k t - 1 else k t

theorem addE_delE (k : ℕ → ℕ) {i : ℕ} (h : 1 ≤ k i) : addE (delE k i) i = k := by
  funext t
  unfold addE delE
  by_cases ht : t = i
  · subst ht; simp; omega
  · simp [ht]

/-- the zero word -/
def zw : ℕ → ℕ := fun _ => 0

theorem wsum_zw : wsum n zw = 0 := by simp [wsum, zw]

theorem cost_zw (π : ℕ → ℝ) : cost n zw π = 0 := by simp [cost, zw]

/-- reduction of a word mod `n` -/
def red (n : ℕ) (k : ℕ → ℕ) : ℕ → ℕ := fun j => k j % n

theorem wsum_red (k : ℕ → ℕ) : wsum n (red n k) % n = wsum n k % n := by
  unfold wsum red
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (range n) n (fun j => k j * j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem cost_red_le (k : ℕ → ℕ) {π : ℕ → ℝ} (hπ : ∀ j < n, 0 ≤ π j) :
    cost n (red n k) π ≤ cost n k π := by
  unfold cost red
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_right _ (hπ j (Finset.mem_range.mp hj))
  exact_mod_cast Nat.mod_le _ _

/-- a word with letters `< n` coming from a finite index -/
def ext (n : ℕ) (k : Fin n → Fin n) : ℕ → ℕ := fun j => if h : j < n then (k ⟨j, h⟩ : ℕ) else 0

/-- the feasible set -/
def Feas (n τ : ℕ) (U : ℕ → ℝ) : Set (ℕ → ℝ) :=
  (⋂ j, {π | 0 ≤ π j}) ∩ (⋂ j, {π | π j ≤ if j < n then U j else 0}) ∩
    ⋂ k : Fin n → Fin n, ⋂ (_ : wsum n (ext n k) % n = τ), {π | 1 ≤ cost n (ext n k) π}

theorem mem_Feas {U : ℕ → ℝ} {π : ℕ → ℝ} :
    π ∈ Feas n τ U ↔ (∀ j, 0 ≤ π j) ∧ (∀ j, π j ≤ if j < n then U j else 0) ∧
      ∀ k : Fin n → Fin n, wsum n (ext n k) % n = τ → 1 ≤ cost n (ext n k) π := by
  simp [Feas, Set.mem_iInter, and_assoc]

theorem cost_continuous (k : ℕ → ℕ) : Continuous (fun π : ℕ → ℝ => cost n k π) := by
  unfold cost
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

theorem isClosed_Feas (U : ℕ → ℝ) : IsClosed (Feas n τ U) := by
  unfold Feas
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  · exact isClosed_iInter fun j => isClosed_le (continuous_apply j) continuous_const
  · exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le continuous_const (cost_continuous (ext n k))

theorem isCompact_Feas (U : ℕ → ℝ) : IsCompact (Feas n τ U) := by
  have hc : IsCompact (Set.pi Set.univ fun j : ℕ => Set.Icc (0 : ℝ) (if j < n then U j else 0)) :=
    isCompact_univ_pi fun j => isCompact_Icc
  refine hc.of_isClosed_subset (isClosed_Feas U) ?_
  intro π hπ
  rw [mem_Feas] at hπ
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  exact fun j => ⟨hπ.1 j, hπ.2.1 j⟩

/-- every word (not only the reduced ones) has cost `≥ 1` -/
theorem all_words {U π : ℕ → ℝ} (hπ : π ∈ Feas n τ U) (hn : 0 < n) (k : ℕ → ℕ)
    (hk : wsum n k % n = τ) : 1 ≤ cost n k π := by
  rw [mem_Feas] at hπ
  have hnn : ∀ j < n, 0 ≤ π j := fun j _ => hπ.1 j
  let k' : Fin n → Fin n := fun j => ⟨k j % n, Nat.mod_lt _ hn⟩
  have hext : ∀ j ∈ range n, ext n k' j = red n k j := by
    intro j hj
    simp [ext, red, k', Finset.mem_range.mp hj]
  have hw : wsum n (ext n k') = wsum n (red n k) := by
    unfold wsum; exact Finset.sum_congr rfl fun j hj => by rw [hext j hj]
  have hc : cost n (ext n k') π = cost n (red n k) π := by
    unfold cost; exact Finset.sum_congr rfl fun j hj => by rw [hext j hj]
  have h1 := hπ.2.2 k' (by rw [hw, wsum_red, hk])
  rw [hc] at h1
  exact h1.trans (cost_red_le k hnn)

theorem ext_lt (k : Fin n → Fin n) {i : ℕ} (hi : i < n) : ext n k i < n := by
  simp [ext, hi]

/-- the main lemma -/
theorem sym_exists (hn : 0 < n) (hτ : τ < n) (U : ℕ → ℝ) (hU0 : ∀ i < n, 0 ≤ U i)
    (hU1 : ∀ i < n, U i ≤ 1)
    (hfeas : ∀ k : ℕ → ℕ, wsum n k % n = τ → 1 ≤ cost n k U) :
    ∃ π : ℕ → ℝ, SymSub n τ π ∧ ∀ i < n, π i ≤ U i := by
  set ub : ℕ → ℝ := fun j => if j < n then U j else 0 with hub
  have hne : (Feas n τ U).Nonempty := by
    refine ⟨ub, mem_Feas.mpr ⟨fun j => ?_, fun j => le_rfl, fun k hk => ?_⟩⟩
    · simp only [hub]; split_ifs with h
      · exact hU0 j h
      · exact le_rfl
    · have := hfeas (ext n k) hk
      unfold cost at this ⊢
      refine this.trans_eq (Finset.sum_congr rfl fun j hj => ?_)
      simp [hub, Finset.mem_range.mp hj]
  obtain ⟨π, hπF, hmin⟩ := (isCompact_Feas (τ := τ) U).exists_isMinOn (f := fun π : ℕ → ℝ => ∑ j ∈ range n, π j) hne
    (continuous_finsetSum (range n) fun j _ => continuous_apply j).continuousOn
  have hF := mem_Feas.mp hπF
  have hnn : ∀ j, 0 ≤ π j := hF.1
  have hle : ∀ j < n, π j ≤ U j := fun j hj => by
    have := hF.2.1 j; simp only [hj, if_true] at this; exact this
  have hle1 : ∀ j < n, π j ≤ 1 := fun j hj => (hle j hj).trans (hU1 j hj)
  have hall := all_words hπF hn
  -- tight words
  have tight : ∀ i < n, 0 < π i → ∃ k : ℕ → ℕ, 1 ≤ k i ∧ wsum n k % n = τ ∧ cost n k π = 1 := by
    intro i hi hpos
    by_contra hcon
    push_neg at hcon
    let T : Finset (Fin n → Fin n) :=
      univ.filter fun k => wsum n (ext n k) % n = τ ∧ 1 ≤ ext n k i
    have hslack : ∃ s : ℝ, 0 < s ∧ ∀ k ∈ T, 1 + s ≤ cost n (ext n k) π := by
      rcases T.eq_empty_or_nonempty with hT | hT
      · exact ⟨1, one_pos, by simp [hT]⟩
      · obtain ⟨k0, hk0, hmin0⟩ := T.exists_min_image (fun k => cost n (ext n k) π) hT
        have hk0' := (Finset.mem_filter.mp hk0).2
        have h1 := hall _ hk0'.1
        have h2 := hcon _ hk0'.2 hk0'.1
        refine ⟨cost n (ext n k0) π - 1, by
          rcases lt_or_eq_of_le h1 with h | h
          · linarith
          · exact absurd h.symm h2, fun k hk => by linarith [hmin0 k hk]⟩
    obtain ⟨s, hs, hsT⟩ := hslack
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    set δ := min (π i) (s / n) with hδ
    have hδpos : 0 < δ := lt_min hpos (div_pos hs hnpos)
    let π' : ℕ → ℝ := fun j => π j - if j = i then δ else 0
    have hcost' : ∀ k : ℕ → ℕ, cost n k π' = cost n k π - k i * δ := by
      intro k
      unfold cost
      simp only [π', mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' (range n) i (fun j => (k j : ℝ) * δ)]
      simp [hi]
    have hπ' : π' ∈ Feas n τ U := by
      refine mem_Feas.mpr ⟨fun j => ?_, fun j => ?_, fun k hk => ?_⟩
      · simp only [π']; split_ifs with h
        · subst h; linarith [min_le_left (π j) (s / n)]
        · linarith [hnn j]
      · exact le_trans (by simp only [π']; split_ifs <;> linarith) (hF.2.1 j)
      · rw [hcost']
        by_cases hki : 1 ≤ ext n k i
        · have hkT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hki⟩
          have h1 := hsT k hkT
          have hklt : (ext n k i : ℝ) < n := by exact_mod_cast ext_lt k hi
          have hδs : δ ≤ s / n := min_le_right _ _
          have : (ext n k i : ℝ) * δ < s := by
            calc (ext n k i : ℝ) * δ ≤ (ext n k i : ℝ) * (s / n) :=
                  mul_le_mul_of_nonneg_left hδs (Nat.cast_nonneg _)
              _ < n * (s / n) := by
                  apply mul_lt_mul_of_pos_right hklt (div_pos hs hnpos)
              _ = s := by field_simp
          linarith
        · have : ext n k i = 0 := by omega
          rw [this]; simp only [Nat.cast_zero, zero_mul, sub_zero]
          exact hF.2.2 k hk
    have hsum' : ∑ j ∈ range n, π' j = ∑ j ∈ range n, π j - δ := by
      simp only [π', Finset.sum_sub_distrib]
      rw [Finset.sum_ite_eq' (range n) i (fun _ => δ)]
      simp [hi]
    have : ∑ j ∈ range n, π j ≤ ∑ j ∈ range n, π' j := hmin hπ'
    linarith
  -- π 0 = 0
  have hzero : π 0 = 0 := by
    by_contra h0
    have hpos : 0 < π 0 := lt_of_le_of_ne (hnn 0) (Ne.symm h0)
    obtain ⟨k, hk1, hkw, hkc⟩ := tight 0 hn hpos
    have hk := addE_delE k hk1
    have hw : wsum n (delE k 0) % n = τ := by
      rw [← hk, wsum_addE _ hn] at hkw; simpa using hkw
    have hc : cost n (delE k 0) π = 1 - π 0 := by
      rw [← hk, cost_addE _ hn] at hkc; linarith
    have := hall _ hw
    linarith
  -- subadditivity
  have hsub : ∀ i < n, ∀ j < n, π ((i + j) % n) ≤ π i + π j := by
    intro i hi j hj
    set mm := (i + j) % n with hmm
    have hmlt : mm < n := Nat.mod_lt _ hn
    rcases (hnn mm).lt_or_eq with hpos | h0
    · obtain ⟨k, hk1, hkw, hkc⟩ := tight mm hmlt hpos
      have hk := addE_delE k hk1
      rw [← hk, wsum_addE _ hmlt] at hkw
      rw [← hk, cost_addE _ hmlt] at hkc
      have hw : wsum n (addE (addE (delE k mm) i) j) % n = τ := by
        rw [wsum_addE _ hj, wsum_addE _ hi, ← hkw, hmm, add_assoc, Nat.add_mod_mod]
      have := hall _ hw
      rw [cost_addE _ hj, cost_addE _ hi] at this
      linarith
    · rw [← h0]; linarith [hnn i, hnn j]
  -- iterated subadditivity
  have hiter : ∀ N, ∀ k : ℕ → ℕ, ∑ t ∈ range n, k t = N → π (wsum n k % n) ≤ cost n k π := by
    intro N
    induction N with
    | zero =>
      intro k hk
      have hk0 : ∀ t ∈ range n, k t = 0 := fun t ht => (Finset.sum_eq_zero_iff.mp hk) t ht
      have hw : wsum n k = 0 := Finset.sum_eq_zero fun t ht => by rw [hk0 t ht, zero_mul]
      have hc : cost n k π = 0 := Finset.sum_eq_zero fun t ht => by rw [hk0 t ht]; simp
      rw [hw, hc, Nat.zero_mod, hzero]
    | succ N ih =>
      intro k hk
      obtain ⟨t, ht, hkt⟩ : ∃ t ∈ range n, 1 ≤ k t := by
        by_contra hcon
        push_neg at hcon
        have : ∑ t ∈ range n, k t = 0 := Finset.sum_eq_zero fun t ht => by have := hcon t ht; omega
        omega
      have htn := Finset.mem_range.mp ht
      have hkk := addE_delE k hkt
      have hsumd : ∑ s ∈ range n, delE k t s = N := by
        have : ∑ s ∈ range n, addE (delE k t) t s = ∑ s ∈ range n, delE k t s + 1 := by
          unfold addE
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (range n) t (fun _ => 1)]
          simp [htn]
        rw [hkk, hk] at this; omega
      have h1 := ih _ hsumd
      rw [← hkk, wsum_addE _ htn, cost_addE _ htn]
      have h2 := hsub (wsum n (delE k t) % n) (Nat.mod_lt _ hn) t htn
      rw [Nat.mod_add_mod] at h2
      linarith
  refine ⟨π, ⟨hzero, fun i _ => hnn i, hle1, ?_, hsub⟩, hle⟩
  -- reflection
  intro i hi
  set i' := (τ + n - i) % n with hi'
  have hi'lt : i' < n := Nat.mod_lt _ hn
  have hge : 1 ≤ π i + π i' := by
    have hw : wsum n (addE (addE zw i) i') % n = τ := by
      rw [wsum_addE _ hi'lt, wsum_addE _ hi, wsum_zw, zero_add, hi', Nat.add_mod_mod,
        show i + (τ + n - i) = τ + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hτ]
    have := hall _ hw
    rw [cost_addE _ hi'lt, cost_addE _ hi, cost_zw] at this
    linarith
  have hle' : π i + π i' ≤ 1 := by
    rcases (hnn i).lt_or_eq with hpos | h0
    · obtain ⟨k, hk1, hkw, hkc⟩ := tight i hi hpos
      have hk := addE_delE k hk1
      rw [← hk, wsum_addE _ hi] at hkw
      rw [← hk, cost_addE _ hi] at hkc
      have hmod : wsum n (delE k i) % n = i' := by
        rw [hi']
        have h1 : wsum n (delE k i) + i ≡ (τ + n - i) + i [MOD n] := by
          rw [show τ + n - i + i = τ + n by omega]
          unfold Nat.ModEq
          rw [hkw, Nat.add_mod_right, Nat.mod_eq_of_lt hτ]
        exact Nat.ModEq.add_right_cancel' i h1
      have := hiter _ (delE k i) rfl
      rw [hmod] at this
      linarith
    · rw [← h0, zero_add]; exact hle1 i' hi'lt
  linarith

end Shortcut.W8T.PG.Sym
