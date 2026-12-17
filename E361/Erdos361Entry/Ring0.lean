module
public import Mathlib.Tactic
public import Erdos361Entry.Basic
public import Mathlib.Combinatorics.Additive.Corner.Roth

@[expose] public section


/-!
# Link 0: `F ≤ G + o(n)`, uniformly in `m ≤ n`

Proved from Roth's theorem (mathlib `rothNumberNat_isLittleO_id`) by distinctification:
elements with few midpoint pairs form a set covered by `M` translates of a 3AP-free set,
and a bounded sum with repetitions of the remaining elements can be rewritten as a sum of
distinct elements.  The 3AP-free subset is produced by an ordered greedy choice, so no
probabilistic argument is needed.
-/
noncomputable section
open Finset
namespace Erdos361.Entry

/-- Ordered greedy 3AP-free subset: every element of `C` is chosen or is the top of a
three-term progression whose two lower terms are chosen. -/
theorem exists_threeAPFree_cover (C : Finset ℕ) :
    ∃ I ⊆ C, ThreeAPFree (I : Set ℕ) ∧
      ∀ c ∈ C, c ∈ I ∨ ∃ u ∈ I, ∃ v ∈ I, u < v ∧ c + u = 2 * v := by
  induction C using Finset.induction_on_max with
  | empty => exact ⟨∅, by simp, by simp [ThreeAPFree], by simp⟩
  | insert a s ha ih =>
    obtain ⟨I, hI, hfree, hcov⟩ := ih
    have hlt : ∀ x ∈ I, x < a := fun x hx => ha x (hI hx)
    by_cases hb : ∃ u ∈ I, ∃ v ∈ I, u < v ∧ a + u = 2 * v
    · refine ⟨I, hI.trans (subset_insert _ _), hfree, ?_⟩
      intro c hc
      rcases mem_insert.mp hc with rfl | hc
      · exact Or.inr hb
      · exact hcov c hc
    · refine ⟨insert a I, insert_subset_insert _ hI, ?_, ?_⟩
      · intro x hx y hy z hz hxyz
        simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx hy hz
        rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> rcases hz with rfl | hz
        · rfl
        · rfl
        · omega
        · exfalso
          have := hlt y hy
          have := hlt z hz
          exact hb ⟨z, hz, y, hy, by omega, by omega⟩
        · have := hlt x hx; omega
        · have := hlt x hx; have := hlt z hz; omega
        · exfalso
          have := hlt x hx
          have := hlt y hy
          exact hb ⟨x, hx, y, hy, by omega, by omega⟩
        · exact hfree hx hy hz hxyz
      · intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · exact Or.inl (mem_insert_self _ _)
        · rcases hcov c hc with h | ⟨u, hu, v, hv, huv, h⟩
          · exact Or.inl (mem_insert_of_mem h)
          · exact Or.inr ⟨u, mem_insert_of_mem hu, v, mem_insert_of_mem hv, huv, h⟩

/-- Number of pairs `{u, 2g - u} ⊆ A` with `u < g`. -/
def nu (A : Finset ℕ) (g : ℕ) : ℕ :=
  (A.filter (fun u => u < g ∧ 2 * g - u ∈ A)).card

theorem card_le_mul_of_cover {C I : Finset ℕ} {M : ℕ} (hIC : I ⊆ C) (hM : 1 ≤ M)
    (hcov : ∀ c ∈ C, c ∈ I ∨ ∃ u ∈ I, ∃ v ∈ I, u < v ∧ c + u = 2 * v)
    (hν : ∀ v ∈ C, nu C v < M) : C.card ≤ M * I.card := by
  classical
  have hsub : C ⊆ I ∪ I.biUnion (fun v =>
      (C.filter (fun u => u < v ∧ 2 * v - u ∈ C)).image (fun u => 2 * v - u)) := by
    intro c hc
    rcases hcov c hc with h | ⟨u, hu, v, hv, huv, h⟩
    · exact mem_union_left _ h
    · refine mem_union_right _ (mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨u, ?_, by omega⟩⟩)
      have e : 2 * v - u = c := by omega
      exact mem_filter.mpr ⟨hIC hu, huv, by rw [e]; exact hc⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le I (I.biUnion (fun v =>
      (C.filter (fun u => u < v ∧ 2 * v - u ∈ C)).image (fun u => 2 * v - u)))
  have h3 : (I.biUnion (fun v =>
      (C.filter (fun u => u < v ∧ 2 * v - u ∈ C)).image (fun u => 2 * v - u))).card
      ≤ I.card * (M - 1) := by
    refine card_biUnion_le.trans ?_
    have : ∀ v ∈ I, ((C.filter (fun u => u < v ∧ 2 * v - u ∈ C)).image
        (fun u => 2 * v - u)).card ≤ M - 1 := by
      intro v hv
      refine card_image_le.trans ?_
      have := hν v (hIC hv)
      have e : (C.filter (fun u => u < v ∧ 2 * v - u ∈ C)).card = nu C v := rfl
      omega
    simpa [smul_eq_mul] using sum_le_card_nsmul _ _ _ this
  have h4 : I.card * (M - 1) + I.card = M * I.card := by
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    simp; ring
  omega

/-- Distinctification: a bounded multiset over `A` whose repeated entries all have at least
`M` midpoint pairs has the same sum as some set of distinct elements of `A`. -/
theorem distinctify (A : Finset ℕ) (M : ℕ) (s : Multiset ℕ) (hA : ∀ x ∈ s, x ∈ A)
    (hcard : Multiset.card s ≤ M) (hrep : ∀ x, 2 ≤ s.count x → M ≤ nu A x) :
    IsSubsetSum A s.sum := by
  classical
  induction' hk : M - s.toFinset.card using Nat.strong_induction_on with k ih generalizing s
  by_cases hnd : s.Nodup
  · refine ⟨s.toFinset, fun x hx => hA x (Multiset.mem_toFinset.mp hx), ?_⟩
    have : s.toFinset.val = s := Multiset.dedup_eq_self.mpr hnd
    show (s.toFinset.val.map (fun x => x)).sum = s.sum
    rw [this, Multiset.map_id']
  · obtain ⟨g, hg⟩ : ∃ g, 2 ≤ s.count g := by
      by_contra hcon
      push Not at hcon
      exact hnd (Multiset.nodup_iff_count_le_one.mpr fun a => by have := hcon a; omega)
    have hgs : g ∈ s := Multiset.count_pos.mp (by omega)
    have hgs1 : g ∈ s.erase g := Multiset.count_pos.mp (by
      rw [Multiset.count_erase_self]; omega)
    set s' := (s.erase g).erase g with hs'
    have hs_eq : s = g ::ₘ g ::ₘ s' := by
      rw [hs', Multiset.cons_erase hgs1, Multiset.cons_erase hgs]
    have hs'le : s' ≤ s := (Multiset.erase_le _ _).trans (Multiset.erase_le _ _)
    have hcard' : Multiset.card s' + 2 = Multiset.card s := by
      rw [hs_eq]; simp
    set P := A.filter (fun u => u < g ∧ 2 * g - u ∈ A) with hP
    have hPcard : M ≤ P.card := by
      have := hrep g hg
      have e : P.card = nu A g := rfl
      omega
    set bad := P.filter (fun u => u ∈ s' ∨ 2 * g - u ∈ s') with hbad
    have hbadcard : bad.card ≤ s'.toFinset.card := by
      apply card_le_card_of_injOn (fun u => if u ∈ s' then u else 2 * g - u)
      · intro u hu
        have h := (mem_filter.mp hu).2
        by_cases h1 : u ∈ s'
        · simp [h1]
        · simpa [h1] using h.resolve_left h1
      · intro u hu u' hu' h
        have h1 := (mem_filter.mp (mem_filter.mp hu).1).2.1
        have h2 := (mem_filter.mp (mem_filter.mp hu').1).2.1
        simp only at h
        split_ifs at h <;> omega
    have hlt : bad.card < P.card := by
      have := Multiset.toFinset_card_le s'
      omega
    obtain ⟨u, huP, hubad⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨huA, hug, hwA⟩ := mem_filter.mp huP
    have hu_not : u ∉ s' ∧ 2 * g - u ∉ s' := by
      constructor
      · intro h; exact hubad (mem_filter.mpr ⟨huP, Or.inl h⟩)
      · intro h; exact hubad (mem_filter.mpr ⟨huP, Or.inr h⟩)
    set w := 2 * g - u with hw
    have huw : u ≠ w := by omega
    set t := u ::ₘ w ::ₘ s' with ht
    have hsum : t.sum = s.sum := by
      rw [ht, hs_eq]; simp only [Multiset.sum_cons]; omega
    have htA : ∀ x ∈ t, x ∈ A := by
      intro x hx
      rw [ht, Multiset.mem_cons, Multiset.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact huA
      · exact hwA
      · exact hA x (Multiset.mem_of_le hs'le hx)
    have htcard : Multiset.card t ≤ M := by
      rw [ht]; simp only [Multiset.card_cons]; omega
    have htrep : ∀ x, 2 ≤ t.count x → M ≤ nu A x := by
      intro x hx
      rw [ht, Multiset.count_cons, Multiset.count_cons] at hx
      have h1 : s'.count x ≤ s.count x := Multiset.count_le_of_le x hs'le
      by_cases hxu : x = u
      · rw [hxu] at hx
        have : s'.count u = 0 := Multiset.count_eq_zero.mpr hu_not.1
        simp [huw] at hx; omega
      · by_cases hxw : x = w
        · rw [hxw] at hx
          have : s'.count w = 0 := Multiset.count_eq_zero.mpr hu_not.2
          simp [huw.symm] at hx; omega
        · simp [hxu, hxw] at hx
          exact hrep x (by omega)
    have htfin : t.toFinset = insert u (insert w s'.toFinset) := by
      rw [ht]; simp
    have htfc : t.toFinset.card = s'.toFinset.card + 2 := by
      rw [htfin, card_insert_of_notMem, card_insert_of_notMem]
      · simpa using hu_not.2
      · simp only [mem_insert, Multiset.mem_toFinset, not_or]
        exact ⟨huw, hu_not.1⟩
    have hsfc : s.toFinset.card ≤ s'.toFinset.card + 1 := by
      have : s.toFinset ⊆ insert g s'.toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset, hs_eq] at hx
        simp only [Multiset.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact mem_insert_self _ _
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (Multiset.mem_toFinset.mpr hx)
      exact (card_le_card this).trans (card_insert_le _ _)
    have htle : t.toFinset.card ≤ M := (Multiset.toFinset_card_le t).trans htcard
    have := ih (M - t.toFinset.card) (by omega) t htA htcard htrep rfl
    rwa [hsum] at this

/-- **Link 0.**  `F(n,m) ≤ G(n,m) + o(n)`, uniformly in `m ≤ n`. -/
theorem ring0 : Ring0 := by
  classical
  intro ε hε
  set M : ℕ := max 2 ⌈2 / ε⌉₊ with hMdef
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMR : (0 : ℝ) < M := by positivity
  have hMε : 2 / ε ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈2 / ε⌉₊)
  have hδ : (0 : ℝ) < ε / (4 * M) := by positivity
  have hroth := (Asymptotics.isLittleO_iff.mp rothNumberNat_isLittleO_id) hδ
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hroth
  refine ⟨max N0 1, fun n hn m hmn => ?_⟩
  have hn0 : N0 ≤ n + 1 := ((le_max_left _ _).trans hn).trans (Nat.le_succ n)
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hr := hN0 (n + 1) hn0
  simp only [RCLike.norm_natCast] at hr
  have key : ∀ A, FAdm n m A → (A.card : ℝ) ≤ G n m + ε * n := by
    intro A hA
    set C := A.filter (fun g => nu A g < M) with hC
    set Gd := A.filter (fun g => ¬ nu A g < M) with hGd
    set t := n / M + 1 with ht
    set G2 := Gd.filter (fun g => t ≤ g) with hG2
    set Gs := Gd.filter (fun g => ¬ t ≤ g) with hGs
    have hsplit1 : C.card + Gd.card = A.card := card_filter_add_card_filter_not _
    have hsplit2 : G2.card + Gs.card = Gd.card := card_filter_add_card_filter_not _
    have hA1 : ∀ x ∈ A, 1 ≤ x ∧ x ≤ m := fun x hx => mem_Icc.mp (hA.1 hx)
    -- the small part
    have hGs_le : Gs.card ≤ n / M := by
      have : Gs ⊆ Icc 1 (n / M) := by
        intro x hx
        have h1 := mem_filter.mp hx
        have h2 := hA1 x (mem_filter.mp h1.1).1
        have h3 := h1.2
        exact mem_Icc.mpr ⟨h2.1, by omega⟩
      simpa using card_le_card this
    -- the few-midpoints part, via Roth
    have hC_le : C.card ≤ M * rothNumberNat (n + 1) := by
      obtain ⟨I, hIC, hfree, hcov⟩ := exists_threeAPFree_cover C
      have hν : ∀ v ∈ C, nu C v < M := by
        intro v hv
        have h1 := (mem_filter.mp hv).2
        have h2 : nu C v ≤ nu A v := by
          unfold nu
          apply card_le_card
          intro u hu
          have h := mem_filter.mp hu
          exact mem_filter.mpr ⟨(mem_filter.mp h.1).1, h.2.1, (mem_filter.mp h.2.2).1⟩
        omega
      have h1 := card_le_mul_of_cover hIC (by omega) hcov hν
      have h2 : I.card ≤ rothNumberNat (n + 1) :=
        hfree.le_rothNumberNat I (fun x hx => by
          have := hA1 x (mem_filter.mp (hIC hx)).1
          omega) rfl
      exact h1.trans (Nat.mul_le_mul_left _ h2)
    -- the remaining part is admissible for `G`
    have hG2adm : GAdm n m G2 := by
      refine ⟨fun x hx => hA.1 (mem_filter.mp (mem_filter.mp hx).1).1, fun hmem => ?_⟩
      obtain ⟨l, hl, hsum⟩ := AddSubmonoid.exists_multiset_of_mem_closure hmem
      have hlt : ∀ x ∈ l, t ≤ x := fun x hx => (mem_filter.mp (hl x hx)).2
      have h1 : Multiset.card l * t ≤ n := by
        have := Multiset.card_nsmul_le_sum hlt
        rw [hsum, smul_eq_mul] at this
        exact this
      have h2 : n < M * t := Nat.lt_mul_div_succ n (by omega)
      have hcard : Multiset.card l ≤ M := by
        by_contra hcon
        have : M * t < Multiset.card l * t :=
          Nat.mul_lt_mul_of_pos_right (not_le.mp hcon) (by omega)
        omega
      have := distinctify A M l
        (fun x hx => (mem_filter.mp (mem_filter.mp (hl x hx)).1).1) hcard
        (fun x hx => by
          have hxl : x ∈ l := Multiset.count_pos.mp (by omega)
          have := (mem_filter.mp (mem_filter.mp (hl x hxl)).1).2
          omega)
      rw [hsum] at this
      exact hA.2 this
    have hG2 := le_G hG2adm
    have hnat : A.card ≤ G n m + n / M + M * rothNumberNat (n + 1) := by omega
    have hnatR : (A.card : ℝ) ≤ G n m + ((n / M : ℕ) : ℝ) + M * rothNumberNat (n + 1) := by
      exact_mod_cast hnat
    have hdiv : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / M := Nat.cast_div_le
    have hdiv2 : (n : ℝ) / M ≤ ε * n / 2 := by
      rw [div_le_iff₀ hMR]
      rw [div_le_iff₀ hε] at hMε
      nlinarith
    have hrothR : (M : ℝ) * rothNumberNat (n + 1) ≤ ε * n / 2 := by
      have h1 : (M : ℝ) * rothNumberNat (n + 1) ≤ M * (ε / (4 * M) * ((n + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hr hMR.le
      have h2 : (M : ℝ) * (ε / (4 * M) * ((n + 1 : ℕ) : ℝ)) = ε * ((n : ℝ) + 1) / 4 := by
        push_cast; field_simp
      nlinarith
    linarith
  have hF : F n m ≤ G n m + ⌊ε * n⌋₊ := F_le fun A hA => by
    have h := key A hA
    have h2 : ((A.card - G n m : ℕ) : ℝ) ≤ ε * n := by
      by_cases hle : A.card ≤ G n m
      · rw [Nat.sub_eq_zero_of_le hle]; simp; positivity
      · rw [Nat.cast_sub (not_le.mp hle).le]; linarith
    have := Nat.le_floor h2
    omega
  have hfl : ((⌊ε * n⌋₊ : ℕ) : ℝ) ≤ ε * n := Nat.floor_le (by positivity)
  have : (F n m : ℝ) ≤ G n m + ((⌊ε * n⌋₊ : ℕ) : ℝ) := by exact_mod_cast hF
  linarith

end Erdos361.Entry
