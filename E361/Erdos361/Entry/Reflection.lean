module
public import Erdos361.Entry.Basic

@[expose] public section


/-!
# Link 0′: the exact reflection identity for `G`

For `⌊n/2⌋ ≤ m ≤ n - 1`:  `G(n, m) = m - ⌊n/2⌋ + G(n, n - m - 1)`.
Fully proved from the definitions; no hypothesis of the entry reduction is used.
-/
noncomputable section
namespace Erdos361.Entry

theorem G_mono (n : ℕ) {m m' : ℕ} (h : m ≤ m') : G n m ≤ G n m' :=
  G_le fun _ hA => le_G ⟨hA.1.trans (Finset.Icc_subset_Icc_right h), hA.2⟩

theorem G_succ_le (n m : ℕ) : G n (m + 1) ≤ G n m + 1 := by
  refine G_le fun A hA => ?_
  have hsub : A.erase (m + 1) ⊆ Finset.Icc 1 m := by
    intro x hx
    have hx' := Finset.mem_erase.mp hx
    have := Finset.mem_Icc.mp (hA.1 hx'.2)
    exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
  have hadm : GAdm n m (A.erase (m + 1)) :=
    ⟨hsub, fun h => hA.2 (AddSubmonoid.closure_mono
      (by exact_mod_cast Finset.erase_subset _ _) h)⟩
  have h1 := le_G hadm
  have h2 := Finset.pred_card_le_card_erase (a := m + 1) (s := A)
  omega

theorem G_reflect_le {n m : ℕ} (h1 : n ≤ 2 * m + 1) (h2 : m < n) :
    G n m ≤ (m - n / 2) + G n (n - m - 1) := by
  classical
  refine G_le fun A hA => ?_
  set m' := n - m - 1 with hm'
  set A0 := A.filter (fun x => x ≤ m') with hA0def
  set A1 := A.filter (fun x => ¬ x ≤ m') with hA1def
  have hcard : A0.card + A1.card = A.card :=
    Finset.card_filter_add_card_filter_not _
  have hA0 : GAdm n m' A0 := ⟨fun x hx => by
      have h := Finset.mem_filter.mp hx
      have := Finset.mem_Icc.mp (hA.1 h.1)
      exact Finset.mem_Icc.mpr ⟨this.1, h.2⟩,
    fun h => hA.2 (AddSubmonoid.closure_mono
      (by exact_mod_cast Finset.filter_subset _ A) h)⟩
  have hA1 : 2 * A1.card ≤ 2 * m + 1 - n := by
    set R := A1.image (fun x => n - x) with hR
    have hinj : R.card = A1.card := Finset.card_image_of_injOn (by
      intro x hx y hy hxy
      have hx' := Finset.mem_Icc.mp (hA.1 (Finset.mem_filter.mp hx).1)
      have hy' := Finset.mem_Icc.mp (hA.1 (Finset.mem_filter.mp hy).1)
      simp only at hxy
      omega)
    have hdisj : Disjoint A1 R := by
      rw [Finset.disjoint_left]
      intro y hy hyR
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyR
      have hxA := (Finset.mem_filter.mp hx).1
      have hyA := (Finset.mem_filter.mp hy).1
      have hx' := Finset.mem_Icc.mp (hA.1 hxA)
      have e : x + (n - x) = n := by omega
      have hmem : x + (n - x) ∈ AddSubmonoid.closure (A : Set ℕ) :=
        AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure hxA)
          (AddSubmonoid.subset_closure hyA)
      rw [e] at hmem
      exact hA.2 hmem
    have hsub : A1 ∪ R ⊆ Finset.Icc (n - m) m := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · have h := Finset.mem_filter.mp hy
        have := Finset.mem_Icc.mp (hA.1 h.1)
        have h3 := h.2
        exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have h := Finset.mem_filter.mp hx
        have := Finset.mem_Icc.mp (hA.1 h.1)
        have h3 := h.2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hinj, Nat.card_Icc] at this
    omega
  have := le_G hA0
  omega

theorem G_reflect_ge {n m : ℕ} (h1 : n ≤ 2 * m + 1) (h2 : m < n) :
    (m - n / 2) + G n (n - m - 1) ≤ G n m := by
  classical
  obtain ⟨A0, hA0, hcard0⟩ : ∃ A0, GAdm n (n - m - 1) A0 ∧ A0.card = G n (n - m - 1) := by
    have hne : {k | ∃ A, GAdm n (n - m - 1) A ∧ A.card = k}.Nonempty := by
      refine ⟨0, ∅, ⟨by simp, ?_⟩, rfl⟩
      simp only [Finset.coe_empty, AddSubmonoid.closure_empty, AddSubmonoid.mem_bot]
      omega
    exact Nat.sSup_mem hne (G_bdd _ _)
  set m' := n - m - 1 with hm'
  set H := AddSubmonoid.closure (A0 : Set ℕ) with hH
  set A2 := (Finset.Icc 1 m).filter (fun x => x ∈ H ∨ (n < 2 * x ∧ n - x ∉ H)) with hA2
  have hadm : GAdm n m A2 := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    let T : AddSubmonoid ℕ :=
      { carrier := {y | y ∈ H ∨ (∃ x, n < 2 * x ∧ n - x ∉ H ∧ ∃ h ∈ H, y = x + h) ∨ n < y}
        zero_mem' := Or.inl H.zero_mem
        add_mem' := by
          rintro a b (ha | ⟨x, hx1, hx2, h, hh, rfl⟩ | ha) (hb | ⟨x', hx1', hx2', h', hh', rfl⟩ | hb)
          · exact Or.inl (H.add_mem ha hb)
          · exact Or.inr (Or.inl ⟨x', hx1', hx2', h' + a, H.add_mem hh' ha, by ring⟩)
          · exact Or.inr (Or.inr (by show n < a + b; omega))
          · exact Or.inr (Or.inl ⟨x, hx1, hx2, h + b, H.add_mem hh hb, by ring⟩)
          · exact Or.inr (Or.inr (by show n < x + h + (x' + h'); omega))
          · exact Or.inr (Or.inr (by show n < x + h + b; omega))
          · exact Or.inr (Or.inr (by show n < a + b; omega))
          · exact Or.inr (Or.inr (by show n < a + (x' + h'); omega))
          · exact Or.inr (Or.inr (by show n < a + b; omega)) }
    have hle : AddSubmonoid.closure (A2 : Set ℕ) ≤ T := by
      rw [AddSubmonoid.closure_le]
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with hxH | ⟨hx1, hx2⟩
      · exact Or.inl hxH
      · exact Or.inr (Or.inl ⟨x, hx1, hx2, 0, H.zero_mem, by simp⟩)
    intro hn
    rcases hle hn with hnH | ⟨x, -, hx2, h, hh, hxh⟩ | hlt
    · exact hA0.2 hnH
    · apply hx2
      have : n - x = h := by omega
      rw [this]; exact hh
    · exact lt_irrefl _ hlt
  set P := Finset.Icc (n - m) ((n - 1) / 2) with hP
  let φ : ℕ → ℕ := fun y => if y ∈ H then y else n - y
  have hφmem : ∀ y ∈ P, φ y ∈ A2 ∧ m' < φ y := by
    intro y hy
    have hy' := Finset.mem_Icc.mp hy
    by_cases hyH : y ∈ H
    · simp only [φ, hyH, ite_true]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl hyH⟩,
        by omega⟩
    · simp only [φ, hyH, ite_false]
      have e : n - (n - y) = y := by omega
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Or.inr ⟨by omega, by rw [e]; exact hyH⟩⟩, by omega⟩
  have hφinj : Set.InjOn φ P := by
    intro y hy y' hy' h
    have hy1 := Finset.mem_Icc.mp hy
    have hy1' := Finset.mem_Icc.mp hy'
    simp only [φ] at h
    split_ifs at h <;> omega
  have hA0sub : A0 ⊆ A2 := by
    intro x hx
    have := Finset.mem_Icc.mp (hA0.1 hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨this.1, by omega⟩,
      Or.inl (AddSubmonoid.subset_closure hx)⟩
  have hdisj : Disjoint A0 (P.image φ) := by
    rw [Finset.disjoint_left]
    intro x hx hxi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxi
    have h3 := (hφmem y hy).2
    have := Finset.mem_Icc.mp (hA0.1 hx)
    omega
  have hcount : A0.card + P.card ≤ A2.card := by
    rw [← Finset.card_image_of_injOn hφinj, ← Finset.card_union_of_disjoint hdisj]
    apply Finset.card_le_card
    apply Finset.union_subset hA0sub
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (hφmem y hy).1
  have hPc : P.card = m - n / 2 := by
    rw [hP, Nat.card_Icc]; omega
  have := le_G hadm
  omega

/-- **Reflection identity** (link 0′), exact for every admissible pair. -/
theorem G_reflect {n m : ℕ} (h1 : n ≤ 2 * m + 1) (h2 : m < n) :
    G n m = (m - n / 2) + G n (n - m - 1) :=
  le_antisymm (G_reflect_le h1 h2) (G_reflect_ge h1 h2)

end Erdos361.Entry
