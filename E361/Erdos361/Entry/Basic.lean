module
public import Erdos361.Entry.Defs

@[expose] public section


/-! Elementary facts about `F` and `G`, proved from the definitions. -/
noncomputable section
namespace Erdos361.Entry

theorem card_le_of_subset {m : ℕ} {A : Finset ℕ} (h : A ⊆ Finset.Icc 1 m) : A.card ≤ m := by
  simpa using Finset.card_le_card h

theorem F_bdd (n m : ℕ) : BddAbove {k | ∃ A, FAdm n m A ∧ A.card = k} :=
  ⟨m, by rintro k ⟨A, hA, rfl⟩; exact card_le_of_subset hA.1⟩

theorem G_bdd (n m : ℕ) : BddAbove {k | ∃ A, GAdm n m A ∧ A.card = k} :=
  ⟨m, by rintro k ⟨A, hA, rfl⟩; exact card_le_of_subset hA.1⟩

theorem le_F {n m : ℕ} {A : Finset ℕ} (h : FAdm n m A) : A.card ≤ F n m :=
  le_csSup (F_bdd n m) ⟨A, h, rfl⟩

theorem le_G {n m : ℕ} {A : Finset ℕ} (h : GAdm n m A) : A.card ≤ G n m :=
  le_csSup (G_bdd n m) ⟨A, h, rfl⟩

theorem F_le {n m b : ℕ} (h : ∀ A, FAdm n m A → A.card ≤ b) : F n m ≤ b :=
  csSup_le' (by rintro k ⟨A, hA, rfl⟩; exact h A hA)

theorem G_le {n m b : ℕ} (h : ∀ A, GAdm n m A → A.card ≤ b) : G n m ≤ b :=
  csSup_le' (by rintro k ⟨A, hA, rfl⟩; exact h A hA)


theorem G_le_self (n m : ℕ) : G n m ≤ m := G_le fun _ hA => card_le_of_subset hA.1

theorem GAdm.fAdm {n m : ℕ} {A : Finset ℕ} (h : GAdm n m A) : FAdm n m A := by
  refine ⟨h.1, ?_⟩
  rintro ⟨B, hB, hs⟩
  apply h.2
  rw [← hs]
  exact AddSubmonoid.sum_mem _ fun x hx => AddSubmonoid.subset_closure (hB hx)

/-- Allowing repetition only makes the constraint stronger. -/
theorem G_le_F (n m : ℕ) : G n m ≤ F n m := G_le fun _ hA => le_F hA.fAdm

end Erdos361.Entry
