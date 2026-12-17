module
public import Erdos361.Paper.Defs
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section


/-!
# Budgets: quotients and subgroups avoiding the target

* `Pays.map`: a budget for `(G, ν, d)` is a budget for every quotient (§9);
* `exists_avoiding`: a target outside `nG` is avoided by a subgroup of index at most `n`
  (`lem:abelian-elementary`, by a character of `G/nG`);
* `inMul_of_budget`: a budget `B < d/n` forces `ν ∈ nG`.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (InMul)

namespace Erdos361.Paper

/-! ## The budget under quotients -/

section Budget
variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- §9: the budget is valid for every quotient. -/
theorem Pays.map {ν : G} {d B : ℝ} (h : Pays ν d B) (π : G →+ H) (hπ : Function.Surjective π) :
    Pays (π ν) d B where
  env := h.env
  index J hJ := by
    have := h.index (J.comap π) (fun hx => hJ hx)
    rwa [AddSubgroup.index_comap_of_surjective J hπ] at this
  prime p hp hd hn := by
    refine h.prime p hp (hd.trans ?_) (fun hx => hn (CoreJiaR7.inMul_map π hx))
    rw [CoreJiaR7Counted.card_eq_ker_mul π hπ]
    exact dvd_mul_left _ _

theorem Pays.nonneg {ν : G} {d B : ℝ} (h : Pays ν d B) : 0 ≤ B :=
  (Erdos361.W0Foundations.envelope_nonneg d).trans h.env

/-- A budget may be enlarged. -/
theorem Pays.mono {ν : G} {d B B' : ℝ}
    (h : Pays ν d B) (hB : B ≤ B') : Pays ν d B' :=
  ⟨h.env.trans hB, fun J hJ => (h.index J hJ).trans hB,
    fun p hp hd hn => (h.prime p hp hd hn).trans hB⟩

end Budget

/-! ## Subgroups of small index avoiding the target -/

/-- If `ν ∉ nG`, some subgroup of index at most `n` avoids `ν`. -/
theorem exists_avoiding {G : Type*} [AddCommGroup G] [Fintype G] {n : ℕ} (hn : 0 < n) {ν : G}
    (h : ¬ InMul n ν) : ∃ J : AddSubgroup G, ν ∉ J ∧ J.index ≤ n := by
  classical
  have _ : NeZero n := ⟨hn.ne'⟩
  set K : AddSubgroup G := (nsmulAddMonoidHom (α := G) n).range with hK
  have hν : (QuotientAddGroup.mk' K ν) ≠ 0 := fun h0 =>
    h ((QuotientAddGroup.eq_zero_iff ν).mp h0)
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr hν
  have hpow : ∀ g : G, ψ (QuotientAddGroup.mk' K g) ^ n = 1 := fun g => by
    rw [← AddChar.map_nsmul_eq_pow, ← map_nsmul,
      show QuotientAddGroup.mk' K (n • g) = 0 from
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨g, rfl⟩, AddChar.map_zero_eq_one]
  let f : G →+ Additive (rootsOfUnity n ℂ) := AddMonoidHom.mk'
    (fun g => Additive.ofMul (rootsOfUnity.mkOfPowEq _ (hpow g))) (fun a b => by
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      simp [AddChar.map_add_eq_mul])
  refine ⟨f.ker, fun hm => hψ ?_, ?_⟩
  · have h1 := congrArg (fun z => ((Additive.toMul z : rootsOfUnity n ℂ) : ℂˣ).val)
      (AddMonoidHom.mem_ker.mp hm)
    simpa [f] using h1
  · rw [AddSubgroup.index_ker]
    calc Nat.card f.range ≤ Nat.card (Additive (rootsOfUnity n ℂ)) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = Nat.card (rootsOfUnity n ℂ) := Nat.card_congr Additive.toMul
      _ = n := Complex.card_rootsOfUnity n

/-- If every subgroup avoiding `ν` costs at most `B < d/n`, then `ν ∈ nG`. -/
theorem inMul_of_budget {G : Type*} [AddCommGroup G] [Fintype G] {ν : G} {d B : ℝ} (hd : 0 < d)
    {n : ℕ} (hn : 0 < n) (hJ : ∀ J : AddSubgroup G, ν ∉ J → d / (J.index : ℝ) ≤ B)
    (hB : B < d / (n : ℝ)) : InMul n ν := by
  by_contra h
  obtain ⟨J, hν, hi⟩ := exists_avoiding hn h
  have h0 : (0 : ℝ) < J.index := by
    exact_mod_cast Nat.pos_of_ne_zero J.index_ne_zero_of_finite
  have := div_le_div_of_nonneg_left hd.le h0 (show (J.index : ℝ) ≤ n by exact_mod_cast hi)
  linarith [hJ J hν]

end Erdos361.Paper
end

#print axioms Erdos361.Paper.inMul_of_budget
