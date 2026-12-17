module
public import Shortcut.W8.Basic

@[expose] public section


/-!
# Lemma 8.38, step 3: rearranging non-cyclic `p`-group fibres onto `ZMod (p^E)`

This is the one genuinely new ingredient of Lemma 8.38 (W1 §2.3(2) step 5). `UnitST.compress` rearranges fibres
over a *cyclic* group `ZMod (p^E)`; here the source fibre group `P` is any finite abelian group of order
`p^E` (in the application `P = ZMod (p^e) × ZMod p`). At every cofactor label `g` and time `t` the occupied
set `O(g,t) ⊆ P` is replaced by the digit-reversed initial segment of `ZMod (p^E)` of the same size.

* additivity: Kneser in `P` (`kneser_ceiling_of_card`, the proof of `UnitST.primePower_kneser_ceiling` with only
  `|P| = p^E` used) plus the subadditivity of `⌊ρ/p^j⌋` (`UnitST.reverseDigits_add_lt_ceiling_bound`);
* closedness and mass: the rearranged family *equals* `UnitST.compress` of the source transported along a bijection
  `ZMod (p^E) ≃ P` of sets (only the counts matter), so `occupancyLayers_closed` and `UnitST.compress_mass` apply.

Then `UnitST.normalized_prefix_le_quotient_sup` (Prop 5.6, power drop) finishes: `prefix_le_of_pgroup_fibre`.
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped Pointwise BigOperators

namespace Shortcut.W8
open Erdos361.Final Erdos361.W0Contract Erdos361.Final.UnitST

section Kneser
variable {P : Type*} [AddCommGroup P] [Fintype P] [DecidableEq P]

/-- Kneser's ceiling bound in any finite abelian group of order `p^e`. -/
theorem kneser_ceiling_of_card {p e : ℕ} (hp : p.Prime) (hP : Fintype.card P = p ^ e)
    (A B : Finset P) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ j ≤ e, p ^ j * (A.card ⌈/⌉ p ^ j + B.card ⌈/⌉ p ^ j - 1) ≤ (A + B).card := by
  let S := A + B
  have hS : S.Nonempty := hA.add hB
  have huniv : (Finset.univ : Finset P).addStab = Finset.univ := by
    apply Finset.coe_injective
    rw [Finset.coe_addStab Finset.univ_nonempty, Finset.coe_univ, AddAction.stabilizer_univ]
    rfl
  have hdiv : S.addStab.card ∣ p ^ e := by
    have h := Finset.card_addStab_dvd_card_addStab hS
      (show S.addStab ⊆ Finset.univ.addStab by rw [huniv]; exact Finset.subset_univ _)
    simpa only [huniv, Finset.card_univ, hP] using h
  obtain ⟨j, hj, horder⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hjpos : 0 < p ^ j := pow_pos hp.pos _
  obtain ⟨a, ha⟩ := Finset.card_addStab_dvd_card_add_addStab A S
  obtain ⟨b, hb⟩ := Finset.card_addStab_dvd_card_add_addStab B S
  have ha' : A.card ≤ p ^ j * a := by
    simpa only [ha, horder] using Finset.card_le_card_add_right (s := A) hS.addStab
  have hb' : B.card ≤ p ^ j * b := by
    simpa only [hb, horder] using Finset.card_le_card_add_right (s := B) hS.addStab
  have hca := (ceilDiv_le_iff_le_mul hjpos).mpr ha'
  have hcb := (ceilDiv_le_iff_le_mul hjpos).mpr hb'
  have hk := Finset.add_kneser A B
  change (A + S.addStab).card + (B + S.addStab).card ≤ S.card + S.addStab.card at hk
  rw [ha, hb, horder] at hk
  have hceil : A.card ⌈/⌉ p ^ j + B.card ⌈/⌉ p ^ j - 1 ≤ a + b - 1 := by omega
  refine ⟨j, hj, (Nat.mul_le_mul_left _ hceil).trans ?_⟩
  change p ^ j * (a + b - 1) ≤ S.card
  rw [Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_one]
  omega

end Kneser

section Rearrange
variable {M : Type*} [AddCommGroup M] {P : Type*} [AddCommGroup P] [Fintype P]

open Classical in
/-- The occupied fibre `O(g,t) = {w ∈ P : t ∈ Ω(g,w)}`. -/
def occP (Ω : M × P → Set ℝ) (g : M) (t : ℝ) : Finset P :=
  Finset.univ.filter (fun w => t ∈ Ω (g, w))

omit [AddCommGroup M] [AddCommGroup P] in
theorem mem_occP (Ω : M × P → Set ℝ) (g : M) (t : ℝ) (w : P) :
    w ∈ occP Ω g t ↔ t ∈ Ω (g, w) := by
  classical
  simp [occP]

/-- The rearranged family on `M × ZMod (p^E)`. -/
def compressP (p E : ℕ) (Ω : M × P → Set ℝ) (x : M × ZMod (p ^ E)) : Set ℝ :=
  {t | reverseDigits p E x.2.val < (occP Ω x.1 t).card}

omit [AddCommGroup M] [AddCommGroup P] in
theorem mem_compressP {p E : ℕ} {Ω : M × P → Set ℝ} {g : M} {z : ZMod (p ^ E)} {t : ℝ} :
    t ∈ compressP p E Ω (g, z) ↔ reverseDigits p E z.val < (occP Ω g t).card := Iff.rfl

omit [AddCommGroup M] [AddCommGroup P] in
/-- `compressP` is `UnitST.compress` of the source transported along any bijection of fibres. -/
theorem compressP_eq_compress {p E : ℕ} [NeZero (p ^ E)] (φ : ZMod (p ^ E) ≃ P)
    (Ω : M × P → Set ℝ) :
    compressP p E Ω = compress (fun x : M × ZMod (p ^ E) => Ω (x.1, φ x.2)) := by
  classical
  funext x
  obtain ⟨g, z⟩ := x
  ext t
  rw [mem_compressP, mem_compress]
  have hcard : (occupied (fun x : M × ZMod (p ^ E) => Ω (x.1, φ x.2)) g t).card =
      (occP Ω g t).card := by
    have he : occupied (fun x : M × ZMod (p ^ E) => Ω (x.1, φ x.2)) g t =
        (occP Ω g t).map φ.symm.toEmbedding := by
      ext z
      simp only [mem_occupied, Finset.mem_map, mem_occP, Equiv.coe_toEmbedding]
      constructor
      · intro h
        exact ⟨φ z, h, φ.symm_apply_apply z⟩
      · rintro ⟨w, hw, rfl⟩
        simpa using hw
    rw [he, Finset.card_map]
  rw [hcard]

variable {p E : ℕ}

theorem compressP_admissible [NeZero (p ^ E)] (hp : p.Prime) (hP : Fintype.card P = p ^ E)
    {Ω : M × P → Set ℝ} {μ : M} {τ : P} (hΩ : TargetAdmissible Ω (μ, τ)) :
    TargetAdmissible (compressP p E Ω) (μ, -1) := by
  classical
  have φ : ZMod (p ^ E) ≃ P := Fintype.equivOfCardEq (by rw [ZMod.card, hP])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨g, z⟩ t ht
    have ht' := mem_compressP.mp ht
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt ht')
    exact hΩ.nonnegative (g, k) t ((mem_occP Ω g t k).mp hk)
  · intro x
    rw [compressP_eq_compress φ]
    exact occupancyLayers_closed (fun y => hΩ.closed _) _ x.1
  · change (0 : ℝ) ∈ compressP p E Ω (0, 0)
    rw [mem_compressP, ZMod.val_zero, reverseDigits_zero]
    exact Finset.card_pos.mpr ⟨0, (mem_occP Ω 0 0 0).mpr hΩ.origin⟩
  · rintro ⟨g, z⟩ ⟨h, w⟩ s t hs ht
    have hs' := mem_compressP.mp hs
    have ht' := mem_compressP.mp ht
    have hsub : occP Ω g s + occP Ω h t ⊆ occP Ω (g + h) (s + t) := by
      intro k hk
      obtain ⟨z', hz', w', hw', rfl⟩ := Finset.mem_add.mp hk
      exact (mem_occP Ω _ _ _).mpr
        (hΩ.additive (g, z') (h, w') s t
          ((mem_occP Ω g s z').mp hz') ((mem_occP Ω h t w').mp hw'))
    obtain ⟨j, hj, hcard⟩ := kneser_ceiling_of_card hp hP (occP Ω g s) (occP Ω h t)
      (Finset.card_pos.mp (Nat.zero_lt_of_lt hs')) (Finset.card_pos.mp (Nat.zero_lt_of_lt ht'))
    change s + t ∈ compressP p E Ω (g + h, z + w)
    rw [mem_compressP, ZMod.val_add]
    exact (reverseDigits_add_lt_ceiling_bound hp.pos hj hs' ht').trans_le
      (hcard.trans (Finset.card_le_card hsub))
  · intro ht
    have hr := mem_compressP.mp ht
    rw [val_neg_one, reverseDigits_last hp.pos] at hr
    have hproper : occP Ω μ 1 ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr (fun h => hΩ.avoids
        ((mem_occP Ω μ 1 τ).mp (by rw [h]; exact Finset.mem_univ _)))
    have hcard := Finset.card_lt_card hproper
    rw [Finset.card_univ, hP] at hcard
    omega

omit [AddCommGroup M] [AddCommGroup P] in
theorem compressP_mass [Fintype M] [NeZero (p ^ E)] (hP : Fintype.card P = p ^ E)
    {Ω : M × P → Set ℝ} (hclosed : ∀ x, IsClosed (Ω x)) (d : ℝ) :
    prefixMass (compressP p E Ω) d = prefixMass Ω d := by
  classical
  have φ : ZMod (p ^ E) ≃ P := Fintype.equivOfCardEq (by rw [ZMod.card, hP])
  rw [compressP_eq_compress φ,
    compress_mass (Ω := fun x : M × ZMod (p ^ E) => Ω (x.1, φ x.2)) (fun x => hclosed _) d]
  let Ψ : M × ZMod (p ^ E) ≃ M × P := Equiv.prodCongr (Equiv.refl M) φ
  unfold prefixMass
  have hs := Ψ.sum_comp (fun x => intervalMass (Ω x) d)
  have hc := Fintype.card_congr Ψ
  exact congrArg₂ (· / ·) hs (congrArg (fun n : ℕ => (n : ℝ)) hc)

theorem compressP_trivial_zero [NeZero (p ^ E)] {Ω : M × P → Set ℝ}
    (hzero : ∀ x, (0 : ℝ) ∈ Ω x → x = 0) (x : M × ZMod (p ^ E))
    (hx : (0 : ℝ) ∈ compressP p E Ω x) : x = 0 := by
  classical
  obtain ⟨g, z⟩ := x
  have hx' := mem_compressP.mp hx
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hx')
  have hg : g = 0 := congrArg Prod.fst (hzero (g, k) ((mem_occP Ω g 0 k).mp hk))
  have hsub : occP Ω g 0 ⊆ {0} := by
    intro w hw
    exact Finset.mem_singleton.mpr
      (congrArg Prod.snd (hzero (g, w) ((mem_occP Ω g 0 w).mp hw)))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hcard
  have hz : (cyclicDigitRank p E z).val = 0 := by rw [cyclicDigitRank_val]; omega
  have h₀ : (cyclicDigitRank p E 0).val = 0 := by
    rw [cyclicDigitRank_val, ZMod.val_zero, reverseDigits_zero]
  exact Prod.ext hg ((cyclicDigitRank p E).injective (Fin.ext (hz.trans h₀.symm)))

/-- Lemma 8.38 steps 3–4: an ordinary family on `M × P`, `|P| = p^(e+1)`, with time zero only at the origin,
is dominated by the ordinary supremum on `M × ZMod (p^e)` with target `(μ, -1)`. -/
theorem prefix_le_of_pgroup_fibre [Fintype M] {e : ℕ} [NeZero p] [NeZero (p ^ e)]
    [NeZero (p ^ (e + 1))] (hp : p.Prime) (he : 0 < e) (hP : Fintype.card P = p ^ (e + 1))
    {μ : M} {τ : P} {Ω : M × P → Set ℝ} (hΩ : TargetAdmissible Ω (μ, τ))
    (hzero : ∀ x, (0 : ℝ) ∈ Ω x → x = 0) {d : ℝ} (hd : 0 ≤ d) :
    prefixMass Ω d ≤ ordinarySup ((μ, (-1 : ZMod (p ^ e))) : M × ZMod (p ^ e)) d := by
  rw [← compressP_mass hP hΩ.closed d]
  exact normalized_prefix_le_quotient_sup hp he (compressP_admissible hp hP hΩ)
    (compressP_trivial_zero hzero) hd

end Rearrange

end Shortcut.W8

#print axioms Shortcut.W8.kneser_ceiling_of_card
#print axioms Shortcut.W8.compressP_admissible
#print axioms Shortcut.W8.compressP_mass
#print axioms Shortcut.W8.prefix_le_of_pgroup_fibre
