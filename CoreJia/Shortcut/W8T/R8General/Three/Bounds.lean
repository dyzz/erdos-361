module
public import Shortcut.W8T.R8General.Three.Test

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
noncomputable section
open Finset
namespace Shortcut.W8T.R8General.LB.Three
open Shortcut.W8T.Z Shortcut.W8T.R8General
variable {n c z : ℕ} {Z K L G R H B : List ℕ} {y : ℕ → ℝ}

abbrev cfg (n c : ℕ) (Z : List ℕ) (z : ℕ) (K L : List ℕ) : Cfg :=
  ⟨n,c,3,Z,Dof n c Z,z,K,L⟩

def gain (y : ℕ → ℝ) (i : ℕ) := 6 - 6 * bb y i
def baseGain (y : ℕ → ℝ) (i : ℕ) := 12 + 8 * y 1 - 12 * bb y i

theorem score {C : Cfg} (S : Setting C) (y : ℕ → ℝ) :
    (goal C).ev y + (const C : ℝ) =
    -36 * C.n * y 2 + C.D.length * y 1 + 18 * (C.Z.map fun i => y (C.v i)).sum +
    (∑ i ∈ C.K.toFinset, gain y i) + ∑ i ∈ C.L.toFinset, baseGain y i := by
  have hK := fun i hi => S.Ln i (S.KL i hi)
  rw [goal_eq S, List.sum_toFinset _ S.Knd, List.sum_toFinset _ S.Lnd,
    list_sum_nodup S.Knd hK, list_sum_nodup S.Lnd S.Ln]
  have h : (∑ i ∈ range C.n, if i ∈ C.K then gain y i else 0) =
      6 * (C.K.length : ℝ) - 6 * ∑ i ∈ range C.n, if i ∈ C.K then bb y i else 0 := by
    rw [length_eq_sum S.Knd hK, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ C.K <;> simp [gain, hi]
  have h' : (∑ i ∈ range C.n, if i ∈ C.L then baseGain y i else 0) =
      (12 + 8 * y 1) * (C.L.length : ℝ) - 12 * ∑ i ∈ range C.n, if i ∈ C.L then bb y i else 0 := by
    rw [length_eq_sum S.Lnd S.Ln, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ C.L <;> simp [baseGain, hi]
  have h'' : ∑ i ∈ range C.n, (aK C.K C.L i : ℝ) * bb y i =
      (∑ i ∈ range C.n, if i ∈ C.K then bb y i else 0) +
      2 * ∑ i ∈ range C.n, if i ∈ C.L then bb y i else 0 := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ C.L <;> by_cases hj : i ∈ C.K <;> simp [aK,hi,hj] <;> ring
  rw [h,h',h'']
  ring

structure State (n c : ℕ) (Z : List ℕ) (z : ℕ) (K L G R H B : List ℕ) : Prop where
  S : Setting (cfg n c Z z K L)
  avoid : ∀ a ∈ Z, ∀ i ∈ K, ∀ j ∈ L, (a+i+j)%n ≠ c
  gnd : G.Nodup
  rnd : R.Nodup
  gl : ∀ i ∈ G, i ∈ L
  cover : ∀ i ∈ L, i ∈ G ∨ i ∈ R
  hk : ∀ i ∈ H, i ∈ K
  bk : ∀ i ∈ B, i ∉ K

theorem extraSharp (s : State n c Z z K L G R H B) :
    let ok := can n c Z G R B
    (K.toFinset \ (G.filter ok).toFinset).card ≤
      (R.filter ok).length + min 2 Z.length * (R.toFinset \ L.toFinset).card := by
  intro ok
  let lost := R.toFinset \ L.toFinset
  let A := if Z.length ≤ 2 then Z.toFinset else ∅
  let missed := (A ×ˢ lost).image (fun p => (cfg n c Z z K L).sub (p.1 + p.2))
  have ha : A.card ≤ min 2 Z.length := by
    unfold A
    split
    · exact le_min ((List.toFinset_card_le _).trans (by assumption)) (List.toFinset_card_le _)
    · simp
  have h : K.toFinset \ (G.filter ok).toFinset ⊆ (R.filter ok).toFinset ∪ missed := by
    intro i hi
    simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_filter] at hi
    have hL : i ∈ L := s.S.KL i hi.1
    by_cases e : ok i = true
    · exact mem_union_left _ (List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨(s.cover _ hL).resolve_left (fun h => hi.2 ⟨h,e⟩),e⟩))
    have hn : i ∉ B := fun h => s.bk i h hi.1
    simp only [ok, can, Bool.and_eq_true, Bool.not_eq_true'] at e
    have hc : (Z.any fun a => (if Z.length ≤ 2 then G ++ R else G).any
        fun j => (a+i+j)%n == c) = true := by
      by_contra hf
      apply e
      exact ⟨by simpa using hn, by simpa using hf⟩
    obtain ⟨a,haz,hj⟩ := List.any_eq_true.mp hc
    obtain ⟨j,hj,he⟩ := List.any_eq_true.mp hj
    have eq := beq_iff_eq.mp he
    have hl : j ∉ L := fun h => s.avoid _ haz i hi.1 _ h eq
    have hg : j ∉ G := fun h => hl (s.gl _ h)
    have hz : Z.length ≤ 2 := by
      by_contra bad
      rw [ite_eq_right bad] at hj
      exact hg hj
    rw [ite_eq_left hz] at hj
    have hr := (List.mem_append.mp hj).resolve_left hg
    apply mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨(a,j), Finset.mem_product.mpr ⟨by simp [A,hz,haz],by simp [lost,hr,hl]⟩, ?_⟩
    apply (sub_eq_iff s.S.npos (s.S.Ln i hL) s.S.cn).mpr
    dsimp
    rw [show a+j+i=a+i+j by omega]
    exact eq
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add (List.toFinset_card_le _) ?_))
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul_right _ ha

theorem extra (s : State n c Z z K L G R H B) :
    (K.toFinset \ (G.filter (can n c Z G R B)).toFinset).card ≤
      (R.filter (can n c Z G R B)).length + 2 * (R.toFinset \ L.toFinset).card :=
  (extraSharp s).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _)

theorem addBound (A D : Finset ℕ) (f : ℕ → ℝ) (m : ℝ)
    (h1 : ∀ i ∈ A, f i ≤ m) (h2 : ∀ i ∈ D, 0 ≤ f i) :
    A.sum f ≤ D.sum f + ((A \ D).card : ℝ) * m := by
  have h := Finset.sum_le_card_nsmul (A \ D) f m (fun i hi => h1 i (mem_sdiff.mp hi).1)
  rw [nsmul_eq_mul] at h
  have h' := Finset.sum_le_sum_of_subset_of_nonneg (s := A) (t := (A \ D) ∪ D) (f := f)
    (by intro i hi; simp; tauto) (by
      intro i hi hn
      exact h2 i ((mem_union.mp hi).resolve_left (fun hh => hn (mem_sdiff.mp hh).1)))
  rw [sum_union (Finset.disjoint_left.mpr (fun _ h1 h2 => (mem_sdiff.mp h1).2 h2))] at h'
  linarith only [h',h]

end Shortcut.W8T.R8General.LB.Three
