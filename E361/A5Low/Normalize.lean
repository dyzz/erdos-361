module
public import A5Low.IntegerGrowth

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Erdos361.A5Low
open Erdos361.A5H

/-- Normalize the actual full prefix, keeping its exact cardinality and cost. -/
theorem normalize_prefix (K : AddSubmonoid ℕ) {u : ℕ}
    (hne : ((Finset.Icc 1 u).filter (fun k => k∈K)).Nonempty) :
    ∃ g L : ℕ, ∃ B : Finset ℕ,
      0<g ∧ 0<L ∧ g*L≤u ∧
      (∀ k∈(Finset.Icc 1 u).filter (fun k => k∈K),g∣k) ∧
      B.card=((Finset.Icc 1 u).filter (fun k => k∈K)).card+1 ∧
      0∈B ∧ L∈B ∧ B.gcd id=1 ∧
      (∀ k∈B,k≤L ∧ k∈scaledMonoid K g) := by
  let P := (Finset.Icc 1 u).filter (fun k => k∈K)
  let a := P.max' hne
  have haP : a∈P := Finset.max'_mem P hne
  have ha : 1≤a ∧ a≤u ∧ a∈K := by
    have hh : (1≤a ∧ a≤u) ∧ a∈K := by simpa [P] using haP
    exact ⟨hh.1.1,hh.1.2,hh.2⟩
  let A := insert 0 P
  have h0A : 0∈A := Finset.mem_insert_self _ _
  have haA : a∈A := Finset.mem_insert_of_mem haP
  have hA : ∀ x∈A,x≤a ∧ x∈K := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨by omega,K.zero_mem⟩
    · exact ⟨Finset.le_max' P x hx,(Finset.mem_filter.mp hx).2⟩
  have hAc : A.card=P.card+1 := Finset.card_insert_of_notMem (by simp [P])
  let g := A.gcd id
  have hgdiv : ∀ x∈A,g∣x := fun x hx => Finset.gcd_dvd hx
  have hg0 : 0<g := by
    have hh := hgdiv a haA
    by_contra hz
    have : g=0 := by omega
    rw [this] at hh
    have : a=0 := by simpa using hh
    omega
  let B := A.image (fun x => x/g)
  let L := a/g
  have h0B : 0∈B := Finset.mem_image.mpr ⟨0,h0A,by simp⟩
  have hLB : L∈B := Finset.mem_image.mpr ⟨a,haA,rfl⟩
  have hLpos : 0<L := Nat.div_pos (Nat.le_of_dvd (by omega : 0<a) (hgdiv a haA)) hg0
  have hprim : B.gcd id=1 := by
    rw [Finset.gcd_image]
    exact Finset.gcd_div_id_eq_one haA (by omega : a≠0)
  have hBc : B.card=A.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    calc
      x=g*(x/g) := (Nat.mul_div_cancel' (hgdiv x hx)).symm
      _ = g*(y/g) := congrArg (fun z => g*z) he
      _ = y := Nat.mul_div_cancel' (hgdiv y hy)
  have hBN : ∀ x∈B,x≤L ∧ x∈scaledMonoid K g := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨Nat.div_le_div_right (hA y hy).1,?_⟩
    change g*(y/g)∈K
    rw [Nat.mul_div_cancel' (hgdiv y hy)]
    exact (hA y hy).2
  refine ⟨g,L,B,hg0,hLpos,?_,?_,?_,h0B,hLB,hprim,hBN⟩
  · change g*(a/g)≤u
    rw [Nat.mul_div_cancel' (hgdiv a haA)]
    exact ha.2.1
  · exact fun k hk => hgdiv k (Finset.mem_insert_of_mem hk)
  · change B.card=P.card+1
    omega
end Erdos361.A5Low
