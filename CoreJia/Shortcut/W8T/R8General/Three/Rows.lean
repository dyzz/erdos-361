module
public import Shortcut.W8T.R8General.Three.Branch
public import Shortcut.W8T.R8General.Three.Shape
public import Shortcut.W8T.R8General.Three.Point

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
noncomputable section
open Finset
namespace Shortcut.W8T.R8General.LB.Three
open Shortcut.W8T.Z Shortcut.W8T.R8General
variable {n c z : ℕ} {Z K L G R H B : List ℕ} {y : ℕ → ℝ}

namespace UnitFix
variable {u v : ℕ} {Z' : List ℕ}
variable (U : UnitFix n c u v) (S : Setting (cfg n c Z z K L))
    (P : Z'.Perm (Z.map (rot n u)))
include U S P

theorem rows (h0 : ∀ j, 0 ≤ y j) (hr : Rows (cfg n c Z z K L) y) :
    Rows (shift (cfg n c Z z K L) u Z') (move (cfg n c Z z K L) v Z' y) := by
  let C := cfg n c Z z K L
  let A := shift C u Z'
  let w := move C v Z' y
  have ht : Setting A := U.setting S P
  have m0 : w 0 = y 0 := move0
  have m1 : w 1 = y 1 := move1
  have mv : ∀ i ∈ Z, w (A.v (rot n u i)) = y (C.v i) := fun i hi => U.movev S P hi
  have mw : ∀ i < n, ww w (rot n u i) = ww y i := fun i hi => U.moveww hi
  have mb : ∀ i < n, bb w (rot n u i) = bb y i := fun i hi => U.movebb hi
  have back : ∀ i < n, i ≠ 0 → w (i+2) = y (rot n v i + 2) := by
    intro i hi hn
    have e := U.symm.back i hi
    have h : rot n v i ≠ 0 := mt (U.symm.zero hi).mp hn
    simpa only [show C.n = n from rfl,e] using (U.movew (C := C) (Z' := Z') (y := y) (U.symm.lt i) h)
  intro d r e
  change rowOf A d = some r at e
  change r.Holds w
  cases d with
  | xw i =>
    simp only [rowOf] at e
    split at e
    · rename_i hi
      have hn : i < n := hi.2
      have hp : i ≠ 0 := Nat.ne_of_gt hi.1
      have h := row_xw hr (i := rot n v i) (Nat.one_le_iff_ne_zero.mpr (mt (U.symm.zero hn).mp hp)) (U.symm.lt i)
      cases e
      simp [Ineq.Holds,Form.ev,m1,back i hn hp];linarith
    · contradiction
  | wge i =>
    simp only [rowOf] at e
    split at e
    · rename_i hi
      have hn : i < n := hi.2.1
      have hp : i ≠ 0 := Nat.ne_of_gt hi.1
      have ha : 1 ≤ rot n v i := Nat.one_le_iff_ne_zero.mpr (mt (U.symm.zero hn).mp hp)
      have hd : rot n v i ∉ Dof n c Z := by
        intro h
        have hh := (U.Dmem P (U.symm.lt i)).mpr h
        rw [U.symm.back i hn] at hh
        exact hi.2.2 hh
      have h := hr (.wge (rot n v i)) ⟨[(rot n v i + 2,-1)],-1⟩
        (by simp [rowOf,hd,ha,U.symm.lt i])
      cases e
      simpa only [Ineq.Holds,Form.ev,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,back i hn hp] using h
    · contradiction
  | wle i =>
    simp only [rowOf] at e
    split at e
    · rename_i hi
      have hn : i < n := hi.2.1
      have hp : i ≠ 0 := Nat.ne_of_gt hi.1
      have hl : rot n v i ∈ L := by
        apply (U.mem (l := L) S.Ln (U.symm.lt i)).mp
        rw [U.symm.back i hn]
        exact hi.2.2
      have h := (weights S hr (h0 1) _ hl).2
      have he : rot n v i ≠ 0 := mt (U.symm.zero hn).mp hp
      cases e
      simpa [Ineq.Holds,Form.ev,back i hn hp,bb,he] using h
    · contradiction
  | sub i j =>
    apply shapeSub e
    intro a ha b hb
    have hh := row_sub hr h0 _ (U.symm.lt a) _ (U.symm.lt b)
    rw [← U.symm.add] at hh
    have eq : ∀ i < n, ww w i = ww y (rot n v i) := by
      intro i hi
      simpa only [U.symm.back i hi] using mw _ (U.symm.lt i)
    change ww w ((a+b)%n) ≤ _
    rw [eq _ (Nat.mod_lt _ U.pos),eq a ha,eq b hb]
    exact hh
  | vz a =>
    have ha : a ∈ A.Z := by
      by_contra h; simp [rowOf,h] at e
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (P.mem_iff.mp ha)
    have h : w (A.v (rot n u j)) ≤ w (A.v A.z) := by
      change w (A.v (rot n u j)) ≤ w (A.v (rot n u z))
      rw [mv _ hj,mv _ S.zZ]
      exact row_vz hr hj
    simp only [rowOf,ha,true_and] at e
    split at e
    · cases e; unfold Ineq.Holds; split_ifs <;> simp [Form.ev] <;> linarith
    · contradiction
  | vb a =>
    have ha : a ∈ A.Z := by by_contra h; simp [rowOf,h] at e
    apply (shapeVB ha (ht.Zn _ ha) e).mpr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (P.mem_iff.mp ha)
    rw [m1,mb _ (S.Zn _ hj),mv _ hj]
    obtain ⟨r',e'⟩ : ∃ r', rowOf C (.vb j) = some r' := by
      have : j ∈ C.Z := hj
      rw [rowOf, ite_eq_left this]; split <;> simp
    exact (shapeVB hj (S.Zn _ hj) e').mp (hr _ _ e')
  | vpair a b =>
    have hab : a ∈ A.Z ∧ b ∈ A.Z ∧ a ≤ b := by by_contra h; rw [rowOf,ite_eq_right h] at e;contradiction
    apply (shapePair hab.1 hab.2.1 hab.2.2 ht.npos e).mpr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (P.mem_iff.mp hab.1)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (P.mem_iff.mp hab.2.1)
    have he := U.minus (C := C) (C' := A) rfl rfl rfl rfl i j
    have hl : C.sub (i+j) < n := Nat.mod_lt _ U.pos
    rw [he,m0,m1,mv _ hi,mv _ hj,mw _ hl]
    exact pairAt hr hi hj U.pos
  | vshift a i =>
    have ha : a ∈ A.Z ∧ i ∈ A.shiftSet a := by by_contra h;rw [rowOf,ite_eq_right h] at e;contradiction
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (P.mem_iff.mp ha.1)
    obtain ⟨k,hk,hj⟩ := List.mem_flatMap.mp ha.2
    change k ∈ K.map (rot n u) at hk
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
    obtain ⟨j,hj,hij⟩ := List.mem_map.mp hj
    change j ∈ L.map (rot n u) at hj
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
    change A.sub (rot n u b + rot n u p + rot n u q) = i at hij
    rw [U.triple (C := C) (C' := A) rfl rfl rfl rfl] at hij
    subst i
    apply (shapeShift ha.1 ha.2 (U.lt _) e).mpr
    have hl : C.sub (b+p+q) < n := Nat.mod_lt _ U.pos
    rw [m0,m1,mw _ hl,mv _ hb]
    have hmem : C.sub (b+p+q) ∈ C.shiftSet b :=
      List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩
    obtain ⟨r',h'⟩ : ∃ r', rowOf C (.vshift b (C.sub (b+p+q))) = some r' := by
      have : b ∈ C.Z := hb
      simp [rowOf,this,hmem]
    exact (shapeShift hb hmem hl h').mp (hr _ _ h')
  | hlo => cases e; exact hr .hlo _ rfl
  | hhi => cases e; exact hr .hhi _ rfl
  | xhalf => cases e; exact hr .xhalf _ rfl
  | bn => cases e; exact hr .bn _ rfl
  | b79 => cases e; exact hr .b79 _ rfl
  | bq => cases e; exact hr .bq _ rfl
  | b138 => cases e; exact hr .b138 _ rfl
  | bm1 | bm2 => contradiction
end UnitFix
end Shortcut.W8T.R8General.LB.Three
