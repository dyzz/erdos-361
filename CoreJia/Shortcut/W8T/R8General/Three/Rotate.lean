module
public import Shortcut.W8T.R8General.Three.Bounds

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
noncomputable section
open Finset
namespace Shortcut.W8T.R8General.LB.Three
open Shortcut.W8T.Z Shortcut.W8T.R8General
variable {n c z : ℕ} {Z K L G R H B : List ℕ} {y : ℕ → ℝ}

def rot (n u i : ℕ) := u*i%n

structure UnitFix (n c u v : ℕ) : Prop where
  size : 1 < n
  small : c < n
  inv : u*v%n = 1
  fix : u*c%n = c

namespace UnitFix
variable {u v : ℕ} (U : UnitFix n c u v)
include U
theorem pos : 0 < n := lt_trans Nat.zero_lt_one U.size
theorem lt (i : ℕ) : rot n u i < n := Nat.mod_lt _ U.pos
theorem back (i : ℕ) (hi : i < n) : rot n v (rot n u i) = i := by
  unfold rot
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc,Nat.mul_comm v u, Nat.mul_mod, U.inv,Nat.one_mul,
    Nat.mod_mod,Nat.mod_eq_of_lt hi]
theorem symm : UnitFix n c v u := by
  refine ⟨U.size,U.small,by rw [Nat.mul_comm]; exact U.inv,?_⟩
  have h := U.back c U.small
  rw [show rot n u c = c from U.fix] at h
  exact h
theorem inj {i j : ℕ} (hi : i < n) (hj : j < n) (e : rot n u i = rot n u j) : i = j := by
  rw [← U.back i hi,← U.back j hj,e]
theorem zero {i : ℕ} (hi : i < n) : rot n u i = 0 ↔ i = 0 := by
  have h : rot n u 0 = 0 := by simp [rot]
  exact ⟨fun he => U.inj hi U.pos (he.trans h.symm),fun he => he.symm ▸ h⟩
theorem add (i j : ℕ) : rot n u ((i+j)%n) = (rot n u i + rot n u j)%n := by
  unfold rot; rw [Nat.mul_mod_mod,Nat.mul_add,Nat.add_mod (u*i) (u*j) n]
theorem hit {i : ℕ} : rot n u (i%n) = c ↔ i%n = c :=
  ⟨fun h => U.inj (Nat.mod_lt _ U.pos) U.small (h.trans U.fix.symm),
    fun h => h.symm ▸ U.fix⟩
theorem sum2 {i j : ℕ} : (rot n u i + rot n u j)%n = c ↔ (i+j)%n = c := by
  rw [← U.add, U.hit]
theorem sum3 {i j k : ℕ} : (rot n u i + rot n u j + rot n u k)%n = c ↔ (i+j+k)%n = c := by
  rw [← Nat.mod_add_mod, ← U.add,U.sum2,Nat.mod_add_mod]
theorem minus {C C' : Cfg} (h : C.n = n) (e : C.c = c) (h' : C'.n = n) (e' : C'.c = c)
    (i j : ℕ) : C'.sub (rot n u i + rot n u j) = rot n u (C.sub (i+j)) := by
  have hs : C.sub (i+j) < n := by unfold Cfg.sub;rw [h];exact Nat.mod_lt _ U.pos
  unfold Cfg.sub at hs ⊢
  rw [h',e']
  apply (sub_eq_iff U.pos (U.lt _) U.small).mpr
  rw [U.sum3]
  apply (sub_eq_iff U.pos hs U.small).mp
  rw [h,e]
theorem triple {C C' : Cfg} (h : C.n = n) (e : C.c = c) (h' : C'.n = n) (e' : C'.c = c)
    (i j k : ℕ) : C'.sub (rot n u i + rot n u j + rot n u k) = rot n u (C.sub (i+j+k)) := by
  have hs : C.sub (i+j+k) < n := by unfold Cfg.sub;rw [h];exact Nat.mod_lt _ U.pos
  unfold Cfg.sub at hs ⊢
  rw [h',e']
  apply (sub_eq_iff U.pos (U.lt _) U.small).mpr
  rw [← Nat.mod_add_mod, ← Nat.mod_add_mod (rot n u i + rot n u j), ← U.add, ← U.add, U.sum2,
    Nat.mod_add_mod,Nat.add_assoc,Nat.mod_add_mod,← Nat.add_assoc]
  apply (sub_eq_iff U.pos hs U.small).mp
  rw [h,e]
theorem nodup {l : List ℕ} (hd : l.Nodup) (hl : ∀ i ∈ l, i < n) : (l.map (rot n u)).Nodup :=
  hd.map_on fun i hi j hj => U.inj (hl i hi) (hl j hj)
theorem mem {l : List ℕ} (hl : ∀ i ∈ l, i < n) {i : ℕ} (hi : i < n) :
    rot n u i ∈ l.map (rot n u) ↔ i ∈ l :=
  ⟨fun h => by
    obtain ⟨j,hj,hij⟩ := List.mem_map.mp h
    exact U.inj (hl j hj) hi hij ▸ hj, fun h => List.mem_map_of_mem h⟩
variable {Z' : List ℕ} (P : Z'.Perm (Z.map (rot n u)))
include P
theorem Dmem {i : ℕ} (hi : i < n) :
    rot n u i ∈ Dof n c Z' ↔ i ∈ Dof n c Z := by
  rw [mem_Dof,mem_Dof,inCZZ_false,inCZZ_false]
  constructor
  · rintro ⟨_,hh⟩
    exact ⟨hi,fun a ha b hb he => hh _ (P.mem_iff.mpr (List.mem_map_of_mem ha))
      _ (P.mem_iff.mpr (List.mem_map_of_mem hb)) (U.sum3.mpr he)⟩
  · rintro ⟨_,hh⟩
    refine ⟨U.lt _,?_⟩
    intro a ha b hb he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (P.mem_iff.mp ha)
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (P.mem_iff.mp hb)
    exact hh x hx w hw (U.sum3.mp he)
theorem Dlen : (Dof n c Z').length = (Dof n c Z).length := by
  have hd := (pairwise_Dof n c Z).imp ne_of_lt
  have h : (Dof n c Z').Perm ((Dof n c Z).map (rot n u)) := by
    apply (List.perm_ext_iff_of_nodup ((pairwise_Dof n c Z').imp ne_of_lt)
      (U.nodup hd fun _ he => (mem_Dof.mp he).1)).mpr
    intro i
    constructor
    · intro hi
      have h1 := U.symm.back i (mem_Dof.mp hi).1
      exact List.mem_map.mpr ⟨_, (U.Dmem P (U.symm.lt i)).mp (h1.symm ▸ hi),h1⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact (U.Dmem P (mem_Dof.mp hj).1).mpr hj
  simpa using h.length_eq
end UnitFix
end Shortcut.W8T.R8General.LB.Three
