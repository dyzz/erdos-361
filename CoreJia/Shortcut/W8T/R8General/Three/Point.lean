module
public import Shortcut.W8T.R8General.Three.Rotate

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
noncomputable section
open Finset
namespace Shortcut.W8T.R8General.LB.Three
open Shortcut.W8T.Z Shortcut.W8T.R8General
variable {n c z : ℕ} {Z K L G R H B : List ℕ} {y : ℕ → ℝ}

variable {u v : ℕ} {Z' : List ℕ}
abbrev shift (C : Cfg) (u : ℕ) (Z' : List ℕ) :=
  cfg C.n C.c Z' (rot C.n u C.z) (C.K.map (rot C.n u)) (C.L.map (rot C.n u))

def move (C : Cfg) (v : ℕ) (Z' : List ℕ) (y : ℕ → ℝ) (j : ℕ) : ℝ :=
  y (if j ≤ 2 then j else if j < C.n+2 then rot C.n v (j-2)+2
    else C.v (rot C.n v (Z'[j-(C.n+2)]?.getD 0)))

variable {C : Cfg}
@[simp] theorem move0 : move C v Z' y 0 = y 0 := by simp [move]
@[simp] theorem move1 : move C v Z' y 1 = y 1 := by simp [move]
@[simp] theorem move2 : move C v Z' y 2 = y 2 := by simp [move]

namespace UnitFix
variable (U : UnitFix C.n C.c u v)
include U
theorem movew {i : ℕ} (hi : i < C.n) (h0 : i ≠ 0) :
    move C v Z' y (rot C.n u i+2) = y (i+2) := by
  have ht := U.lt i
  have hx := mt (U.zero hi).mp h0
  unfold move
  rw [ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel,U.back _ hi]
theorem movebb {i : ℕ} (hi : i < C.n) :
    bb (move C v Z' y) (rot C.n u i) = bb y i := by
  by_cases e : i=0
  · simp [bb,e,rot]
  · simp [bb,U.zero hi,e,U.movew hi e]
theorem moveww {i : ℕ} (hi : i < C.n) :
    ww (move C v Z' y) (rot C.n u i) = ww y i := by
  by_cases e : i=0
  · simp [ww,e,rot]
  · simp [ww,U.zero hi,e,U.movew hi e]

variable (S : Setting C) (P : Z'.Perm (C.Z.map (rot C.n u)))
include P S
theorem movev {i : ℕ} (hi : i ∈ C.Z) :
    move C v Z' y ((shift C u Z').v (rot C.n u i)) = y (C.v i) := by
  have ht := P.mem_iff.mpr (List.mem_map_of_mem hi)
  have hn := S.npos
  change move C v Z' y (C.n+2+Z'.idxOf (rot C.n u i)) = _
  unfold move
  rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_idxOf ht,Option.getD_some,U.back _ (S.Zn _ hi)]

theorem setting : Setting (shift C u Z') := by
  have kl : ∀ i ∈ C.K, i < C.n := fun i hi => S.Ln _ (S.KL i hi)
  refine ⟨U.pos,U.small,le_rfl,P.nodup_iff.mpr (U.nodup S.Znd S.Zn),
    U.nodup S.Knd kl,U.nodup S.Lnd S.Ln,?_,?_,?_,P.mem_iff.mpr (List.mem_map_of_mem S.zZ),
    fun h => S.zz (U.sum2.mp h)⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (P.mem_iff.mp hi)
    exact U.lt _
  · intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact U.lt _
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact List.mem_map_of_mem (S.KL _ hj)

theorem same (hd : C.D = Dof C.n C.c C.Z) :
    let A := shift C u Z'
    let w := move C v Z' y
    (goal A).ev w + (const A : ℝ) = (goal C).ev y + (const C : ℝ) := by
  intro A w
  have hz : (Z'.map (fun i => w (A.v i))).sum = (C.Z.map (fun i => y (C.v i))).sum := by
    rw [(P.map _).sum_eq,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact U.movev S P hi
  have hk : (∑ i ∈ A.K.toFinset, gain w i) = ∑ i ∈ C.K.toFinset, gain y i := by
    rw [List.sum_toFinset _ (U.setting S P).Knd,List.sum_toFinset _ S.Knd]
    change ((C.K.map _).map _).sum = _
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact congrArg (fun t => 6 - 6 * t) (U.movebb (S.Ln _ (S.KL _ hi)))
  have hl : (∑ i ∈ A.L.toFinset, baseGain w i) = ∑ i ∈ C.L.toFinset, baseGain y i := by
    rw [List.sum_toFinset _ (U.setting S P).Lnd,List.sum_toFinset _ S.Lnd]
    change ((C.L.map _).map _).sum = _
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply,baseGain,w,move1,U.movebb (S.Ln i hi)]
  rw [score (U.setting S P),score S,hk,hl]
  have he : A.D.length = C.D.length := by rw [hd];exact U.Dlen P
  change -36 * C.n * w 2 + A.D.length * w 1 + 18 * (Z'.map _).sum + _ + _ = _
  rw [he,hz]
  simp [w]
end UnitFix
end Shortcut.W8T.R8General.LB.Three
