module
public import Leanify.UpperStab.Systems

@[expose] public section


/-!
# Direct problems with an explicit segment record

`directX md m s`: like `direct`, but the segment, the HALF piece, the QT residue piece and the
objective are given explicitly by `s : SegX`. Used for the kernel of order 11 with an active
target, where the budget is `max(E, P11)` and the segments are cut at the six crossings of `E`
and `P11` (`seg11`).
-/

set_option autoImplicit false
noncomputable section

namespace Leanify.UpperStab

structure SegX where
  lo : ℕ × ℕ
  hi : ℕ × ℕ
  hA : ℤ
  hB : ℤ
  /-- QT residue `qS d + qI ≤ 420 L 0` -/
  qS : ℤ
  qI : ℤ
  /-- objective `420 ∑_{i ≤ m} (L i + V i) ≤ oA d + oB` -/
  oA : ℤ
  oB : ℤ

def directX (md : Mode) (m : ℕ) (s : SegX) : Problem where
  md := md
  m := m
  lo := s.lo
  hi := s.hi
  hα := s.hA
  hβ := s.hB
  base := [⟨[(0, -420)], [], -s.qS, -s.qI⟩]
  alts := [wholeDirect m 0, wholeDirect m 1, wholeDirect m 2]
  obj := ⟨ramp 420 m, ramp 420 m, s.oA, s.oB⟩

theorem directX_sound {md : Mode} {m : ℕ} {s : SegX} {cells : List Cell}
    (hok : checkProblem (directX md m s) cells = true) (hlod : 0 < s.lo.2) (hhid : 0 < s.hi.2)
    {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ} (hS : Sys md m d L V I R) (hI : I ≤ m) (hRI : R ≤ I)
    (hRm : R ≤ m - 1)
    (hlo : (s.lo.1 : ℝ) / s.lo.2 ≤ d) (hhi : d ≤ (s.hi.1 : ℝ) / s.hi.2)
    (hH : 60 * Hfun d ≤ (s.hA : ℝ) * d + s.hB)
    (hqt : ((s.qS : ℝ) * d + s.qI) / 420 ≤ L 0)
    (hW : ∑ i ∈ Finset.range (m + 1), L i ≤ ((m : ℝ) + 1) * wholeB d (V 0)) :
    ∑ i ∈ Finset.range (m + 1), (L i + V i) ≤ ((s.oA : ℝ) * d + s.oB) / 420 := by
  have hmp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hbase : ∀ e ∈ (directX md m s).base, e.holds d L V := by
    intro e he
    simp only [directX, List.mem_singleton] at he
    subst he
    rw [div_le_iff₀ (by norm_num)] at hqt
    simp only [ERow.holds, lsum_cons, lsum_nil]
    push_cast
    linarith
  have halt : ∃ e ∈ (directX md m s).alts, e.holds d L V := by
    rcases whole_alt hmp.le hW with h | h | h
    · refine ⟨wholeDirect m 0, by simp [directX], ?_⟩
      simp only [ERow.holds, wholeDirect, lsum_ramp, lsum_nil]
      push_cast; linarith
    · refine ⟨wholeDirect m 1, by simp [directX], ?_⟩
      simp only [ERow.holds, wholeDirect, lsum_ramp, lsum_cons, lsum_nil]
      push_cast; linarith
    · refine ⟨wholeDirect m 2, by simp [directX], ?_⟩
      simp only [ERow.holds, wholeDirect, lsum_ramp, lsum_cons, lsum_nil]
      push_cast; linarith
  have h := checkProblem_sound (P := directX md m s) hok hlod hhid hS hI hRI hRm ⟨hlo, hhi⟩ hH
    hbase halt
  simp only [ERow.holds, directX, lsum_ramp] at h
  rw [Finset.sum_add_distrib, le_div_iff₀ (by norm_num)]
  push_cast at h
  linarith

/-! ## Partial covers and DENSE-HALF alternatives -/







/-! ## The pieces of `direct_sound`, for partial covers -/




/-- The 13 segments of the gap for the kernel of order 11 with an active target:
budget `22 max(E, P11)`, i.e. `420 · 22 E_k = 11 (eS d + eI)` or `420 · 22 P11`
(`3360 d - 504` below `2/5`, `4200 d - 840` above). -/
def seg11 : ℕ → SegX
  | 0 => ⟨(1, 3), (9, 25), 20, 0, 0, 70, 0, 770⟩
  | 1 => ⟨(9, 25), (91, 240), 45, -9, 0, 70, 0, 770⟩
  | 2 => ⟨(91, 240), (23, 60), 45, -9, 0, 70, 3360, -504⟩
  | 3 => ⟨(23, 60), (27, 70), 45, -9, 840, -252, 3360, -504⟩
  | 4 => ⟨(27, 70), (2, 5), 45, -9, 840, -252, 9240, -2772⟩
  | 5 => ⟨(167, 400), (21, 50), 45, -9, 0, 84, 0, 924⟩
  | 6 => ⟨(21, 50), (59, 140), 45, -9, 0, 84, 4200, -840⟩
  | 7 => ⟨(59, 140), (71, 168), 45, -9, 840, -270, 4200, -840⟩
  | 8 => ⟨(71, 168), (3, 7), 45, -9, 840, -270, 9240, -2970⟩
  | 9 => ⟨(3, 7), (61, 140), 66, -18, 0, 90, 0, 990⟩
  | 10 => ⟨(61, 140), (37, 84), 66, -18, 0, 90, 4200, -840⟩
  | 11 => ⟨(37, 84), (4, 9), 66, -18, 840, -280, 4200, -840⟩
  | _ => ⟨(4, 9), (17, 36), 66, -18, 840, -280, 9240, -3080⟩

end Leanify.UpperStab
