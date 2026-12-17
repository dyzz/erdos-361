module
public import Leanify.UpperStab.Arith

@[expose] public section


/-!
# G44G45 shortcut: segment-parametric problems for the existing `UpperStab` checker

The checker `Leanify.UpperStab.checkProblem` and its soundness `checkProblem_sound` are generic in the
`Problem` record; only `direct` / `grid` / `SegArith` of `Leanify.UpperStab` are tied to the fixed
segment table `segLo`/`segHi`/`eS`/`eI`/`hA`/`hB`. Here the same three objects take the segment
`[lo.1/lo.2, hi.1/hi.2]`, the HALF constants `hα, hβ` and the budget line
`2B(d) = (eS d + eI)/420` as explicit parameters (`sdirect`, `sgrid`, `SArith`). Proofs are the
proofs of `direct_sound`, `grid_sound`, `segArith_of_direct`, `segArith_of_grid` with the table
lookups replaced by the parameters.
-/

set_option autoImplicit false
noncomputable section
open Finset

namespace Shortcut.G44G45
open Leanify.UpperStab

/-- QT residue for the budget line: `-420 L 0 ≤ -(eS d + eI)`, i.e. `2B(d) ≤ L 0`. -/
def sqt (eS eI : ℤ) : ERow := ⟨[(0, -420)], [], -eS, -eI⟩

/-- `2B(d) = (eS d + eI) / 420`. -/
def twoB (eS eI : ℤ) (d : ℝ) : ℝ := ((eS : ℝ) * d + eI) / 420

/-- Direct problem on an explicit segment; `sh = true` adds the two SHORT rows. -/
def sdirect (md : Mode) (m : ℕ) (sh : Bool) (lo hi : ℕ × ℕ) (hα hβ eS eI : ℤ) : Problem where
  md := md
  m := m
  lo := lo
  hi := hi
  hα := hα
  hβ := hβ
  base := if sh then [sqt eS eI, shortR m, shortH m] else [sqt eS eI]
  alts := [wholeDirect m 0, wholeDirect m 1, wholeDirect m 2]
  obj := ⟨ramp 420 m, ramp 420 m, ((m : ℤ) + 1) * eS, ((m : ℤ) + 1) * eI⟩

/-- Grid problem on an explicit segment. -/
def sgrid (md : Mode) (N m0 : ℕ) (lo hi : ℕ × ℕ) (hα hβ eS eI : ℤ) : Problem where
  md := md
  m := N
  lo := lo
  hi := hi
  hα := hα
  hβ := hβ
  base := [sqt eS eI]
  alts := [wholeGrid N m0 0, wholeGrid N m0 1, wholeGrid N m0 2]
  obj := ⟨(0, 420 * (N : ℤ)) :: ramp (420 * m0) (N - 1), (0, 420 * (N : ℤ)) :: ramp (420 * m0) (N - 1),
    (N : ℤ) * (m0 + 1) * eS, (N : ℤ) * (m0 + 1) * eI⟩

theorem sqt_holds {eS eI : ℤ} {d : ℝ} {L V : ℕ → ℝ} (h : twoB eS eI d ≤ L 0) :
    (sqt eS eI).holds d L V := by
  unfold twoB at h
  rw [div_le_iff₀ (by norm_num)] at h
  simp only [ERow.holds, sqt, lsum_cons, lsum_nil]
  push_cast
  linarith

/-- **Direct system on an explicit segment.** -/
theorem sdirect_sound {md : Mode} {m : ℕ} {sh : Bool} {lo hi : ℕ × ℕ} {hα hβ eS eI : ℤ}
    {cells : List Cell} (hok : checkProblem (sdirect md m sh lo hi hα hβ eS eI) cells = true)
    (hlo2 : 0 < lo.2) (hhi2 : 0 < hi.2)
    {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ} (hS : Sys md m d L V I R) (hI : I ≤ m) (hRI : R ≤ I)
    (hRm : R ≤ m - 1)
    (hlo : (lo.1 : ℝ) / lo.2 ≤ d) (hhi : d ≤ (hi.1 : ℝ) / hi.2)
    (hH : 60 * Hfun d ≤ (hα : ℝ) * d + hβ) (hqt : twoB eS eI d ≤ L 0)
    (hshort : sh = true → V 0 ≤ d - 1 / (2 * ((m : ℝ) + 1)) ∧ L 0 + V 0 ≤ 2 * d - 1 / ((m : ℝ) + 1))
    (hW : ∑ i ∈ Finset.range (m + 1), L i ≤ ((m : ℝ) + 1) * wholeB d (V 0)) :
    ∑ i ∈ Finset.range (m + 1), (L i + V i) ≤ ((m : ℝ) + 1) * twoB eS eI d := by
  have hmp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hbase : ∀ e ∈ (sdirect md m sh lo hi hα hβ eS eI).base, e.holds d L V := by
    intro e he
    have hq := sqt_holds (V := V) hqt
    cases sh with
    | false =>
      simp only [sdirect, Bool.false_eq_true, ite_false, List.mem_singleton] at he
      subst he; exact hq
    | true =>
      obtain ⟨h1, h2⟩ := hshort rfl
      simp only [sdirect, ite_true, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hq
      · simp only [ERow.holds, shortR, lsum_cons, lsum_nil]
        push_cast
        have e1 : 1 / (2 * ((m : ℝ) + 1)) * (2 * ((m : ℝ) + 1)) = 1 := by field_simp
        nlinarith
      · simp only [ERow.holds, shortH, lsum_cons, lsum_nil]
        push_cast
        have e1 : 1 / ((m : ℝ) + 1) * ((m : ℝ) + 1) = 1 := by field_simp
        nlinarith
  have halt : ∃ e ∈ (sdirect md m sh lo hi hα hβ eS eI).alts, e.holds d L V := by
    rcases whole_alt hmp.le hW with h | h | h
    · refine ⟨wholeDirect m 0, by simp [sdirect], ?_⟩
      simp only [ERow.holds, wholeDirect, lsum_ramp, lsum_nil]
      push_cast; linarith
    · refine ⟨wholeDirect m 1, by simp [sdirect], ?_⟩
      simp only [ERow.holds, wholeDirect, lsum_ramp, lsum_cons, lsum_nil]
      push_cast; linarith
    · refine ⟨wholeDirect m 2, by simp [sdirect], ?_⟩
      simp only [ERow.holds, wholeDirect, lsum_ramp, lsum_cons, lsum_nil]
      push_cast; linarith
  have h := checkProblem_sound (P := sdirect md m sh lo hi hα hβ eS eI) hok hlo2 hhi2 hS hI hRI
    hRm ⟨hlo, hhi⟩ hH hbase halt
  simp only [ERow.holds, sdirect, lsum_ramp] at h
  rw [Finset.sum_add_distrib]
  unfold twoB
  rw [mul_div_assoc', le_div_iff₀ (by norm_num)]
  push_cast at h
  linarith

/-- **Grid system on an explicit segment.** -/
theorem sgrid_sound {md : Mode} {N m0 : ℕ} {lo hi : ℕ × ℕ} {hα hβ eS eI : ℤ} {cells : List Cell}
    (hN : 1 ≤ N) (hok : checkProblem (sgrid md N m0 lo hi hα hβ eS eI) cells = true)
    (hlo2 : 0 < lo.2) (hhi2 : 0 < hi.2)
    {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ} (hS : Sys md N d L V I R) (hI : I ≤ N) (hRI : R ≤ I)
    (hRm : R ≤ N - 1)
    (hlo : (lo.1 : ℝ) / lo.2 ≤ d) (hhi : d ≤ (hi.1 : ℝ) / hi.2)
    (hH : 60 * Hfun d ≤ (hα : ℝ) * d + hβ) (hqt : twoB eS eI d ≤ L 0)
    (hW : (m0 : ℝ) * ∑ a ∈ Finset.range N, L (a + 1) ≤
      ((N : ℝ) * ((m0 : ℝ) + 1)) * wholeB d (V 0)) :
    (m0 : ℝ) * ∑ a ∈ Finset.range N, (L a + V a) + (N : ℝ) * (L 0 + V 0) ≤
      (N : ℝ) * ((m0 : ℝ) + 1) * twoB eS eI d := by
  have hK : (0 : ℝ) ≤ (N : ℝ) * ((m0 : ℝ) + 1) := by positivity
  have hbase : ∀ e ∈ (sgrid md N m0 lo hi hα hβ eS eI).base, e.holds d L V := by
    intro e he
    simp only [sgrid, List.mem_singleton] at he
    subst he; exact sqt_holds hqt
  have halt : ∃ e ∈ (sgrid md N m0 lo hi hα hβ eS eI).alts, e.holds d L V := by
    rcases whole_alt hK hW with h | h | h
    · refine ⟨wholeGrid N m0 0, by simp [sgrid], ?_⟩
      simp only [ERow.holds, wholeGrid, lsum_ramp1, lsum_nil]
      push_cast; linarith
    · refine ⟨wholeGrid N m0 1, by simp [sgrid], ?_⟩
      simp only [ERow.holds, wholeGrid, lsum_ramp1, lsum_cons, lsum_nil]
      push_cast; linarith
    · refine ⟨wholeGrid N m0 2, by simp [sgrid], ?_⟩
      simp only [ERow.holds, wholeGrid, lsum_ramp1, lsum_cons, lsum_nil]
      push_cast; linarith
  have h := checkProblem_sound (P := sgrid md N m0 lo hi hα hβ eS eI) hok hlo2 hhi2 hS hI hRI
    hRm ⟨hlo, hhi⟩ hH hbase halt
  simp only [ERow.holds, sgrid, lsum_ramp, lsum_cons] at h
  rw [Nat.sub_add_cancel hN] at h
  rw [Finset.sum_add_distrib]
  unfold twoB
  rw [mul_div_assoc', le_div_iff₀ (by norm_num)]
  push_cast at h
  linarith

/-- The arithmetic statement at kernel order `m + 1` on an explicit segment and budget line;
`sh = true`: the two SHORT rows are available. -/
def SArith (md : Mode) (m : ℕ) (sh : Bool) (lo hi : ℕ × ℕ) (hα hβ eS eI : ℤ) : Prop :=
  ∀ (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ), Sys md m d L V I R → I ≤ m → R ≤ I → R + 1 ≤ m →
    (lo.1 : ℝ) / lo.2 ≤ d → d ≤ (hi.1 : ℝ) / hi.2 →
    60 * Hfun d ≤ (hα : ℝ) * d + hβ → twoB eS eI d ≤ L 0 →
    (sh = true → V 0 ≤ d - 1 / (2 * ((m : ℝ) + 1)) ∧ L 0 + V 0 ≤ 2 * d - 1 / ((m : ℝ) + 1)) →
    ∑ i ∈ range (m + 1), L i ≤ ((m : ℝ) + 1) * wholeB d (V 0) →
    ∑ i ∈ range (m + 1), (L i + V i) ≤ ((m : ℝ) + 1) * twoB eS eI d

theorem sArith_of_direct {md : Mode} {m : ℕ} {sh : Bool} {lo hi : ℕ × ℕ} {hα hβ eS eI : ℤ}
    {cells : List Cell} (hlo2 : 0 < lo.2) (hhi2 : 0 < hi.2)
    (hok : checkProblem (sdirect md m sh lo hi hα hβ eS eI) cells = true) :
    SArith md m sh lo hi hα hβ eS eI := by
  intro d L V I R hS hI hRI hRm hlo hhi hH hqt hsh hW
  exact sdirect_sound hok hlo2 hhi2 hS hI hRI (by omega) hlo hhi hH hqt hsh hW

/-- A grid certificate gives the arithmetic statement (without SHORT) at every `m ≥ m0`. -/
theorem sArith_of_grid {md : Mode} {N m0 : ℕ} {lo hi : ℕ × ℕ} {hα hβ eS eI : ℤ} {cells : List Cell}
    (hN : 1 ≤ N) (hm0 : 1 ≤ m0) (hlo2 : 0 < lo.2) (hhi2 : 0 < hi.2)
    (hok : checkProblem (sgrid md N m0 lo hi hα hβ eS eI) cells = true) {m : ℕ} (hm : m0 ≤ m) :
    SArith md m false lo hi hα hβ eS eI := by
  intro d L V I R hS hI hRI hRm hlo hhi hH hqt _ hW
  have hmpos : 0 < m := by omega
  have hG := sys_grid (N := N) hS hmpos hN
  obtain ⟨h1, h2, h3⟩ := grid_supp (N := N) hI hRm hRI hmpos
  have g0 : gidx N m 0 = 0 := gidx_zero hN m
  have hWg := whole_grid (N := N) hS.L_nonneg hS.Lmon hN hm0 hm hW
  have hobj := sgrid_sound (L := fun a => L (gidx N m a)) (V := fun a => V (gidx N m a)) hN
    hok hlo2 hhi2 hG h1 h2 (h3 hN) hlo hhi hH
    (by show twoB eS eI d ≤ L (gidx N m 0); rw [g0]; exact hqt)
    (by show (m0 : ℝ) * ∑ a ∈ range N, L (gidx N m (a + 1)) ≤
          (N : ℝ) * ((m0 : ℝ) + 1) * wholeB d (V (gidx N m 0))
        rw [g0]; exact hWg)
  simp only [g0] at hobj
  exact direct_of_grid hS.Lmon hS.Vmon hN hm0 hm (by linarith [hS.V_nonneg 0]) hobj

end Shortcut.G44G45
