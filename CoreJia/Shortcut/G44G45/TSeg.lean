module
public import Shortcut.G44G45.Seg

@[expose] public section


/-!
# G44G45 shortcut: direct problems with (T)/(T0) alternatives on single supports

`TSpec` describes one row (T) (`t0 = false`) or (T0) (`t0 = true`) of `TRow.lean` in the
normalisation of the checker (`∑ lt L + ∑ vt V ≤ a d + b`):

* (T), `n` copies of `U` and one `Z`, `z > 0`: one of
  `z + n u + 2 L₀ ≤ 2 d`, `z + n u ≤ (n+1) d - 1`, `z + 2 n u + 2 L₀ ≤ (n+3) d - 1`;
* (T0), `n` copies of a safe `U`: `n u + 2 L₀ ≤ 2 d` or `n u ≤ n d - 1`.

A `TCell` pays one support `(I, R)` by one leaf for every choice of branches of its specs
(`prodAlts`). `checkProblemT` = the ordinary cells + `TCell`s + coverage of all supports.
The arithmetic statement `SArithT` has the extra hypothesis `TFacts`: every valid spec has a
true branch (proved for actual dense sources from `rowT`, `rowT0`).
-/

set_option autoImplicit false
noncomputable section
open Finset

namespace Shortcut.G44G45
open Leanify.UpperStab

structure TSpec where
  t0 : Bool
  n : ℕ
  uV : Bool
  ui : ℕ
  zV : Bool
  zi : ℕ

def tl (isV : Bool) (i : ℕ) (c : ℤ) : List (ℕ × ℤ) := if isV then [] else [(i, c)]
def tv (isV : Bool) (i : ℕ) (c : ℤ) : List (ℕ × ℤ) := if isV then [(i, c)] else []

def TSpec.rows (s : TSpec) : List ERow :=
  if s.t0 then
    [⟨tl s.uV s.ui s.n ++ [(0, 2)], tv s.uV s.ui s.n, 2, 0⟩,
     ⟨tl s.uV s.ui s.n, tv s.uV s.ui s.n, s.n, -1⟩]
  else
    [⟨tl s.zV s.zi 1 ++ tl s.uV s.ui s.n ++ [(0, 2)], tv s.zV s.zi 1 ++ tv s.uV s.ui s.n, 2, 0⟩,
     ⟨tl s.zV s.zi 1 ++ tl s.uV s.ui s.n, tv s.zV s.zi 1 ++ tv s.uV s.ui s.n, s.n + 1, -1⟩,
     ⟨tl s.zV s.zi 1 ++ tl s.uV s.ui (2 * s.n) ++ [(0, 2)],
      tv s.zV s.zi 1 ++ tv s.uV s.ui (2 * s.n), s.n + 3, -1⟩]

/-- Validity of a spec at the support `(I, R)` for kernel order `m + 1`. -/
def TSpec.ok (m I R : ℕ) (s : TSpec) : Bool :=
  decide (2 ≤ s.n) && decide (s.ui ≤ (if s.uV then R else I)) &&
    (if s.t0 then s.uV && decide (m ≤ s.n * s.ui)
     else (s.uV || s.zV) && decide (s.zi ≤ (if s.zV then R else I)) &&
       decide (m ≤ s.n * s.ui + s.zi))

/-- Every valid spec has a true branch. -/
def TFacts (m : ℕ) (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ) : Prop :=
  ∀ s : TSpec, s.ok m I R = true → ∃ e ∈ s.rows, e.holds d L V

/-- All choices of one row from each list. -/
def prodAlts : List (List ERow) → List (List ERow)
  | [] => [[]]
  | es :: ess => es.flatMap fun e => (prodAlts ess).map (e :: ·)

theorem prodAlts_holds {d : ℝ} {L V : ℕ → ℝ} :
    ∀ ess : List (List ERow), (∀ es ∈ ess, ∃ e ∈ es, e.holds d L V) →
      ∃ xs ∈ prodAlts ess, ∀ e ∈ xs, e.holds d L V := by
  intro ess
  induction ess with
  | nil => intro _; exact ⟨[], by simp [prodAlts], by simp⟩
  | cons es ess ih =>
    intro h
    obtain ⟨e, he, hh⟩ := h es (by simp)
    obtain ⟨xs, hxs, hall⟩ := ih (fun es' hes' => h es' (by simp [hes']))
    refine ⟨e :: xs, ?_, ?_⟩
    · simp only [prodAlts, List.mem_flatMap, List.mem_map]
      exact ⟨e, he, xs, hxs, rfl⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hh
      · exact hall x hx

def checkMultiT (P : Problem) (q : Rect) : List (List ERow) → List Leaf → Bool
  | [], [] => true
  | es :: ess, lf :: lfs => checkLeaf P (P.base ++ es) q lf && checkMultiT P q ess lfs
  | _, _ => false

theorem checkMultiT_sound {P : Problem} {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hS : Sys P.md P.m d L V I R) (hlod : 0 < P.lo.2) (hhid : 0 < P.hi.2) (hseg : P.inSeg d)
    (hH : 60 * Hfun d ≤ (P.hα : ℝ) * d + P.hβ) (hbase : ∀ e ∈ P.base, e.holds d L V)
    {q : Rect} (hin : inRect I R q = true)
    (hoL : idxOK P.m P.obj.lt = true) (hoV : idxOK P.m P.obj.vt = true) :
    ∀ (altss : List (List ERow)) (lfs : List Leaf), checkMultiT P q altss lfs = true →
      (∃ es ∈ altss, ∀ e ∈ es, e.holds d L V) → P.obj.holds d L V := by
  simp only [inRect, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨⟨⟨hI1, hI2⟩, hR1⟩, hR2⟩ := hin
  intro altss
  induction altss with
  | nil => rintro lfs _ ⟨es, he, _⟩; simp at he
  | cons es ess ih =>
    intro lfs hok hex
    cases lfs with
    | nil => simp [checkMultiT] at hok
    | cons lf lfs =>
      simp only [checkMultiT, Bool.and_eq_true] at hok
      obtain ⟨es', hes', hh⟩ := hex
      simp only [List.mem_cons] at hes'
      rcases hes' with rfl | hes'
      · refine checkLeaf_sound hS hlod hhid hseg hH (ext := P.base ++ es') ?_ hI1 hI2 hR1 hR2
          (idxOK_spec hoL) (idxOK_spec hoV) hok.1
        intro x hx
        simp only [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hbase x hx
        · exact hh x hx
      · exact ih lfs hok.2 ⟨es', hes', hh⟩

structure TCell where
  I : ℕ
  R : ℕ
  specs : List TSpec
  leaves : List Leaf

def checkTCell (P : Problem) (c : TCell) : Bool :=
  c.specs.all (TSpec.ok P.m c.I c.R) &&
    checkMultiT P ⟨c.I, c.I, c.R, c.R⟩ (prodAlts (c.specs.map TSpec.rows)) c.leaves

def hitT (I R : ℕ) (cells : List Cell) (tcs : List TCell) : Bool :=
  anyRect I R cells || tcs.any (fun c => c.I == I && c.R == R)

def coverRT (I : ℕ) (cells : List Cell) (tcs : List TCell) : ℕ → Bool
  | 0 => hitT I 0 cells tcs
  | R + 1 => hitT I (R + 1) cells tcs && coverRT I cells tcs R

def coverIT (m : ℕ) (cells : List Cell) (tcs : List TCell) : ℕ → Bool
  | 0 => coverRT 0 cells tcs 0
  | I + 1 => coverRT (I + 1) cells tcs (min (I + 1) (m - 1)) && coverIT m cells tcs I

def checkProblemT (P : Problem) (cells : List Cell) (tcs : List TCell) : Bool :=
  idxOK P.m P.obj.lt && idxOK P.m P.obj.vt && checkCells P cells && tcs.all (checkTCell P) &&
    coverIT P.m cells tcs P.m

theorem coverRT_spec {I : ℕ} {cells : List Cell} {tcs : List TCell} : ∀ K,
    coverRT I cells tcs K = true → ∀ R, R ≤ K → hitT I R cells tcs = true := by
  intro K
  induction K with
  | zero =>
    intro h R hR
    have : R = 0 := by omega
    subst this; exact h
  | succ K ih =>
    intro h R hR
    simp only [coverRT, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge R (K + 1) with hlt | hge
    · exact ih h.2 R (by omega)
    · have : R = K + 1 := by omega
      subst this; exact h.1

theorem coverIT_spec {m : ℕ} {cells : List Cell} {tcs : List TCell} : ∀ K,
    coverIT m cells tcs K = true →
    ∀ I R, I ≤ K → R ≤ I → R ≤ m - 1 → hitT I R cells tcs = true := by
  intro K
  induction K with
  | zero =>
    intro h I R hI hR _
    have h1 : I = 0 := by omega
    have h2 : R = 0 := by omega
    subst h1; subst h2
    exact h
  | succ K ih =>
    intro h I R hI hRI hRm
    simp only [coverIT, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge I (K + 1) with hlt | hge
    · exact ih h.2 I R (by omega) hRI hRm
    · have : I = K + 1 := by omega
      subst this
      exact coverRT_spec _ h.1 R (by omega)

/-- **Soundness** of `checkProblemT`. -/
theorem checkProblemT_sound {P : Problem} {cells : List Cell} {tcs : List TCell}
    (hok : checkProblemT P cells tcs = true) (hlod : 0 < P.lo.2) (hhid : 0 < P.hi.2)
    {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hS : Sys P.md P.m d L V I R) (hI : I ≤ P.m) (hRI : R ≤ I) (hRm : R ≤ P.m - 1)
    (hseg : P.inSeg d) (hH : 60 * Hfun d ≤ (P.hα : ℝ) * d + P.hβ)
    (hbase : ∀ e ∈ P.base, e.holds d L V) (halt : ∃ e ∈ P.alts, e.holds d L V)
    (hT : TFacts P.m d L V I R) :
    P.obj.holds d L V := by
  simp only [checkProblemT, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hoL, hoV⟩, hcells⟩, htcs⟩, hcov⟩ := hok
  have hhit := coverIT_spec P.m hcov I R hI hRI hRm
  simp only [hitT, Bool.or_eq_true] at hhit
  rcases hhit with hany | htc
  · obtain ⟨c, hc, hin⟩ := anyRect_spec hany
    exact checkCell_sound hS hlod hhid hseg hH hbase halt (idxOK_spec hoL) (idxOK_spec hoV)
      (checkCells_spec hcells c hc) hin
  · obtain ⟨c, hc, hcIR⟩ := List.any_eq_true.mp htc
    simp only [Bool.and_eq_true, beq_iff_eq] at hcIR
    obtain ⟨rfl, rfl⟩ := hcIR
    have hcok := List.all_eq_true.mp htcs c hc
    simp only [checkTCell, Bool.and_eq_true] at hcok
    obtain ⟨hspecs, hmulti⟩ := hcok
    refine checkMultiT_sound hS hlod hhid hseg hH hbase (q := ⟨c.I, c.I, c.R, c.R⟩)
      (by simp [inRect]) hoL hoV _ _ hmulti (prodAlts_holds _ ?_)
    intro es hes
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hes
    exact hT s (List.all_eq_true.mp hspecs s hs)

/-- The arithmetic statement with the (T) facts available. -/
def SArithT (md : Mode) (m : ℕ) (sh : Bool) (lo hi : ℕ × ℕ) (hα hβ eS eI : ℤ) : Prop :=
  ∀ (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ), Sys md m d L V I R → I ≤ m → R ≤ I → R + 1 ≤ m →
    (lo.1 : ℝ) / lo.2 ≤ d → d ≤ (hi.1 : ℝ) / hi.2 →
    60 * Hfun d ≤ (hα : ℝ) * d + hβ → twoB eS eI d ≤ L 0 →
    (sh = true → V 0 ≤ d - 1 / (2 * ((m : ℝ) + 1)) ∧ L 0 + V 0 ≤ 2 * d - 1 / ((m : ℝ) + 1)) →
    ∑ i ∈ range (m + 1), L i ≤ ((m : ℝ) + 1) * wholeB d (V 0) →
    TFacts m d L V I R →
    ∑ i ∈ range (m + 1), (L i + V i) ≤ ((m : ℝ) + 1) * twoB eS eI d

theorem sArithT_of_sArith {md : Mode} {m : ℕ} {sh : Bool} {lo hi : ℕ × ℕ} {hα hβ eS eI : ℤ}
    (h : SArith md m sh lo hi hα hβ eS eI) : SArithT md m sh lo hi hα hβ eS eI :=
  fun d L V I R hS hI hRI hRm hlo hhi hH hqt hsh hW _ =>
    h d L V I R hS hI hRI hRm hlo hhi hH hqt hsh hW

theorem sArithT_of_direct {md : Mode} {m : ℕ} {sh : Bool} {lo hi : ℕ × ℕ} {hα hβ eS eI : ℤ}
    {cells : List Cell} {tcs : List TCell} (hlo2 : 0 < lo.2) (hhi2 : 0 < hi.2)
    (hok : checkProblemT (sdirect md m sh lo hi hα hβ eS eI) cells tcs = true) :
    SArithT md m sh lo hi hα hβ eS eI := by
  intro d L V I R hS hI hRI hRm hlo hhi hH hqt hshort hW hT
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
  have h := checkProblemT_sound (P := sdirect md m sh lo hi hα hβ eS eI) hok hlo2 hhi2 hS hI hRI
    (show R ≤ m - 1 by omega) ⟨hlo, hhi⟩ hH hbase halt hT
  simp only [ERow.holds, sdirect, lsum_ramp] at h
  rw [Finset.sum_add_distrib]
  unfold twoB
  rw [mul_div_assoc', le_div_iff₀ (by norm_num)]
  push_cast at h
  linarith

end Shortcut.G44G45
