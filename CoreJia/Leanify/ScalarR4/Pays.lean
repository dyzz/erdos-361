module
public import Leanify.ScalarR4.RemBranch

@[expose] public section


/-!
# ScalarR4 · Pays: domains that pay a bound, and their covers

`Pays d B D`: every canonical source with least generator `a ≤ τ < d` and `(a, τ)` in the
domain `D` has `F(d) + T(d) ≤ B`.  Covers of a region by paying domains pay the region
(`cover_pays`).  Word certificates pay their polygons; a one-parameter receiver certificate
pays its `τ`-interval intersected with the generator conditions that discharge its source
premises (`tdom`, `tcert_pays`): `zp ≤ a` gives the zero prefix, and `a ∈ [pa, pb]` gives the
actual point.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set

namespace Leanify.ScalarR4
open Erdos361.W0Contract

def Pays (d B : ℚ) (D : List Aff) : Prop :=
  ∀ (M : Set ℝ) (τ a : ℝ), WCtx M τ a → a ≤ τ → τ < d → domHolds D a τ 0 →
    intervalMass M d + intervalMass (Jset M) d ≤ B

theorem cover_pays {d B : ℚ} {doms : List (List Aff)} (hp : ∀ D ∈ doms, Pays d B D)
    {T : CTree} {region : List Aff} (hT : T.ok doms region = true) : Pays d B region := by
  intro M τ a W haτ hτd hreg
  obtain ⟨D, hD, hDh⟩ := CTree.sound_mem _ region T hT hreg
  exact hp D hD M τ a W haτ hτd hDh

theorem pays_append {d B : ℚ} {l1 l2 : List (List Aff)} (h1 : ∀ D ∈ l1, Pays d B D)
    (h2 : ∀ D ∈ l2, Pays d B D) : ∀ D ∈ l1 ++ l2, Pays d B D := by
  intro D hD
  rcases List.mem_append.mp hD with h | h
  exacts [h1 D h, h2 D h]

theorem word_pays {d B : ℚ} {l : List WCert} (hok : ∀ c ∈ l, c.ok = true)
    (hdb : certsDB d B l = true) : ∀ D ∈ l.map WCert.dom, Pays d B D := by
  intro D hD M τ a W _ _ hDh
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hD
  have hs := WCert.sound W c (hok c hc) hDh
  simp only [certsDB, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdb
  obtain ⟨hd, hb⟩ := hdb c hc
  have hdR : ((c.d : ℚ) : ℝ) = (d : ℝ) := by rw [hd]
  rw [hdR] at hs
  exact hs.trans (by exact_mod_cast hb)

/-- The domain of a one-parameter certificate used as a box. -/
def tdom (c : PCert) (useA : Bool) : List Aff :=
  c.dom ++ (match c.zp with | some v => [Aff.A - v] | none => []) ++
    (if useA then (match c.pres with | some p => [Aff.A - p.1, p.2 - Aff.A] | none => []) else [])

/-- One-parameter certificates: cut `d`, bound `≤ B`, no last source, `y`-free, no zero
intervals, and an actual-point premise only when it is the generator itself. -/
def tcertDB (d B : ℚ) (useA : Bool) (c : PCert) : Bool :=
  c.d == d && decide (c.bound ≤ B) && !c.last && c.density == 0 &&
    c.dom.all (fun g => g.cy == 0) && c.zints.isEmpty && (c.pres.isNone || useA) &&
    (match c.zp with | none => true | some v => v.cy == 0) &&
    (match c.pres with | none => true | some p => p.1.cy == 0 && p.2.cy == 0) &&
    !c.win && c.third == 0

theorem domHolds_append_iff {l1 l2 : List Aff} {a t y : ℝ} :
    domHolds (l1 ++ l2) a t y ↔ domHolds l1 a t y ∧ domHolds l2 a t y := by
  constructor
  · intro h; exact ⟨fun g hg => h g (List.mem_append_left _ hg), fun g hg => h g (List.mem_append_right _ hg)⟩
  · rintro ⟨h1, h2⟩ g hg
    rcases List.mem_append.mp hg with h | h
    exacts [h1 g h, h2 g h]

theorem tcert_pays {d B : ℚ} (c : PCert) (useA : Bool) (hok : c.ok = true)
    (hdb : tcertDB d B useA c = true) : Pays d B (tdom c useA) := by
  intro M τ a W haτ hτd hD
  simp only [tcertDB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true, Bool.or_eq_true] at hdb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hb⟩, hl⟩, hden⟩, hcy⟩, hzi⟩, hpr⟩, hzc⟩, hpc⟩, hwin⟩, hth⟩ := hdb
  unfold tdom at hD
  rw [domHolds_append_iff, domHolds_append_iff] at hD
  obtain ⟨⟨hD1, hD2⟩, hD3⟩ := hD
  have hcy' : ∀ g ∈ c.dom, g.cy = 0 := fun g hg => by have := hcy g hg; simpa using this
  have hzpF : ∀ v, c.zp = some v → ivm M 0 (v.ev a τ τ) = 0 := by
    intro v hv
    rw [hv] at hD2 hzc
    have hcy0 : v.cy = 0 := by simpa using hzc
    have h := hD2 _ (List.mem_singleton_self _)
    simp only [Aff.ev_sub, Aff.ev_A] at h
    rw [ev_cy0 hcy0 a τ τ 0]
    apply le_antisymm _ (ivm_nonneg _ _ _)
    have := W.F_small (x := a) le_rfl
    unfold intervalMass at this
    exact (ivm_mono_int _ le_rfl (by linarith)).trans this.le
  have hpresF : ∀ p, c.pres = some p → ∃ x ∈ M, p.1.ev a τ τ ≤ x ∧ x ≤ p.2.ev a τ τ := by
    intro p hp
    rcases hpr with hn | hu
    · rw [hp] at hn; cases hn
    rw [hu, hp] at hD3
    simp only [↓reduceIte] at hD3
    have h1 := hD3 (Aff.A - p.1) (by simp)
    have h2 := hD3 (p.2 - Aff.A) (by simp)
    simp only [Aff.ev_sub, Aff.ev_A] at h1 h2
    rw [hp] at hpc
    simp only [Bool.and_eq_true, beq_iff_eq] at hpc
    rw [ev_cy0 hpc.1 a τ τ 0, ev_cy0 hpc.2 a τ τ 0]
    exact ⟨a, W.amem, by linarith, by linarith⟩
  have hF : PFacts M τ a τ c :=
    { W := W, ymem := W.C.τmem, ay := haτ
      ylast := fun h => by rw [hl] at h; cases h
      sparse := fun h => by rw [hden] at h; cases h
      dense := fun h => by rw [hden] at h; cases h
      zpF := hzpF
      zintF := fun q hq => by rw [List.isEmpty_iff.mp hzi] at hq; cases hq
      presF := hpresF
      denseS := fun h => by rw [hden] at h; cases h
      winF := fun h => by rw [h] at hwin; cases hwin
      thirdF := fun h => by omega }
  have hs := PCert.sound c hok hF (domHolds_y hcy' hD1)
  have hdR : ((c.d : ℚ) : ℝ) = (d : ℝ) := by rw [hd]
  rw [hdR] at hs
  exact hs.trans (by exact_mod_cast hb)

/-- Domains of a mixed cover: word polygons, one-parameter boxes (without / with the
generator as actual point), and extra paying domains. -/
def mixDoms (ws : List WCert) (t0 t1 : List PCert) (ext : List (List Aff)) : List (List Aff) :=
  ws.map WCert.dom ++ t0.map (tdom · false) ++ t1.map (tdom · true) ++ ext

theorem tcerts_pays {d B : ℚ} {l : List PCert} (useA : Bool) (hok : ∀ c ∈ l, c.ok = true)
    (hdb : l.all (tcertDB d B useA) = true) : ∀ D ∈ l.map (tdom · useA), Pays d B D := by
  intro D hD
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hD
  exact tcert_pays c useA (hok c hc) (List.all_eq_true.mp hdb c hc)

theorem mix_pays {d B : ℚ} {ws : List WCert} {t0 t1 : List PCert} {ext : List (List Aff)}
    (hw : ∀ c ∈ ws, c.ok = true) (hwdb : certsDB d B ws = true)
    (h0 : ∀ c ∈ t0, c.ok = true) (h0db : t0.all (tcertDB d B false) = true)
    (h1 : ∀ c ∈ t1, c.ok = true) (h1db : t1.all (tcertDB d B true) = true)
    (hext : ∀ D ∈ ext, Pays d B D)
    {T : CTree} {region : List Aff} (hT : T.ok (mixDoms ws t0 t1 ext) region = true) :
    Pays d B region :=
  cover_pays (pays_append (pays_append (pays_append (word_pays hw hwdb)
    (tcerts_pays false h0 h0db)) (tcerts_pays true h1 h1db)) hext) hT


end Leanify.ScalarR4
