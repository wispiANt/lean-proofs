-- `LeafCol33`: the open fields of `LeafRowCases`'s `Col33`.
module

public import Fusible.LeafRowCases
public import Fusible.LeafHeadLagGeo

@[expose] public section

/-! **The Col33 fields.**

* **Entry lag bound** (field `lag`). `LeafHeadLagGeo` proved it at `Y = v` only. Its one
  input there was "no stage-b point in `(a, Y_*]`", where `Y_* = (α+Z)/2` for the entry lemma's witness Z
  (`entry_core`). `col_lag` takes exactly that (`NoRise`) for any frame, and carries the entry lemma's bound
  through `lower_base` (γ → b) and `lag_iff_of_no_witness` (α → a). `noRise_of_vN`: since
  `Y_* ≤ Z_run v` holds for every frame (`star_le_Zv`) and `(v, Z_run v]` holds no infinite point,
  `NoRise` holds whenever the frame's first point N lies above v. So `lag` is proved for every
  frame with `v < N`.
* **The e = 1 margins with one run empty**. `unit1_runB`, `unit1_runA`: `Unit1`
  holds exactly when the empty run's own margin is strict or its core is eligible.
* **No runs at e = 1**: `col33_no_runs_empty` — `Col33` has no element when both runs
  are empty, `e = 1` and `D > h(v)+n`: `Unit1` asks `k+2 ≤ M` with `k = M−1`. The argument funds
  this unit by the lowering γ → β, or by a limit departure on the way to `Y_* < y`.
  `Col33.steps` fixes the entry at the stage point with `q1 = M, c1 = 0`, so it cannot count it.
* **Corrected type** `Col33E`: `Col33` with a general entry (x ≤ v on a grid at most M, its
  chain, and a walk `lower` from the entry to the stage point at precision `q1 ≥ M` with `c1`
  departures, as `PlanSteps` already allows). This replaces the stage-point fields
  `R0v`/`R0g` (the stage point itself need not be the entry), lets the lowering pay the
  no-run unit (`Unit1E`), and keeps the floors relative to `q1`.
  `toE : Col33 → Col33E`; `stepRows_of_rowCasesE : RowCasesE → StepRows`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo
open S3Project (Projection Lag First)
noncomputable section

/-! ## 1. The entry lag bound on every frame -/

section Lag
variable {P v X V r : ℚ} {n D l H : ℕ}

/-- **No lag rise** (at fixed lag): for every entry-lemma witness (γ, Z, s₀) at the
frame's cores, no stage-b point lies in `(a, Y_*]`, i.e. the frame's first point N is above
`Y_* = (α+Z)/2`. This is the one input `LeafHeadLagGeo` used at `Y = v`. -/
def NoRise {k : ℕ} (fr : Frame P v X V H k) : Prop :=
  ∀ (γ : OmegaBase) (Zw : ℚ) (s0 : ℕ), fr.cB.stage ≤ γ.val → γ.val ≤ fr.cA.stage →
    Projection γ fr.cA.stage s0 Zw → Zw ≤ fr.B → (fr.cA.stage + Zw) / 2 < fr.N

/-- **The entry lemma's lag bound on the frame** (`frame_lag` generalised off `Y = v`). -/
theorem col_lag (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) (nr : NoRise fr) :
    fr.s ≤ fr.cB.p + (if 0 < fr.cB.i then 1 else 0) ∧
      fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1 := by
  obtain ⟨-, -, Av, Bv⟩ := Leaf_headrow.frame_le data hk fr
  have BP : fr.B ≤ P := Bv.trans data.cut
  obtain ⟨ba, αB⟩ := Leaf_headrow.core_order data hk fr
  have gB : EnxLimit.Grid fr.B k := by
    rcases fr.sides with ⟨-, hB⟩ | ⟨-, hB⟩ <;> rw [hB] <;> exact (roof_spec _ k).1
  obtain ⟨γ, Zw, s0, βγ, γα, pr0, ZB, -, sle, sm⟩ :=
    Leaf_entrywitness.entry_core data.ih fr.cA fr.cB fr.order αB BP gB
  have lt := nr γ Zw s0 βγ γα pr0 ZB
  have none : ∀ y, fr.cA.core < y → y ≤ (fr.cA.stage + Zw) / 2 →
      ¬ OrderedOmegaDerivative (baseOf fr.cB) y := fun y ay yY w => by
    have := fr.proj.2.1.2.2 y ay w
    linarith
  have aα := Leaf_headrow.core_le_stage fr.cA
  have αZ : fr.cA.stage < Zw := pr0.2.1.1
  have αP : fr.cA.stage + 1 ≤ P := by
    linarith [Leaf_headwalk.lam_nonneg fr, data.cut]
  have bγ : (baseOf fr.cB).val ≤ γ.val := (Leaf_headrow.core_le_stage fr.cB).trans βγ
  have form : Zw - fr.cA.stage = (γ.val + 1 - T^[s0] fr.cA.stage) / 2 ^ s0 := pr0.2.2.2.2.1
  have lagα : Lag (baseOf fr.cB) fr.cA.stage s0 :=
    lower_base data.ih (baseOf fr.cB) γ bγ s0 (Leaf_headrow.stage_fus fr.cA) γα αP pr0.1
      fun y ay yy => none y (aα.trans_lt ay) (by
        rw [pow_succ, ← div_div, ← form] at yy; linarith)
  have lagA : Lag (baseOf fr.cB) fr.cA.stage fr.s := by
    rcases aα.lt_or_eq with lt | eq
    · exact (Leaf_largerwitness.lag_iff_of_no_witness data.ih (baseOf fr.cB) fr.s
        fr.cA.limit.1 ba lt (by linarith) fun y ay yα => none y ay (by linarith)).mp fr.proj.1
    · rw [← eq]; exact fr.proj.1
  have ss := S3Project.Lag.unique lagA lagα
  rw [ss]
  exact ⟨sle, sm⟩

/-- **No lag rise when the first point is above v**: every frame has
`Y_* ≤ Z_run v` (`star_le_Zv`), and `(v, Z_run v]` holds no infinite point, so a stage-b point
`N > v` lies above `Y_*`. -/
theorem noRise_of_vN (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) (vN : v < fr.N) : NoRise fr := by
  intro γ Zw s0 βγ γα pr0 ZB
  have kl : k0 v n D ≤ k ∧ k ≤ l := by
    refine ⟨hk.ge, ?_⟩
    have := data.start; rw [hk]; unfold k0; omega
  obtain ⟨e, e1, ce⟩ := carry_val data kl.1 kl.2
  have he : ((e : ℤ) : ℚ) = carry v X V r n H k := by rw [ce]; norm_cast
  have e01 : (e : ℤ) = 0 ∨ (e : ℤ) = 1 := by omega
  have star := Leaf_headrow.star_le_Zv data hk fr he e01 ZB
  rw [Leaf_headlevel.Z_two] at star
  by_contra h
  push Not at h
  exact no_infinite_run data.fv vN (h.trans star) fr.proj.2.1.2.1.infinite

/-- **The lag field for every frame with `v < N`**. -/
theorem col_lag_of_vN (data : Integration.Local P v X V r n D l H) {k : ℕ}
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (vN : v < fr.N) :
    fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1 :=
  (col_lag data hk fr (noRise_of_vN data hk fr vN)).2

end Lag

/-! ## 2. The e = 1 margins with an empty run -/

section Unit
variable {P v X V : ℚ} {H k : ℕ}

/-- **Larger run empty, smaller nonempty**: `Unit1` holds when a's own margin is
strict (`m_A < M`, A not a translate) or a is eligible. The smaller margin and the time row
follow from the lag bound and `j_B ≥ 1`. -/
theorem unit1_runB (fr : Frame P v X V H k) {n D : ℕ} (hk : k = k0 v n D)
    (lag : fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1) (ja : fr.cA.j = 0) (jb : 0 < fr.cB.j)
    (mate : S3Core.clock k fr.cA.p fr.cA.i < M v n ∨ S3Core.Eligible fr.cA.core) :
    Unit1 fr n D := by
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  unfold Unit1
  refine ⟨?_, fun _ => by omega⟩
  rcases mate with m | el
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, el⟩)

/-- **Smaller run empty, larger nonempty**: `Unit1` holds when b's margin is
strict (`s + m_B < M`) or b is eligible. -/
theorem unit1_runA (fr : Frame P v X V H k) {n D : ℕ} (hk : k = k0 v n D)
    (ja : 0 < fr.cA.j) (jb : fr.cB.j = 0)
    (mate : fr.s + S3Core.clock k fr.cB.p fr.cB.i < M v n ∨ S3Core.Eligible fr.cB.core) :
    Unit1 fr n D := by
  have cA := clock_le k fr.cA.p fr.cA.i
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  unfold Unit1
  refine ⟨?_, fun _ => by omega⟩
  rcases mate with m | el
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inr ⟨by omega, el⟩)

/-- **The one-run margins are exactly the mate condition**: with one run empty, `Unit1` forces
the empty side's margin strict or the eligible exception on that side. -/
theorem mate_of_unit1B (fr : Frame P v X V H k) {n D : ℕ} (ja : fr.cA.j = 0)
    (u : Unit1 fr n D) :
    S3Core.clock k fr.cA.p fr.cA.i < M v n ∨ S3Core.Eligible fr.cA.core := by
  unfold Unit1 at u
  rcases u.1 with ⟨m1, -⟩ | ⟨-, el⟩ | ⟨m1, -⟩
  · exact Or.inl (by omega)
  · exact Or.inr el
  · exact Or.inl (by omega)

/-- **MISMATCH: no runs at e = 1 past the edge**. With both runs empty and
`D > h(v)+n` (so `k = M−1`), `Unit1` asks `k + 2 ≤ M`, which is false. -/
theorem unit1_no_runs_false (fr : Frame P v X V H k) {n D : ℕ} (hk : k = k0 v n D)
    (ja : fr.cA.j = 0) (jb : fr.cB.j = 0) (hD : hmax v + n < D) : ¬ Unit1 fr n D := by
  intro u
  have t := u.2 hD
  have kD : k + 1 = M v n := by rw [hk]; unfold k0 M; omega
  omega

/-- **`Col33` is empty on the no-run carry frames at e = 1** (table row "Carry with
Y < v"). -/
theorem col33_no_runs_empty (fr : Frame P v X V H k) {n D : ℕ} (hk : k = k0 v n D)
    (ja : fr.cA.j = 0) (jb : fr.cB.j = 0) (hD : hmax v + n < D) :
    IsEmpty (Col33 fr n D 1) := by
  refine ⟨fun c => ?_⟩
  rcases c.eCase with h | ⟨-, ⟨a, -⟩ | u⟩
  · omega
  · omega
  · exact unit1_no_runs_false fr hk ja jb hD u

end Unit

/-! ## 3. The corrected type: a general entry, and the rows -/

section Fix
variable {P v X V : ℚ} {H k : ℕ}

/-- **The e = 1 margins with an entry credit**: `Unit1` with the entry
precision `q1` in place of M, and the time row paid by `q1 + c1` (the lowering's departures). -/
def Unit1E (fr : Frame P v X V H k) (n D q1 c1 : ℕ) : Prop :=
  ((S3Core.clock k fr.cA.p fr.cA.i + 1 ≤ q1 + fr.cA.j ∧
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ q1 + fr.cB.j) ∨
    (fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ q1 + fr.cB.j ∧
      S3Core.Eligible fr.cA.core) ∨
    (S3Core.clock k fr.cA.p fr.cA.i + 1 ≤ q1 + fr.cA.j ∧ S3Core.Eligible fr.cB.core)) ∧
  (hmax v + n < D → M v n + 1 ≤ q1 + c1 + fr.cA.j + fr.cB.j)

theorem unit1E_of_unit1 (fr : Frame P v X V H k) {n D : ℕ} (hk : k = k0 v n D) (c1 : ℕ)
    (u : Unit1 fr n D) : Unit1E fr n D (M v n) c1 := by
  unfold Unit1 at u
  obtain ⟨mg, tm⟩ := u
  have kD : hmax v + n < D → k + 1 = M v n := by intro h; rw [hk]; unfold k0 M; omega
  exact ⟨mg, fun h => by have := tm h; have := kD h; omega⟩

/-- **No runs, funded by the lowering**: one departure of the entry walk, or one
place of entry precision above M, pays the time row the argument asks at `e = 1`. -/
theorem unit1E_no_runs (fr : Frame P v X V H k) {n D q1 c1 : ℕ}
    (credit : M v n + 1 ≤ q1 + c1)
    (mg : (S3Core.clock k fr.cA.p fr.cA.i + 1 ≤ q1 + fr.cA.j ∧
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ q1 + fr.cB.j) ∨
    (fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ q1 + fr.cB.j ∧
      S3Core.Eligible fr.cA.core) ∨
    (S3Core.clock k fr.cA.p fr.cA.i + 1 ≤ q1 + fr.cA.j ∧ S3Core.Eligible fr.cB.core)) :
    Unit1E fr n D q1 c1 :=
  ⟨mg, fun _ => by omega⟩

/-- **The rows by counting, with an entry credit**. -/
theorem rows_countE (fr : Frame P v X V H k) {n D : ℕ} {e : ℤ} {K q1 c1 : ℕ}
    (hk : k = k0 v n D) (hq : M v n ≤ q1) (hK : q1 + fr.cA.j + fr.cB.j ≤ K)
    (lag : fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1)
    (he : e ≤ 0 ∨ (e = 1 ∧ Unit1E fr n D q1 c1)) :
    Rows fr n D e K ((c1 + fr.cB.j + fr.cA.j : ℕ) : ℤ) := by
  have cA := clock_le k fr.cA.p fr.cA.i
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  have kD : hmax v + n < D → k + 1 = M v n := by
    intro h; rw [hk]; unfold k0 M; omega
  unfold Rows
  push_cast
  rcases he with he | ⟨rfl, u⟩
  · refine ⟨Or.inl ⟨by omega, by omega⟩, fun _ => by omega,
      fun _ => ⟨fun _ => by omega, fun h => by omega⟩⟩
  · obtain ⟨mg, tm⟩ := u
    refine ⟨?_, fun _ => by omega, fun h => ⟨fun h1 => by omega, fun _ => ?_⟩⟩
    · rcases mg with ⟨m1, m2⟩ | ⟨m2, el⟩ | ⟨m1, el⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, el⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, el⟩)
    · have := tm h; have := kD h; omega

/-- **The initial-column data, corrected**. As `Col33`, but the
entry is any grid visit target `x ≤ v` (grid at most M) with its chain and a walk `lower` to the
stage point R0 = (α, β) at precision `q1 ≥ M` with `c1` departures ("first lower γ to
β"). The step floors are relative to `q1`; the `e = 1` case is `Unit1E`. -/
structure Col33E (fr : Frame P v X V H k) (n D : ℕ) (e : ℤ) where
  x : ℚ
  g : ℕ
  E : VFrame
  p0 : ℕ
  d0 : ℕ
  fx : IsFusible x
  x1 : 1 ≤ x
  xv : x ≤ v
  gx : EnxLimit.Grid x g
  gM : g ≤ M v n
  chain : Chain x (M v n) E.Y p0 d0
  R0 : VFrame
  R0a : R0.a = Splits.sj fr.cA.core fr.cA.j
  R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j
  q1 : ℕ
  c1 : ℕ
  lower : JWalk v n E p0 d0 R0 q1 c1
  hq1 : M v n ≤ q1
  G : ℕ → VFrame
  hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage
  hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i
  rS : ℕ → ℕ
  rA : ℕ → ℕ
  sStep : ∀ i < fr.cB.j, (OneS fr G i → ¬ IsSucc (G (i + 1)).Y) ∧
    (¬ OneS fr G i → (∃ c, Reach v n (G i).Y (rS i) c) ∧ q1 + (fr.cB.j - i) ≤ rS i)
  aStep : ∀ i < fr.cA.j, ¬ OneA fr i →
    (∃ c, Reach v n (yA fr i) (rA i) c) ∧ q1 + fr.cB.j + (fr.cA.j - i) ≤ rA i
  lag : fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1
  eCase : e ≤ 0 ∨ (e = 1 ∧ Unit1E fr n D q1 c1)

/-- The plan of the corrected data. -/
def Col33E.steps {n D : ℕ} {e : ℤ} {fr : Frame P v X V H k} (c : Col33E fr n D e) :
    PlanSteps fr n :=
  { x := c.x, g := c.g, E := c.E, p0 := c.p0, d0 := c.d0, fx := c.fx, x1 := c.x1,
    xv := c.xv, gx := c.gx, gM := c.gM, chain := c.chain, iA := fr.cA.j, iB := fr.cB.j,
    hiA := le_rfl, hiB := le_rfl, side := Or.inl rfl, R0 := c.R0, R0a := c.R0a,
    R0b := c.R0b, q1 := c.q1, c1 := c.c1, lower := c.lower, G := c.G, hGa := c.hGa,
    hGb := c.hGb, rS := c.rS, rA := c.rA,
    sAlt := fun i hi => by
      classical
      by_cases h : OneS fr c.G i
      · exact Or.inl h
      · exact Or.inr ((c.sStep i hi).2 h).1,
    aAlt := fun i hi => by
      classical
      by_cases h : OneA fr i
      · exact Or.inl h
      · exact Or.inr (c.aStep i hi h).1 }

/-- **The corrected data meets the rows**. -/
theorem col33E_rows {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (c : Col33E fr n D e) :
    Rows fr n D e c.steps.prec ((c.steps.c1 + c.steps.iB + c.steps.iA : ℕ) : ℤ) := by
  have pr : c.q1 + c.steps.iB + c.steps.iA ≤ c.steps.prec := by
    refine prec_units data hk fr c.steps (Q := c.q1) le_rfl
      (fun i hi => ⟨fun one => ?_, fun h => ?_⟩) (fun i hi h => (c.aStep i hi h).2)
    · exact gainS_pos c.steps hi one ((c.sStep i hi).1 one)
    · exact ((c.sStep i hi).2 h).2
  have e1 : c.steps.iB = fr.cB.j := rfl
  have e2 : c.steps.iA = fr.cA.j := rfl
  exact rows_countE fr hk (K := c.steps.prec) (c1 := c.c1) c.hq1 (by omega) c.lag c.eCase

/-- `Col33` is the corrected data with the entry at the stage point (`grid_entry`). -/
def toE {n D : ℕ} {e : ℤ} {fr : Frame P v X V H k} (hk : k = k0 v n D)
    (c : Col33 fr n D e) : Col33E fr n D e :=
  have ge := grid_entry (v := v) (n := n) c.R0
  { x := c.R0.Y, g := M v n, E := c.R0, p0 := M v n, d0 := 0, fx := ge.1, x1 := ge.2.1,
    xv := c.R0v, gx := c.R0g, gM := le_rfl, chain := ge.2.2.1, R0 := c.R0, R0a := c.R0a,
    R0b := c.R0b, q1 := M v n, c1 := 0, lower := ge.2.2.2, hq1 := le_rfl, G := c.G,
    hGa := c.hGa, hGb := c.hGb, rS := c.rS, rA := c.rA, sStep := c.sStep, aStep := c.aStep,
    lag := c.lag,
    eCase := by
      rcases c.eCase with h | ⟨h1, ⟨ja, jb⟩ | u⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, unit1E_of_unit1 fr hk 0 (unit1_of_runs fr hk c.lag ja jb)⟩
      · exact Or.inr ⟨h1, unit1E_of_unit1 fr hk 0 u⟩ }

end Fix

/-- **Named input `RowCasesE`**: `RowCases` with the corrected column data. -/
def RowCasesE : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
    Nonempty (Col33E fr n D e) ∨
      ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)

/-- `RowCases` gives `RowCasesE` (the corrected input is weaker). -/
theorem rowCasesE_of_rowCases (h : RowCases) : RowCasesE := by
  intro P v X V r n D l H data k hk fr e he hY
  rcases h data hk fr e he hY with hc | other
  · obtain ⟨c⟩ := hc
    exact Or.inl ⟨toE hk c⟩
  · exact Or.inr other

/-- **`RowCasesE` gives `StepRows`.** -/
theorem stepRows_of_rowCasesE (h : RowCasesE) : StepRows := by
  intro P v X V r n D l H data k hk fr e he hY
  rcases h data hk fr e he hY with hc | other
  · obtain ⟨c⟩ := hc
    exact ⟨c.steps, col33E_rows data hk fr c⟩
  · exact other

/-- **`RowCasesE` gives `PlanRowsK`.** -/
theorem planRowsK_of_rowCasesE (h : RowCasesE) : PlanRowsK :=
  planRowsK_of_stepRows (stepRows_of_rowCasesE h)

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.col_lag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.noRise_of_vN
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.col_lag_of_vN
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.unit1_runB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.unit1_runA
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.mate_of_unit1B
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.unit1_no_runs_false
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.col33_no_runs_empty
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.unit1E_of_unit1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.unit1E_no_runs
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.rows_countE
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.col33E_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.rowCasesE_of_rowCases
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.stepRows_of_rowCasesE
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33.planRowsK_of_rowCasesE
