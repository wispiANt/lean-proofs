module

public import Fusible.LeafExitHead
public import Fusible.LeafHeadLagGeo
public import Fusible.LeafWalkJump
public import Fusible.LeafPlanRowsJ
public import Fusible.LeafPlanRowsK
public import Fusible.LeafStepRows
public import Fusible.LeafRowCases
public import Fusible.LeafRemovalCount
public import Fusible.LeafRemovalShape
public import Fusible.LeafChangedWitness
public import Fusible.LeafReverse
public import Fusible.LeafCol33
public import Fusible.LeafRectRemoval
public import Fusible.LeafCol33E
public import Fusible.LeafEntry
public import Fusible.LeafLegCross
public import Fusible.LeafResetReach
public import Fusible.LeafTopLag
public import Fusible.LeafUnit1T

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaves14
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
noncomputable section

/-! ## Col33T's fields from the leaves

`Col33Q` is `LeafCol33E`'s `Col33T` with each field that a leaf proved taken out:
* field 4 (ResetReach: `rS`, `sStep`, `rA`, `aStep`, `rS1`, `s1Step`): `LeafResetReach`'s `col33T_of_C`, no input;
* field 1' (order 1) when `β ≤ a`: `order1_of_larger` (`LeafCol33E`'s `mate_frames`, `leg1_of_larger`, `LeafResetReach`'s
  `leg1_exists`), no input. On a crossing `β > a` order 1 stays as data (`Order1`); `order1_of_legx` builds it here using `LeafLegCross`’s `legx_reach`;
* field 5 (`eCase`): `LeafUnit1T`'s MISMATCH. The binder asks `LeafUnit1T`'s corrected `Unit1Geo` at the joined visit
  (RowCasesG route), on the Col33T that `LeafResetReach` builds;
* field 1 (entry, chain, lowering): `LeafEntry`'s `Field1`, which `LeafEntry`'s `field1_of_lowering` fills from a `Lowering`;
* field 3 (`topLag`, only when `N ≤ v`): kept; `topLag_of_lowerLag` applies `LeafTopLag`’s `col33T_topLag`. -/

section Q
variable {P v X V : ℚ} {H k : ℕ}

/-- Order 1's data (Col33T field 1': `i1`, `Hm`, `P1`, `leg1`, `o1`), verbatim from `Col33T`. -/
structure Order1 (fr : Frame P v X V H k) (n : ℕ) where
  i1 : ℕ
  hi1 : i1 ≤ fr.cB.j
  Hm : ℕ → VFrame
  hHa : ∀ i ≤ i1, (Hm i).a = fr.cA.core
  hHb : ∀ i ≤ i1, (Hm i).b.val = Splits.sj fr.cB.core i
  P1 : ℕ
  leg1 : ∃ c, Reach v n (Hm i1).Y P1 c
  o1 : M v n + (fr.cB.j - i1) ≤ P1

/-- **Col33T without the proved fields** (fields 1, order-2 frames, 3, and order 1 unless `β ≤ a`). -/
structure Col33Q (fr : Frame P v X V H k) (n : ℕ) where
  f1 : Leaf_entry.Field1 fr n                                              -- field 1,
  G : ℕ → VFrame
  hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage
  hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i
  topLag : fr.N ≤ v → (G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ f1.q1   -- field 3,
  ord : PSum (Order1 fr n) (f1.R0.b.val ≤ fr.cA.core)                    -- field 1',

/-- **Order 1 when `β ≤ a`, proved**: the mate frames
`(a, S^i b)` (`mate_frames`), the larger leg at mate β (`leg1_exists`: its resets are `LeafResetReach`'s), and
`leg1_of_larger` give `i1 = j_B`, `P1 ≥ q1 ≥ M`. -/
def order1_of_larger {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (f1 : Leaf_entry.Field1 fr n)
    (cross : f1.R0.b.val ≤ fr.cA.core) : Order1 fr n :=
  have crossB : Splits.sj fr.cB.core fr.cB.j ≤ fr.cA.core := by rw [← f1.R0b]; exact cross
  have hm := mate_frames data hk fr le_rfl crossB
  let lg : Leg1 fr n f1.R0 f1.q1 := Classical.choice
    (Leaf_resetreach.leg1_exists data fr f1.R0a cross (Leaf_entry.field1_reach data.fv f1))
  have hP := leg1_of_larger data fr f1.fx f1.x1 f1.xv f1.gx f1.gM f1.chain f1.lower f1.R0a f1.R0b lg
    (Hm := Classical.choose hm) ((Classical.choose_spec hm).2 _ le_rfl).1
    ((Classical.choose_spec hm).2 _ le_rfl).2
  { i1 := fr.cB.j
    hi1 := le_rfl
    Hm := Classical.choose hm
    hHa := fun i hi => ((Classical.choose_spec hm).2 i hi).1
    hHb := fun i hi => ((Classical.choose_spec hm).2 i hi).2
    P1 := Classical.choose hP
    leg1 := (Classical.choose_spec hP).2
    o1 := by
      have h1 := (Classical.choose_spec hP).1
      have h2 := f1.hq1
      omega }

/-- **Order 1 on a crossing `a < β`** from `LeafLegCross`: `i1 = 0`, the frame
itself at `P1 ≥ q1 + j_B`, under `LeafLegCross`'s `LegX` (the crossed legs' resets). -/
def order1_of_legx {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) (f1 : Leaf_entry.Field1 fr n) (cross : fr.cA.core < f1.R0.b.val)
    (lg : Leaf_legcross.LegX fr n f1.q1) : Order1 fr n :=
  have h := Leaf_legcross.legx_reach data fr f1.fx f1.x1 f1.xv f1.gx f1.gM f1.chain f1.lower
    f1.R0a f1.R0b cross lg
  { i1 := 0
    hi1 := Nat.zero_le _
    Hm := fun _ => toV fr
    hHa := fun _ _ => rfl
    hHb := fun i hi => by
      obtain rfl : i = 0 := by omega
      exact (Leaf_runarith.sj_zero _).symm
    P1 := Classical.choose h
    leg1 := (Classical.choose_spec h).2
    o1 := by
      have h1 := (Classical.choose_spec h).1
      have h2 := f1.hq1
      omega }

/-- **Field 3 from `LeafTopLag`**: a lowering with a lag (`LWalk`) between
field 1's endpoints, started on the floor, gives `topLag`. -/
theorem topLag_of_lowerLag {n D : ℕ} (hk : k = k0 v n D) (fr : Frame P v X V H k)
    (f1 : Leaf_entry.Field1 fr n)
    (lw : Leaf_toplag.LWalk v n (S3Core.clock k fr.cB.p fr.cB.i) (k + 1) f1.E f1.p0 f1.d0 f1.R0 f1.q1 f1.c1)
    (h0 : Leaf_toplag.LagFloor (S3Core.clock k fr.cB.p fr.cB.i) (k + 1) f1.E f1.p0)
    {G : ℕ → VFrame} (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) :
    fr.N ≤ v → (G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ f1.q1 :=
  Leaf_toplag.col33T_topLag hk fr f1.R0a f1.R0b f1.hq1 lw h0 hGa hGb

/-- **`Col33Q` gives `LeafResetReach`'s `Col33C`** at e = 0 (its `eCase` void; field 5 is asked as `Unit1Geo`). -/
def col33C_of_Q {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (q : Col33Q fr n) :
    Leaf_resetreach.Col33C fr n D 0 :=
  let o : Order1 fr n := match q.ord with
    | PSum.inl o => o
    | PSum.inr c => order1_of_larger data hk fr q.f1 c
  { x := q.f1.x, g := q.f1.g, E := q.f1.E, p0 := q.f1.p0, d0 := q.f1.d0, fx := q.f1.fx,
    x1 := q.f1.x1, xv := q.f1.xv, gx := q.f1.gx, gM := q.f1.gM, chain := q.f1.chain,
    R0 := q.f1.R0, R0a := q.f1.R0a, R0b := q.f1.R0b, q1 := q.f1.q1, c1 := q.f1.c1,
    lower := q.f1.lower, hq1 := q.f1.hq1,
    G := q.G, hGa := q.hGa, hGb := q.hGb, topLag := q.topLag,
    i1 := o.i1, hi1 := o.hi1, Hm := o.Hm, hHa := o.hHa, hHb := o.hHb, P1 := o.P1,
    leg1 := o.leg1, o1 := o.o1,
    eCase := Or.inl le_rfl }

/-- The full `Col33T` of a `Col33Q`: `LeafResetReach`'s resets on top of `col33C_of_Q`. -/
def col33T_of_Q {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (q : Col33Q fr n) : Col33T fr n D 0 :=
  Leaf_resetreach.col33T_of_C data hk fr (col33C_of_Q data hk fr q)

end Q

/-- **The input `RowCasesQ`**. Binders exactly as RowCasesT. Every
frame off v carries a carry of 0 or 1 and a `Col33Q` whose Col33T (`col33T_of_Q`) meets `LeafUnit1T`'s `Unit1Geo`,
or a plan meeting the rows directly (the branch above v, `LeafEntry`'s MISMATCH: no Col33T has its top above v). -/
def RowCasesQ : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ} (hk : k = k0 v n D) (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
    ((e ≤ 0 ∨ e = 1) ∧ ∃ q : Col33Q fr n, Leaf_unit1t.Unit1Geo fr (col33T_of_Q data hk fr q)) ∨
      ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)

/-- `RowCasesQ` gives `LeafUnit1T`'s `RowCasesG` (the corrected field-5 route). -/
theorem rowCasesG_of_Q (h : RowCasesQ) : Leaf_unit1t.RowCasesG := by
  intro P v X V r n D l H data k hk fr e he hY
  rcases h data hk fr e he hY with ⟨h01, q, g⟩ | hp
  · exact Or.inl ⟨h01, _, g⟩
  · exact Or.inr hp

/-! ## Column walk, ending at `Leaf_exithead.WalkH` (a real exit or the head)

* HeadWalk = `LeafUnit1T`'s `headWalk_of_rowCasesG` with `LeafHeadLagGeo`'s `headRow` (no input), from `RowCasesQ`
  (above). `LeafCol33E`'s JAlignRows chain (the two removal orders) replaces the earlier
  RowCasesE ⇒ StepRows ⇒ PlanRowsK route.
* FixedTrace and the limit change: `LeafChangedWitness`, no input.
* JointLanding case 3: `LeafRectRemoval`'s `threeShifts`, no input.
* The exit: `LeafExitHead`'s `columnWalkH_leaves` / `walk_provedH`. -/
theorem walk_leaves14 (rq : RowCasesQ) :
    Leaf_exithead.WalkH := by
  have split : Leaf_limitsplit.LimitCellSplit := Leaf_changedwitness.limitCellSplit
  have land : Leaf_jointmove.JointLanding := Leaf_jointtrace.jointLanding
    (Leaf_limittrace.smallerFirst_split Leaf_changedwitness.fixedTrace
      (Leaf_resetsplit.resetSplit Leaf_largerwitness.resetGain))
    Leaf_jointsmall.pairAmp Leaf_jointsmall.witness Leaf_jointsmall.noRun
    Leaf_jointsmall.shortRun Leaf_rectremoval.threeShifts
  have one : Leaf_jointmove.OneMoveAt := Leaves5.oneMoveAt (Leaves7.oneLimitAt_of_split split)
  have col : Leaf_exithead.ColumnWalkH := Leaf_exithead.columnWalkH_leaves
    (Leaf_initialwalk.initialWalk (Leaf_unit1t.headWalk_of_rowCasesG Leaf_headlaggeo.headRow (rowCasesG_of_Q rq)))
    Leaf_limitmove.succStage (Leaf_limitmove.limitMove (Leaf_limitsplit.limitMoveCell split))
    (Leaf_jointmove.oneMove_of_at one) (Leaf_jointmove.jointMove land)
    (Leaf_limitmove.headLimit (Leaf_limitsplit.limitMoveCell split))
    (Leaf_jointmove.headDouble one (Leaf_jointmove.jointMoveAt land))
  intro P v X V r n D l H data
  exact Leaf_exithead.walk_provedH col data

/-- Integration's `Reverse` binder and `LeafReverse`'s `Reverse` are the same proposition. -/
theorem reverse_same : Integration.Reverse = Leaf_reverse.Reverse := rfl

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaves14

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves14.order1_of_larger
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves14.order1_of_legx
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves14.topLag_of_lowerLag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves14.col33C_of_Q
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves14.col33T_of_Q
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves14.rowCasesG_of_Q
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves14.walk_leaves14
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves14.reverse_same
