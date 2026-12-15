-- `IntegrationBase` supplies the discharged inputs and the positive-tail reductions used by
-- `LeafExitHead` and `IntegrationFinal`.
module

public import Fusible.Integration
public import Fusible.RoofsCaller
public import Fusible.RoofPersistence
public import Fusible.PrefixAdapter
public import Fusible.JointAdapter
public import Fusible.Leaves5
public import Fusible.UpperPrice
public import Fusible.CompetingCreditProof
public import Fusible.HalfRollbackProof
public import Fusible.GapProof
public import Fusible.Meeting
public import Fusible.RoofMoves
public import Fusible.ComparisonEnds
public import Fusible.BoundVisit
public import Fusible.ColumnCompare
public import Fusible.Shifts
public import Fusible.LMiddle
public import Fusible.HigherVisitProof
public import Fusible.Leaves6
public import Fusible.LeafHighWalk
public import Fusible.LeafLowCross
public import Fusible.LeafMiddleWalk
public import Fusible.LeafCutCells
public import Fusible.LeafVisitAStage
public import Fusible.PureChart
public import Fusible.LeafRoofStages
public import Fusible.LeafRankX
public import Fusible.LeafStageKeep
public import Fusible.LeafPrevTick
public import Fusible.LeafShiftedWalk
public import Fusible.Leaves7
public import Fusible.LeafJointTrace
public import Fusible.LeafStageColumns
public import Fusible.LeafPureBaseGe
public import Fusible.InnerScale
public import Fusible.LeafHighPrice
public import Fusible.LeafEarlyEdge
public import Fusible.LeafHeadAtL
public import Fusible.LeafMarkTransport
public import Fusible.LeafHighCross
public import Fusible.LeafEntryCross
public import Fusible.LeafCaseCutCore
public import Fusible.Leaves9

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Integration
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)

/-- Initial roofs, initial g floor: `firstRoof_proved` at its exact type. -/
theorem firstRoof_proved : FirstRoof := Roofs.firstRoof_proved

/-- `Roofs.selectWidth_proved` gives an alternative proof of `SelectWidth`. The final caller uses
`Integration.selectWidth_proved`. -/
theorem selectWidth_roofs : SelectWidth := Roofs.selectWidth_proved

/-- Reverse Surv bridge (`width_of_table`): on a window row, Integration.Surv
implies the Width. With `surv_of_coarse` the width parts agree both ways. -/
theorem width_of_surv {C n D : ℕ} {P v F g : ℚ} (row : InputN C P v F g n)
    (s : Surv P v g n D) : CoarseMate.Width v (ref P v n) n (hmax g) D :=
  Roofs.width_of_table row s

/-- Roof persistence (`RoofPersistence`). -/
theorem persistF_proved : PersistF := RoofPersistence.persistF
theorem persistG_proved : PersistG := RoofPersistence.persistG

/-- Joint walk: low digits of F+g (`JointAdapter`; the `lowZero` is a second proof). -/
theorem lowZero_proved : LowZero := JointAdapter.lowZero_proved

/-- Prefix stage (`PrefixAdapter`), no hypotheses. -/
theorem prefixStage_proved : PrefixStage := PrefixAdapter.prefixStage_proved

/-- Initial roofs weak bound (roof = P handled in big_rows):
`RoofPersistence`'s `weak` at the exact slot type. Replaces StrictF/StrictG and ParentAboveCut. -/
theorem roofWeak_proved : RoofWeak := fun z => RoofPersistence.weak z

/-- Weight bound. Each digit is 0 or 1, and `BaseRow.cap` bounds the number of columns by `l + 2`. -/
theorem weight_proved : Weight := by
  intro C n D l P v F g X V z
  have cap := z.cap
  unfold Joint.wt
  refine (Finset.sum_le_card_nsmul _ _ 1 (fun k _ => ?_)).trans ?_
  · rcases Joint.dig_cases (Joint.roofAt g l - g) k with h | h <;> omega
  · simp only [Nat.card_Ioc, smul_eq_mul, mul_one]
    omega

/-! ## slots -/

/-- Roof persistence: `RoofMoves`. -/
theorem tieMove_proved : TieMove := L_roofmoves.TieMove_proved
theorem lastMove_proved : LastMove := L_roofmoves.LastMove_proved
/-- Weight bound / upper price: `UpperPrice`. -/
theorem upperPrice_proved : UpperPrice := L_upperprice.UpperPrice_proved
/-- `CompetingCreditProof`. -/
theorem competingCredit_proved : CompetingCredit := L_competingcredit.CompetingCredit_proved
/-- `HalfRollbackProof`. -/
theorem halfRollback_proved : HalfRollback := L_halfrollback.HalfRollback_proved
/-- `GapProof`. -/
theorem gap_proved : Gap := L_gap.Gap_proved
/-- Meeting and prior visit: `Meeting`. -/
theorem meet_proved : Meet := Meeting.meet_proved
theorem priorVisit_proved : PriorVisit := Meeting.priorVisit_proved
/-- Different: `ComparisonEnds`. -/
theorem different_proved : Different := L_comparisonends.different_proved
/-- Shift: `Shifts`. -/
theorem shift_proved : Shift := Shifts.shift_proved


/-! ## leaves proved outright (binder removed) -/

/-- Higher visit: `LeafMarkTransport` proves ExitLift (S3Link.markLift at the
exit, b = 1), so HigherVisit has no open input. -/
theorem higherVisit_proved : HigherVisit := Leaf_marktransport.higherVisit
/-- `LeafEarlyEdge` proves `EarlyEdge`. `Leaves6` derives `LowerEdgeFirst` and `Leaves5` derives `LowerFirst`. -/
theorem lowerFirst_proved : LowerFirst :=
  Leaves5.lowerFirst_proved (Leaves6.lowerEdgeFirst_of_early Leaf_earlyedge.earlyEdge_proved)
/-- (21) with the datum: `LeafDatum`'s BoundVisitE under VisitAStage, which
`LeafPureBaseGe` proves (PureBaseGe proved). ExactB is gone (Leaf_exactb proves ExactBT). -/
theorem boundVisitE_proved : Leaf_datum.BoundVisitE :=
  Leaf_datum.boundVisitE_proved Leaf_purebasege.VisitAStage_full
/-- Pure charts: `LeafDatum`'s PureMatch under InnerScale (LagAtZ adapted to
the endpoint and proved, `Leaf_datum.lagAtZE_proved`), and `InnerScale` proves InnerScale. -/
theorem pureMatch_proved : PureMatch := Leaf_datum.pureMatch_of_inner Leaf_innerscale.innerScale_proved
/-- Low: `LeafLowCross`, no hypothesis. -/
theorem low_of_leaf : Low := Leaf_lowcross.low_full

/-! ## leaves proved outright (binder removed) -/

/-- High at the corrected slot: `LeafHighCross` `highR_proved` (HighCross needs
`IsFusible r`, which only the caller has: `h.ref_fusible`, as for MiddleR). -/
theorem highR_proved : Leaf_highcross.HighR := Leaf_highcross.highR_proved
/-- Middle: `LeafEntryCross` proves EntryCross, so MiddleR holds. -/
theorem middleR_proved : MiddleR := Leaf_entrycross.middle_closed
/-- Cut with the datum: `LeafCaseCutCore` proves CaseCutT, so MakeCutT holds. -/
theorem makeCutT_proved : Leaf_datum.MakeCutT := Leaf_casecutcore.makeCutT_full

/-- Moving roofs at `LeafSplitWindow`'s corrected slot `RoofStepsW` (RoofSteps plus
the row fact, which `finite_caseTW` proves): no hypothesis
(`Leaves9.roofStepsW_proved`: legal splits, stage floors, UHold, StageGrid, StageMoves,
ColumnResolves). -/
theorem roofStepsW_proved : Leaf_splitwindow.RoofStepsW := Leaves9.roofStepsW_proved
/-- `Shifts` with AlignWidth = align_proved and `LeafRankX`. -/
theorem rigid_of_leaf : Rigid := Shifts.rigid_proved align_proved Leaf_rankx.rankX_proved
/-- Equal depth: `LeafStageKeep` and `LeafPrevTick`. -/
theorem equalLiftN_of_leaves : EqualLiftN :=
  Shifts.equalLiftN_proved Leaf_stagekeep.stageKeep_proved Leaf_prevtick.prevTick_proved
/-- `LeafShiftedWalk`. -/
theorem newTrace_of_leaf : NewTrace := Shifts.newTrace_proved Leaf_shiftedwalk.shiftedWalk_proved

/-! Middle implies MiddleR, and High implies HighR. -/
theorem middleR_of_middle (h : Middle) : MiddleR := fun c _ => h c
theorem highR_of_high (h : High) : Leaf_highcross.HighR := fun c _ => h c

/-! ## infinite case with the High slot as HighR (`LeafHighCross`)

`Integration.infinite_case` takes `High`; `LeafHighCross` shows HighCross (and so High) needs
`IsFusible r`, which `Comparison` does not carry and the caller has (`h.ref_fusible`). Here the same
proof, line for line, with the last line `high cmp strict au` replaced by
`high cmp h.ref_fusible strict au` — the slot `Leaf_highcross.HighR`, as `MiddleR` already is. -/

section InfiniteR
variable {C n D l K : ℕ} {P v F g X V θ : ℚ}

theorem infinite_caseR (different : Different) (high : Leaf_highcross.HighR) (low : Low)
    (middle : MiddleR)
    (h : Tail C P v F g n θ X V K) {d : Descent F K} {e : Descent (ref P v n) K}
    (wf : InteriorPrefix F d.p d.e) (wr : InteriorPrefix (ref P v n) e.p e.e)
    (c : Common P v F g n θ X V K d e) (inf : InfiniteLeftRank (ref P v n)) : False := by
  obtain ⟨b,k,be,lr⟩ := descent_lag e wr inf
  have gr := least_of_exact h.rgrid h.rexact
  have gf := least_of_exact h.Fgrid h.Fexact
  obtain ⟨qt,gy⟩ := lr.2.2.grid gr
  have yp := CellTrace.price_below h.failed.ih h.ref_fusible h.ref_lt lr.2.2.to_trace
  have old := (CellTrace.price_below h.failed.ih c.lower.2
    (by linarith [h.ref_lt,bit_pos (K+1)]) e.shift).1
  have ej : e.j = K+1-e.p := by have := e.depth; omega
  rw [be,ej] at old
  obtain ⟨cost,lead⟩ := last_tick h.failed.ih lr.1 lr.2.1 gy
    (by rw [← ej]; exact e.jpos) yp.1 yp.2.1 old
  have pr := c.priceR
  rw [be,ej] at pr
  have floors := c.thirteen.1
  have loss := h.failed.loss
  by_cases fi : InfiniteLeftRank F
  · obtain ⟨a,i,ae,lf⟩ := descent_lag d wf fi
    have ab := order_bases h lf lr
    have late : d.p < e.p := by
      by_contra! le
      rcases ab.eq_or_lt with same | lt
      · exact loss.not_ge (replacement h.failed.row h.failed.ih gf lf lr.1 (trace_two lr.2.2)
          (.inr ⟨same,gy⟩) (by omega) (by omega))
      · have bound : K+1-e.p ≤ hmax b+1+k :=
          le_of_not_gt fun bad => gy.2 _ bad (ReferenceBit.cell_grid lr.1 k)
        exact loss.not_ge (replacement h.failed.row h.failed.ih gf lf lr.1 (trace_two lr.2.2)
          (.inl ⟨lt,rfl⟩) (by omega) (by omega))
    have pf := c.priceF
    rw [ae,show d.j = K+1-d.p by have := d.depth; omega] at pf
    have cmp : Comparison P F (ref P v n) a b (K+1) d.p e.p i k :=
      ⟨h.failed.ih,tail_lower h,h.F_lt_ref,by have := e.jpos; omega,
       h.F_lt_ref.trans h.ref_lt,h.ref_lt,gf,gr,lf,lr,ab,late,lead,by omega,by omega,loss⟩
    have strict := different cmp
    rcases lt_or_ge a (3/2) with al | al
    · exact low cmp strict al
    rcases lt_or_ge a (7/4) with au | au
    · exact middle cmp h.ref_fusible strict al au
    exact high cmp h.ref_fusible strict au
  · have hf := (c.fourteen fi).2.2.2.1
    omega

end InfiniteR

/-! ## Finite case with LeafDatum and RoofStepsW. finite_caseTW passes the row window to twiceW. -/

section FiniteT
open Theorem6.GridCredit
variable {C n D l K : ℕ} {P v F g X V θ : ℚ}

set_option maxHeartbeats 1000000 in
theorem finite_caseTW (align : AlignWidth) (walk : Walk) (distance : Distance)
    (stage : PrefixStage) (meet : Meet) (prior : PriorVisit)
    (makeCut : Leaf_datum.MakeCutT) (lower : LowerFirst)
    (boundVisit : Leaf_datum.BoundVisitE) (pureMatch : PureMatch)
    (steps : Leaf_splitwindow.RoofStepsW)
    (rigid : Rigid) (equalLift : EqualLiftN) (shift : Shift) (newTrace : NewTrace)
    (z : Normal C P v F g n D l X V) (h : Tail C P v F g n θ X V K)
    (eq : θ = tail P v g n) {d : Descent F K} {e : Descent (ref P v n) K}
    (wf : InteriorPrefix F d.p d.e) (wr : InteriorPrefix (ref P v n) e.p e.e)
    (c : Common P v F g n θ X V K d e) (fin : ¬ InfiniteLeftRank (ref P v n)) :
    False := by
  have a := anchors h wf wr c fin
  have localR := local_data align z (by rw [← eq]; exact c.stage.1)
  rw [← eq] at localR
  have lt : F+bit (K+1) < V := by
    refine lt_of_le_of_ne a.upper ?_
    intro same
    have roof : ref P v n - θ + bit (hmax g) = ref P v n + bit (K+1) := by
      linarith [h.FV]
    have one : ExactOmega V := same ▸ a.exactA
    have bad := reuse walk distance localR one c.stage.2.1 h.R_grid (by rw [roof]; exact a.below)
    rw [roof] at bad
    exact a.finite bad
  obtain ⟨ξ,k,proper,inf,early⟩ := prefix_meeting distance stage meet h c a lt
  obtain ⟨Z,b,p,q,k',s,i,⟨a',j',lag,-⟩,major,profile,first,tr,prec,time⟩ :=
    Leaf_datum.bound_of_pullT prior stage makeCut lower boundVisit z h eq fin lt k ξ proper inf early
  have lo := localR.widthOK.1
  have hi := localR.widthOK.2.1
  have fixed : Fixed P v X V (ref P v n-θ) Z n l (hmax g) p :=
    ⟨localR.ih,localR.fv,localR.band,localR.cut,z.deep,z.high,z.belowU,z.exactU,
      localR.below,by linarith,by linarith,major,localR.price,profile,⟨a',j',lag⟩⟩
  have deep := z.deep
  have col : Column X V (ref P v n-θ) Z (ref P v n-θ) v b n l (hmax g) p l q k' s i := by
    refine ⟨le_rfl,gAdd z.grid (grid_bit _),z.gridV,?_,fixed.baseR,le_rfl,?_,
      c.stage.2.1,first,tr,by omega,by omega⟩
    · linarith [localR.sum]
    · have wd : 0 < width v n := by rw [width_eq]; apply bit_pos
      linarith [localR.sum,z.high]
  exact Leaf_splitwindow.twiceW pureMatch steps rigid equalLift shift newTrace z (by rw [eq]) fixed
    col (Leaf_splitwindow.rowWindow_of localR (by rw [eq]))

end FiniteT

/-- `Integration.no_minimal` with `MakeCut`/`BoundVisit` replaced by `MakeCutT`/`BoundVisitE`,
`High` by `Leaf_highcross.HighR` through `infinite_caseR`, and `RoofSteps` by
`Leaf_splitwindow.RoofStepsW` through `finite_caseTW`. -/
theorem no_minimal9
    (hFirstRoof : FirstRoof)
    (hTieMove : TieMove) (hLastMove : LastMove) (hUpperPrice : UpperPrice)
    (hCompetingCredit : CompetingCredit) (hHalfRollback : HalfRollback) (hGap : Gap)
    (hWalk : Walk) (hReverse : Reverse) (hHigherVisit : HigherVisit)
    (hRoofWeak : RoofWeak) (hPersistF : PersistF) (hPersistG : PersistG)
    (hWeight : Weight) (hLowZero : LowZero) (hDifferent : Different)
    (hHighR : Leaf_highcross.HighR) (hLow : Low) (hMiddleR : MiddleR)
    (hPrefixStage : PrefixStage) (hMeet : Meet) (hPriorVisit : PriorVisit)
    (hMakeCutT : Leaf_datum.MakeCutT)
    (hLowerFirst : LowerFirst) (hBoundVisitE : Leaf_datum.BoundVisitE) (hPureMatch : PureMatch)
    (hRoofStepsW : Leaf_splitwindow.RoofStepsW) (hRigid : Rigid) (hEqualLiftN : EqualLiftN) (hShift : Shift)
    (hNewTrace : NewTrace) :
    ∀ C P v F g n, ¬ MinimalFailure.Minimal C P v F g n := by
  intro C P v F g n m
  obtain ⟨D,s,miss,inf⟩ := initial coarse_proved selectWidth_proved hFirstRoof m
  rcases m.failed.branch with ⟨lim,short⟩ | ⟨sf,eq,ord,cert,out⟩
  · obtain ⟨l,X,V,z⟩ := normalize hLastMove hUpperPrice hCompetingCredit hHalfRollback hGap
      align_proved hRoofWeak hPersistF hPersistG hWeight hLowZero (even_floor align_proved)
      m lim short s miss inf
    rcases (tail_bounds P v g n).1.eq_or_lt with zero | pos
    · exact zero_tail align_proved hWalk hReverse hHigherVisit z zero.symm
    obtain ⟨K,h⟩ := positive_tail align_proved z.toBaseRow pos
    obtain ⟨d,e,wf,wr,c⟩ := PositiveImports.positive h
    by_cases ir : InfiniteLeftRank (ref P v n)
    · exact infinite_caseR hDifferent hHighR hLow hMiddleR h wf wr c ir
    exact finite_caseTW align_proved hWalk distance_proved hPrefixStage hMeet hPriorVisit
      hMakeCutT hLowerFirst hBoundVisitE hPureMatch hRoofStepsW hRigid
      hEqualLiftN hShift hNewTrace z h rfl wf wr c ir
  · exact no_tie hTieMove m.failed sf eq ord cert out s miss inf

end FusibleNumber.TheoremC.HeightBridge.EB.Integration

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.firstRoof_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.selectWidth_roofs
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.width_of_surv
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.persistF_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.persistG_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.lowZero_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.prefixStage_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.roofWeak_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.weight_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.tieMove_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.lastMove_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.upperPrice_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.competingCredit_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.halfRollback_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.gap_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.meet_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.priorVisit_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.different_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.shift_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.higherVisit_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.lowerFirst_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.boundVisitE_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.pureMatch_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.low_of_leaf
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.highR_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.middleR_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.makeCutT_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.roofStepsW_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.rigid_of_leaf
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.equalLiftN_of_leaves
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.newTrace_of_leaf
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.middleR_of_middle
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.highR_of_high
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.infinite_caseR
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.finite_caseTW
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.no_minimal9

