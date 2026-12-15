-- Combine IntegrationBase, the WalkH callers in LeafExitHead and the head walk from Leaves15–21.
module

public import Fusible.IntegrationBase
public import Fusible.LeafExitHead
public import Fusible.Leaves16
public import Fusible.Leaves17
public import Fusible.Leaves18
public import Fusible.Leaves19
public import Fusible.Leaves20
public import Fusible.Leaves21

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Integration
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts

/-! No named hypothesis remains. The head walk comes from Leaves15's RowCasesH by its third disjunct
(Leaves16), from `Leaves16.TraceRowsRest`, which Leaves17 proves from two branches:
`CrossAbove`, proved in Leaves18, and `CarryOne`, split by Leaves18 (`carryOne_of_parts`) into
`CarryBelow` (top at or below v), proved directly in Leaves21, and `CarryAboveTwo`
(top above v, both runs), proved in Leaves19. -/

/-- `Leaves16.walk_of_trace` gives `WalkH` from `TraceRows` through `rowCasesH_of_trace` and `walk_of_rowCases`. -/
theorem walk_of_leaves :
    Leaf_exithead.WalkH :=
  Leaves16.walk_of_trace (Leaves16.traceRows_of_rest
    (Leaves17.rest_of_branches Leaves18.aboveZero
      (Leaves18.carryOne_of_parts Leaves21.carryBelow Leaves19.carryAboveTwo)))

/-- Reverse pair: `LeafReverse`'s `reverse`, at Integration's own `Reverse`. -/
theorem reverse_proved : Reverse := Leaf_reverse.reverse

-- Outer composition: `LeafExitHead`'s `no_minimalH` (the adaptation of `IntegrationBase`’s `no_minimal9` on WalkH and
-- HigherVisitH), every slot discharged.
theorem no_minimal_final :
    ∀ C P v F g n, ¬ MinimalFailure.Minimal C P v F g n :=
  Leaf_exithead.no_minimalH firstRoof_proved tieMove_proved lastMove_proved upperPrice_proved
    competingCredit_proved halfRollback_proved gap_proved
    walk_of_leaves
    reverse_proved
    Leaf_exithead.higherVisitH_proved roofWeak_proved persistF_proved persistG_proved weight_proved
    lowZero_proved different_proved highR_proved low_of_leaf
    middleR_proved prefixStage_proved meet_proved priorVisit_proved
    makeCutT_proved lowerFirst_proved boundVisitE_proved pureMatch_proved
    roofStepsW_proved rigid_of_leaf equalLiftN_of_leaves
    shift_proved newTrace_of_leaf

theorem partner_final :
    PartnerMembership :=
  MinimalFailure.partner_of_no_minimal no_minimal_final

end FusibleNumber.TheoremC.HeightBridge.EB.Integration

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.walk_of_leaves
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.reverse_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.no_minimal_final
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.partner_final
