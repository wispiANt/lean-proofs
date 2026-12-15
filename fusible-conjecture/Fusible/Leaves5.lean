module

public import Fusible.Integration
public import Fusible.CutPull
public import Fusible.LeafInitialWalk
public import Fusible.LeafSucc
public import Fusible.LeafOneMove
public import Fusible.LeafJointMove

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaves5
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State roof refAt k0)
open CWDouble (Mid Cond OneMove)
noncomputable section

/-! ## Column walk on five leaves -/

/-- **Double step, one side, limit stage, any walk start ("One limit change",
also at the head).** `Leaf_jointmove.OneMoveAt`
restricted to `jx = 0`, equivalently `LeafOneMove`'s `OneLimit` with the start R free. The
successor half of OneMoveAt is proved (`Leaf_onemove.succ_mid` from the proved `SuccStage`). -/
def OneLimitAt : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < D →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.Real → m.jx = 0 →
    Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∃ m' : Mid P v x y (k+1) gy (k+1) R,
    m'.Real ∧ m.mx + 1 ≤ m'.mx ∧ m.my + 1 ≤ m'.my ∧ m.τ + 1 ≤ m'.τ

/-- `LeafOneMove`'s `OneLimit` is `OneLimitAt` at the walk start `R = R_{k+1}`, so it is merged. -/
theorem oneLimit_of_at (h : OneLimitAt) : Leaf_onemove.OneLimit := by
  intro P v X V r n D l H k data hk kD x y arms dx gy hgy R _ m re h0 cond
  exact h data hk kD arms dx hgy m re h0 cond

/-- `OneMoveAt` (`LeafJointMove`'s sibling leaf): successor case by `succ_mid` and the proved
`SuccStage`, limit case `OneLimitAt`. -/
theorem oneMoveAt (lim : OneLimitAt) : Leaf_jointmove.OneMoveAt := by
  intro P v X V r n D l H k data hk kD x y arms dx gy hgy R m re cond
  rcases Nat.eq_zero_or_pos m.jx with h0 | hpos
  · exact lim data hk kD arms dx hgy m re h0 cond
  · exact Leaf_onemove.succ_mid Leaf_limitmove.succStage data hk
      (lt_of_lt_of_le kD data.start) arms dx m re hpos

/-- **Column walk** from the leaves: `HeadWalk` (walk from the head cell),
`LimitMoveCell`, `OneLimitAt`, `JointLanding` and
`HeadAtL`. SuccStage, LimitMove, HeadLimit, OneMove, JointMove,
HeadDouble, RefOne, UClock and the carry table are proved in their modules. -/
theorem walk_leaves5 (hw : Leaf_initialwalk.HeadWalk) (cell : Leaf_limitmove.LimitMoveCell)
    (lim : OneLimitAt) (land : Leaf_jointmove.JointLanding) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  Leaf_jointmove.walk_joint (Leaf_initialwalk.initialWalk hw) Leaf_limitmove.succStage
    (Leaf_limitmove.limitMove cell) (oneMoveAt lim) land (Leaf_limitmove.headLimit cell) atL

/-! ## Lower at the crossing chart -/

/-- **LowerEdge at the crossing chart.** `CutPull`'s `LowerEdge` asked the lower
equality at every chart meeting the bounds; the argument argues it for the first chart in reverse
from a+1+ρ. Here: some chart with the crossing-chain bounds (the one
`Walk6.crossing_chain_walk` returns) is a lower equality, and the lowered input reaches its lower
edge in t steps. Implied by `L_cutpull.LowerEdge` (`lowerEdgeFirst_of_lowerEdge`). -/
def LowerEdgeFirst : Prop := ∀ {P V R θ ξ Z a ρ δ : ℚ} {H k p q j : ℕ},
  Integration.Cut P V R θ ξ Z a ρ δ H k p q j →
  ∃ (t : ℕ) (e : StrictRankEdge (T^[t+1] (R+ξ)) (T^[t] (R+ξ))),
    t+1 ≤ q ∧ Z ≤ e.base ∧ a+ρ ≤ T^[t+1] (R+ξ) - 1 ∧ T^[t+1] (R+ξ) - 1 < Z ∧
    bit (t+1)*(e.base-(T^[t+1] (R+ξ) - 1)) < bit (t+1+e.scale) ∧
    bit q*(Z-a-ρ) ≤ bit (t+1)*(e.base-(T^[t+1] (R+ξ) - 1)) ∧ bit p*(Z-a) < bit q*(Z-a-ρ) ∧
    bit (t+1)*((T^[t+1] (R+ξ) - 1)-(e.base-bit e.scale)) = δ ∧
    CellTrace 1 (R+(ξ-δ)) t (cellR e.base e.idx)

/-- `LowerFirst` under `LowerEdgeFirst`, with `CutPull`'s digit bound `cut_bound`. -/
theorem lowerFirst_proved (edge : LowerEdgeFirst) : Integration.LowerFirst := by
  intro P V R θ ξ Z a ρ δ H k p q j u
  obtain ⟨t, e, tq, zb, lo, hi, b1, b2, b3, eq, tr⟩ := edge u
  exact ⟨t, e, tq, zb, lo, hi, b1, b2, b3, L_cutpull.cut_bound u.delta eq b2 b3, eq.le, tr⟩

/-- The narrowed hypothesis is weaker than `CutPull`'s. -/
theorem lowerEdgeFirst_of_lowerEdge (edge : L_cutpull.LowerEdge) : LowerEdgeFirst := by
  intro P V R θ ξ Z a ρ δ H k p q j u
  obtain ⟨_, t, e, tq, zb, lo, hi, b1, b2, b3⟩ :=
    Walk6.crossing_chain_walk u.target u.lim.1 u.lim.2.2 u.wide u.rise u.top u.order
  exact ⟨t, e, tq, zb, lo, hi, b1, b2, b3, edge u e tq zb lo hi b1 b2 b3⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaves5

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves5.oneLimit_of_at
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves5.oneMoveAt
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves5.walk_leaves5
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves5.lowerFirst_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves5.lowerEdgeFirst_of_lowerEdge
