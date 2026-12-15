-- `LeafJointSmaller`: case 1 of the joint trace, `Leaf_jointtrace.SmallerFirst`
module

public import Fusible.LeafJointTrace
public import Fusible.LeafLimitCell2

@[expose] public section

/-! **Case 1 of the joint trace: the smaller reset first, then rule 1.** In the joint case (both
roofs drop a tick, both stages limits, margins (0,0) or (−1,0)) with `s(b',a) > s`, the argument
 first resets the smaller side at the old larger core a: arm B's new core
b' is paired with the old a, at lag `s₁ = s(b',a)` (`S3Amplify.reset_smaller`, gain
`K₁ ≥ 2K − s + 2` and `K₁ − s₁ ≥ K − s + 4`). This leaves the larger move funded, and rule 1, the
one limit change, lowers a.

This module proves `SmallerFirst` from:
* `SmallEdge`: the inputs of the proved `S3Amplify.reset_smaller` at the old a (the mark lift,
  the bottom edge, the new midpoint's grid and position, and `s₁ + 2 ≤ K`);
* `Leaf_limitcell2.LimitTrace`: the one limit change (itself proved in `LeafLimitCell2`
  from `FixedTrace` and `ResetTrace`).

Proved here: the new core b' is arm y's new core whichever label the new frame gives it
(`core_unique`); the intermediate walk state (a on grid k, b' on grid k+1, read at column k+1)
is a `CWDouble.Mid`; the reset's numbers fund rule 1 (`Cond`, "leaving the larger move funded");
and rule 1's margins with the reset's numbers pay `JointTrace`'s goal, including τ. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_jointsmaller
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0 baseOf liftCore clock_lift)
open CWDouble (Mid Cond)
open Leaf_jointlanding (Lowered)
open Leaf_jointtrace (Setup Smaller Goal SmallerFirst)
noncomputable section

/-! ## The named input: the smaller reset's edge data -/

/-- **Named input: the smaller reset at the old core a.** In the joint setting, for arm B's new core `c` (any ceiling core `Lowered` from
the old b) whose projection at the old a has lag `s₁ > s`: the inputs of the proved
`S3Amplify.reset_smaller`. These are the mark lift of the s chart steps from (a, Y) to (x, Y')
(`MarkLift`), a bottom E of the image with `x < E ≤ Y'` aligned at `K'` = `h(Y')+1+kk`
(`BottomPrice`, the next edge), the new midpoint `(a + N₁)/2` aligned at K and strictly below
the lift of E, and `s₁ + 2 ≤ K` ("s(b',a) ≤ K−2"). -/
def SmallEdge : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1)),
    Setup data st fr →
    ∀ {B' : ℚ} (c : S3Core.CeilingCore P v B' (k+1)), Lowered st.cB c →
    ∀ {s₁ : ℕ} {N₁ : ℚ}, S3Project.Projection (baseOf c) st.cA.core s₁ N₁ → st.s < s₁ →
    s₁ + 2 ≤ st.K ∧
    ∃ x Y' E : ℚ, S3Amplify.MarkLift st.cA.core x Y Y' st.s ∧ S3Amplify.BottomPrice E ∧
      x < E ∧ E ≤ Y' ∧ EnxLimit.Grid E (hmax Y' + 1 + kk) ∧
      EnxLimit.Grid ((st.cA.core + N₁) / 2) (hmax Y + 1 + kk) ∧
      (st.cA.core + N₁) / 2 < S3Amplify.up Y Y' st.s E

/-! ## Two walk states -/

/-- **The intermediate state after the smaller reset.** Arm x keeps the old core
(roof on grid k, read at column k+1 by `liftCore`); arm y carries the new core b' (roof on grid
k+1). The visit is the trivial one at the cell over the new midpoint. -/
def interMid {P v x y : ℚ} {k : ℕ} {A B : ℚ} (hA : A = roof x k) (hB : B = roof y (k+1))
    (ca : S3Core.CeilingCore P v A k) (cb : S3Core.CeilingCore P v B (k+1))
    (ord : cb.stage ≤ ca.stage) {s : ℕ} {N : ℚ}
    (pr : S3Project.Projection (baseOf cb) ca.core s N) (kk : ℕ) :
    Mid P v x y k (k+1) (k+1) (cellR ((ca.core + N) / 2) kk) where
  A := A
  B := B
  flip := false
  sides := Or.inl ⟨rfl, hA, hB⟩
  cA := liftCore ca
  cB := cb
  order := ord
  s := s
  N := N
  proj := pr
  K := hmax ((ca.core + N) / 2) + 1 + kk
  d0 := ((0 : ℕ) : ℤ)
  visit := Leaf_limitcell2.visitOf (v := v) (CellTrace.nil (cellR ((ca.core + N) / 2) kk))

/-- **The frame at column k+1 as a walk state** with its arms named x, y (flip read off the
frame's sides). Only its frame is read by `LimitTrace`; the visit is a placeholder. -/
def frMid {P v X V : ℚ} {H k : ℕ} {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (fr : CWStart.Frame P v X V H k) : Mid P v x y k k k (cellR fr.Y 0) where
  A := fr.A
  B := fr.B
  flip := if fr.A = roof x k ∧ fr.B = roof y k then false else true
  sides := by
    by_cases h : fr.A = roof x k ∧ fr.B = roof y k
    · exact Or.inl ⟨if_pos h, h.1, h.2⟩
    · refine Or.inr ⟨if_neg h, ?_⟩
      rcases arms with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases fr.sides with h' | h'
      · exact absurd h' h
      · exact h'
      · exact h'
      · exact absurd h' h
  cA := fr.cA
  cB := fr.cB
  order := fr.order
  s := fr.s
  N := fr.N
  proj := fr.proj
  K := hmax fr.Y + 1 + 0
  d0 := ((0 : ℕ) : ℤ)
  visit := Leaf_limitcell2.visitOf (v := v) (CellTrace.nil (cellR fr.Y 0))

/-! ## Small facts -/

/-- A clock is positive: the stage's least grid lies below it (`depth`). -/
theorem clock_pos {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) :
    1 ≤ S3Core.clock k c.p c.i := by
  obtain ⟨e, le⟩ := StrictCharts.least_exists c.lag.1
  have := c.depth e le
  omega

/-- The two margins of a `Mid`, in either arm order. -/
theorem margins {P v x y : ℚ} {gx gy c : ℕ} {R : ℚ} (m : Mid P v x y gx gy c R) :
    (m.mx = m.A0 ∧ m.my = m.B0) ∨ (m.mx = m.B0 ∧ m.my = m.A0) := by
  cases hf : m.flip
  · obtain ⟨h1, h2, -⟩ := Mid.arms_false m hf
    exact Or.inl ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := Mid.arms_true m hf
    exact Or.inr ⟨h1, h2⟩

/-- **b' is arm y's new core, whatever label the new frame gives it.** Two ceiling cores lowered
from the same old core (`Lowered`) have the same stage, hence the same core and run
(`S3Core.core_unique`). -/
theorem same_core {P v B B1 B2 : ℚ} {k : ℕ} {cb : S3Core.CeilingCore P v B k}
    {c1 : S3Core.CeilingCore P v B1 (k+1)} {c2 : S3Core.CeilingCore P v B2 (k+1)}
    (l1 : Lowered cb c1) (l2 : Lowered cb c2) : c1.core = c2.core ∧ c1.j = c2.j :=
  S3Core.core_unique c1.limit c2.limit (by rw [c1.run, c2.run, l1.2.1, l2.2.1])

/-! ## Case 1 -/

/-- **Case 1 for given arms.** Arm x carries the old larger core a,
arm y the old smaller core b. -/
theorem smaller_arms (se : SmallEdge) (lt : Leaf_limitcell2.LimitTrace)
    {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1))
    (S : Setup data st fr) (sm : Smaller st fr) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (hA : st.A = roof x k) (hB : st.B = roof y k)
    (dx : roof x (k+1) + bit (k+1) = roof x k) (dy : roof y (k+1) + bit (k+1) = roof y k) :
    Goal st fr := by
  have kl : k < l := by have := S.kD; have := data.start; omega
  -- the new smaller-side core b' named by the case condition, and its projection at old a
  obtain ⟨B', c, lowc, s₁, N₁, pr, hs⟩ : ∃ (B' : ℚ) (c : S3Core.CeilingCore P v B' (k+1)),
      Lowered st.cB c ∧ ∃ (s₁ : ℕ) (N₁ : ℚ),
        S3Project.Projection (baseOf c) st.cA.core s₁ N₁ ∧ st.s < s₁ := by
    rcases sm with ⟨⟨-, LB⟩, s₁, N₁, pr, hs⟩ | ⟨⟨-, LB⟩, s₁, N₁, pr, hs⟩
    · exact ⟨_, fr.cB, LB, s₁, N₁, pr, hs⟩
    · exact ⟨_, fr.cA, LB, s₁, N₁, pr, hs⟩
  -- arm y's ceiling core at column k+1; it is b'
  have armsy : (y = V - bit H ∧ x = X + bit H) ∨ (y = X + bit H ∧ x = V - bit H) := by
    rcases arms with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  obtain ⟨By, cy, hBy⟩ : ∃ (By : ℚ) (_ : S3Core.CeilingCore P v By (k+1)), By = roof y (k+1) :=
    Leaf_onemove.core_at data (k := k+1) (by have := S.k0k; omega) kl armsy
  have lowy : Lowered st.cB cy := Leaf_jointlanding.lowered_of dy hB hBy st.cB S.jb cy
  obtain ⟨hcore, hj⟩ := same_core lowc lowy
  have hb : baseOf c = baseOf cy := Subtype.ext hcore
  rw [hb] at pr
  -- step 1: the smaller reset (S3Amplify.reset_smaller)
  obtain ⟨lag, x', Y', E, L, bp, xE, EY, gE, gnew, below⟩ := se data st fr S cy lowy pr hs
  have cl := Leaf_jointtrace.clocks S
  have mA : st.mA = S3Core.clock k st.cA.p st.cA.i := rfl
  have mB : st.mB = S3Core.clock k st.cB.p st.cB.i := rfl
  have pB := clock_pos st.cB
  have hK := S.hK
  have sK : st.s ≤ hmax Y + 1 + kk := by omega
  have fnew : IsFusible ((st.cA.core + N₁) / 2) := pr.2.2.2.2.2.1
  obtain ⟨d₁, m₁, t₁, g1, g2⟩ := S3Amplify.reset_smaller (s' := s₁) L bp xE EY gE fnew gnew below sK
    (by omega)
  -- the intermediate walk state (a on grid k, b' on grid k+1)
  have ord : cy.stage ≤ st.cA.stage := by
    have := bit_pos (S3Core.clock k st.cB.p st.cB.i)
    have := st.order
    rw [lowy.2.1]; linarith
  let m := interMid hA hBy st.cA cy ord pr m₁
  have j0 : m.jx = 0 := S.ja
  have mx_e : m.mx = ((hmax ((st.cA.core + N₁) / 2) + 1 + m₁ : ℕ) : ℤ) -
      ((S3Core.clock k st.cA.p st.cA.i + 1 : ℕ) : ℤ) - cy.j := by
    show ((hmax ((st.cA.core + N₁) / 2) + 1 + m₁ : ℕ) : ℤ) -
      ((S3Core.clock (k+1) st.cA.p st.cA.i : ℕ) : ℤ) - cy.j = _
    rw [clock_lift st.cA]
  have my_e : m.my = ((hmax ((st.cA.core + N₁) / 2) + 1 + m₁ : ℕ) : ℤ) - s₁ -
      ((S3Core.clock (k+1) cy.p cy.i : ℕ) : ℤ) - st.cA.j := rfl
  have τ_e : m.τ = ((0 : ℕ) : ℤ) + ((hmax ((st.cA.core + N₁) / 2) + 1 + m₁ : ℕ) : ℤ) -
      ((k+1 : ℕ) : ℤ) - st.cA.j - cy.j := rfl
  have cyc : S3Core.clock (k+1) cy.p cy.i = S3Core.clock k st.cB.p st.cB.i + 1 := lowy.2.2.2
  have rJ : cy.j + 1 ≤ S3Core.clock (k+1) cy.p cy.i ∨ cy.j = 0 := Leaf_jointtrace.run_le cy
  have ja := S.ja
  -- "leaving the larger move funded": rule 1's condition
  have cond : Cond m.jx m.jy m.mx m.my m.ex m.ey := by
    refine Or.inr (Or.inl ⟨j0, ?_, ?_⟩)
    · rw [mx_e]; push_cast; omega
    · rw [my_e]; push_cast; omega
  -- step 2: rule 1, the one limit change of arm x (Leaf_limitcell2.LimitTrace)
  let m1 := frMid (P := P) (v := v) arms fr
  have xl := Leaf_limitcell2.lowered data S.k0k kl arms dx m j0 m1
  obtain ⟨d₂, kk', t, hx, -, hy, hτ⟩ := lt data S.k0k kl arms dx (Or.inr rfl) m
    (by show ((0 : ℕ) : ℤ) = 0; simp) rfl rfl rfl j0 cond m1 xl
  have eA : (Leaf_limitcell2.revisit m1 (Leaf_limitcell2.visitOf (v := v) t)).A0 =
      ((hmax fr.Y + 1 + kk' : ℕ) : ℤ) - (S3Core.clock (k+1) fr.cA.p fr.cA.i : ℕ) - fr.cB.j := rfl
  have eB : (Leaf_limitcell2.revisit m1 (Leaf_limitcell2.visitOf (v := v) t)).B0 =
      ((hmax fr.Y + 1 + kk' : ℕ) : ℤ) - fr.s - (S3Core.clock (k+1) fr.cB.p fr.cB.i : ℕ) -
        fr.cA.j := rfl
  have eτ : (Leaf_limitcell2.revisit m1 (Leaf_limitcell2.visitOf (v := v) t)).τ =
      (d₂ : ℤ) + ((hmax fr.Y + 1 + kk' : ℕ) : ℤ) - ((k+1 : ℕ) : ℤ) - fr.cA.j - fr.cB.j := rfl
  have hm := margins (Leaf_limitcell2.revisit m1 (Leaf_limitcell2.visitOf (v := v) t))
  rw [eA, eB] at hm
  rw [eτ, τ_e] at hτ
  rw [mx_e] at hx
  rw [my_e] at hy
  have ht := Leaf_jointtrace.tau_eq S
  -- the trace: the reset, then rule 1, above 2
  have Y1 : (2 : ℚ) ≤ (st.cA.core + N₁) / 2 + 1 := by
    have := WalkAdapter.core_one st.cA
    have := pr.2.1.1
    linarith
  have tr : CellTrace 2 (cellR Y kk) (d₁ + d₂) (cellR fr.Y kk') := (t₁.lower Y1).append t
  refine ⟨d₁ + d₂, kk', tr, ?_, ?_, ?_⟩
  · rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hx <;> rw [h2] at hy <;>
      push_cast at hx hy ⊢ <;> omega
  · rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hx <;> rw [h2] at hy <;>
      push_cast at hx hy ⊢ <;> omega
  · push_cast at hτ ⊢; omega

/-- **`Leaf_jointtrace.SmallerFirst`, PROVED UNDER `SmallEdge` and
`Leaf_limitcell2.LimitTrace`.** The smaller reset at the old a (`S3Amplify.reset_smaller`) gains
`K₁ ≥ 2K − s + 2` and `K₁ − s₁ ≥ K − s + 4`; this funds rule 1 on a; rule 1's margins then pay
both margins at column k+1 and τ + 1. -/
theorem smallerFirst (se : SmallEdge) (lt : Leaf_limitcell2.LimitTrace) : SmallerFirst := by
  intro P v X V r n D l H k data Y kk st fr S sm
  rcases st.sides with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact smaller_arms se lt data st fr S sm (Or.inl ⟨rfl, rfl⟩) hA hB S.dV S.dX
  · exact smaller_arms se lt data st fr S sm (Or.inr ⟨rfl, rfl⟩) hA hB S.dX S.dV

/-- `SmallerFirst` from `LeafLimitCell2`'s split of the limit change (`FixedTrace`, `ResetTrace`). -/
theorem smallerFirst_split (se : SmallEdge) (fixed : Leaf_limitcell2.FixedTrace)
    (reset : Leaf_limitcell2.ResetTrace) : SmallerFirst :=
  smallerFirst se (Leaf_limitcell2.limitTrace fixed reset)

/-- **`Leaf_jointlanding.JointTrace`** with case 1 discharged. -/
theorem jointTrace (se : SmallEdge) (lt : Leaf_limitcell2.LimitTrace)
    (amp : Leaf_jointtrace.PairAmp) (wit : Leaf_jointtrace.Witness) (nr : Leaf_jointtrace.NoRun)
    (sr : Leaf_jointtrace.ShortRun) (h3 : Leaf_jointtrace.ThreeShifts) :
    Leaf_jointlanding.JointTrace :=
  Leaf_jointtrace.jointTrace (smallerFirst se lt) amp wit nr sr h3

/-- **`CWDouble.JointMove`** with case 1 discharged. -/
theorem jointMove (se : SmallEdge) (lt : Leaf_limitcell2.LimitTrace)
    (amp : Leaf_jointtrace.PairAmp) (wit : Leaf_jointtrace.Witness) (nr : Leaf_jointtrace.NoRun)
    (sr : Leaf_jointtrace.ShortRun) (h3 : Leaf_jointtrace.ThreeShifts) : CWDouble.JointMove :=
  Leaf_jointtrace.jointMove (smallerFirst se lt) amp wit nr sr h3

#print axioms clock_pos
#print axioms margins
#print axioms same_core
#print axioms smaller_arms
#print axioms smallerFirst
#print axioms smallerFirst_split
#print axioms jointTrace
#print axioms jointMove

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_jointsmaller
