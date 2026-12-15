-- `LeafLimitTrace`: case 1 of the joint trace (`Leaf_jointtrace.SmallerFirst`)
-- on the split form of rule 1: `LeafLimitCell2`'s `FixedTrace` (fixed lag)
-- and `LeafResetSplit`'s `ResetTraceSplit` (the resets), with no `LimitTrace`.
module

public import Fusible.LeafSmallEdge
public import Fusible.LeafResetSplit
public import Fusible.LeafTwoArmWalk

@[expose] public section

/-! `LeafSmallEdge` proved `SmallerFirst` under `LeafLimitCell2`'s `LimitTrace`, which `LeafLimitCell2` builds
from `FixedTrace` and the old `ResetTrace` (τ+2 for every reset, flagged overstrong). Case 1
calls rule 1 only once, on the intermediate state after the smaller reset, and that state is
funded through `Cond`'s second clause: moving margin ≥ 0 and other margin ≥ −1 (arm y's margin
there is at least 2). So only the branch `−1 ≤ my` of rule 1 is used, and in that branch
`ResetTraceSplit` pays τ+2 and the restored exception.

* `LimitTraceHi`: `LimitTrace` with the extra premise `−1 ≤ m.my`.
* `limitTraceHi`: `FixedTrace` and `ResetTraceSplit` give it (`LeafLimitCell2`'s case split; the
  fixed branch is `LeafLimitCell2`'s `fixed_pays`, the reset branch is the split form's strong clause).
* `smaller_arms`, `smallerFirst`: `LeafSmallEdge`'s case-1 composition, verbatim except that it calls
  `LimitTraceHi` with the funding fact `−1 ≤ m.my`.
* `smallerFirst_chain`: the same from `LeafTwoArmWalk`'s `FixedChain` and `LeafResetSplit`'s `ResetGain`.

Nothing is restated: `interMid`, `frMid`, `margins`, `same_core`, `clock_pos` (`LeafJointSmaller`),
`smallEdgeGap`, `reset_smaller_gap` (`LeafSmallEdge`), `fixed_pays`, `lowered`, `y_clock`
(`LeafLimitCell2`) are imported. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limittrace
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le)
open ColumnWalkCore (State Visit roof refAt k0 baseOf liftCore clock_lift)
open CWDouble (Mid Cond)
open Leaf_jointlanding (Lowered)
open Leaf_jointtrace (Setup Smaller Goal SmallerFirst)
open Leaf_limitcell2 (XLowered revisit visitOf FixedTrace LimitTrace)
open Leaf_resetsplit (ResetTraceSplit ResetGain)
noncomputable section

/-! ## Rule 1 in the branch −1 ≤ my -/

/-- **Rule 1 when the other margin is at least −1**.
Exactly `LeafLimitCell2`'s `LimitTrace` with the extra premise `−1 ≤ m.my`. -/
def LimitTraceHi : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  ∀ {Y : ℚ} {kk : ℕ}, R = cellR Y kk → (m.cA.core + m.N) / 2 = Y → m.K = hmax Y + 1 + kk →
    m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey → -1 ≤ m.my →
  ∀ {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1), XLowered m m1 →
  ∃ (d kk' : ℕ) (t : CellTrace 2 R d (cellR ((m1.cA.core + m1.N) / 2) kk')),
    m.mx + 1 ≤ (revisit m1 (visitOf (v := v) t)).mx ∧
    (1 ≤ (revisit m1 (visitOf (v := v) t)).mx ∨
      S3Core.Eligible (revisit m1 (visitOf (v := v) t)).ex) ∧
    m.my + 1 ≤ (revisit m1 (visitOf (v := v) t)).my ∧
    m.τ + 2 ≤ (revisit m1 (visitOf (v := v) t)).τ

/-- `LimitTraceHi` is a weakening of `LimitTrace`. -/
theorem hi_of_limitTrace (lt : LimitTrace) : LimitTraceHi := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond _ R1 m1
    low
  exact lt data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low

/-- **`LimitTraceHi` from the split form.** Fixed lag: `LeafLimitCell2`'s `fixed_pays` (as in its
`limitTrace`). Reset: `ResetTraceSplit`'s strong clause, which applies since `−1 ≤ my`. -/
theorem limitTraceHi (fixed : FixedTrace) (reset : ResetTraceSplit) : LimitTraceHi := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond my1 R1 m1
    low
  by_cases hf : m1.s = m.s ∧ (m1.flip = m.flip ∨ m.s = 0)
  · obtain ⟨d, kk', t, hK', hd, run⟩ :=
      fixed data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hf.1 hf.2
    refine ⟨d, kk', t, ?_⟩
    have mx1 : -1 ≤ m.mx := (Leaf_resetsplit.cond_low j0 cond).1
    have hjy : (revisit m1 (visitOf (v := v) t)).jy = m.jy := (CWDouble.y_stable m _).1
    obtain ⟨a, b, c, e⟩ := Leaf_limitcell2.fixed_pays m (revisit m1 (visitOf (v := v) t)) hf.1
      hf.2 low.2.2 (Leaf_limitcell2.y_clock m _) hjy j0 d0 hK'
      (show (1 : ℤ) ≤ (d : ℤ) by exact_mod_cast hd) mx1 run
    exact ⟨a, Or.inl b, c, e⟩
  · obtain ⟨d, kk', t, hx, hy, -, hi⟩ :=
      reset data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hf
    exact ⟨d, kk', t, hx, (hi my1).1, hy, (hi my1).2⟩

/-! ## Case 1 of the joint trace

`LeafSmallEdge`'s `smaller_arms`, with `LimitTrace` replaced by `LimitTraceHi`. The only change is
that the funding step names its two facts (`mx0`, `my1`) and passes `my1` to rule 1. -/

/-- **Case 1 for a fixed naming of the arms**, under `LimitTraceHi`. -/
theorem smaller_arms (lt : LimitTraceHi)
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
  obtain ⟨hcore, hj⟩ := Leaf_jointsmaller.same_core lowc lowy
  have hb : baseOf c = baseOf cy := Subtype.ext hcore
  rw [hb] at pr
  -- step 1: the smaller reset (S3Amplify.reset_smaller)
  obtain ⟨lag, x', Y', E, G, L, bp, xE, EY, gE, gnew, fit, gap⟩ := Leaf_smalledge.smallEdgeGap data st fr S cy lowy pr hs
  have cl := Leaf_jointtrace.clocks S
  have mA : st.mA = S3Core.clock k st.cA.p st.cA.i := rfl
  have mB : st.mB = S3Core.clock k st.cB.p st.cB.i := rfl
  have pB := Leaf_jointsmaller.clock_pos st.cB
  have hK := S.hK
  have sK : st.s ≤ hmax Y + 1 + kk := by omega
  have fnew : IsFusible ((st.cA.core + N₁) / 2) := pr.2.2.2.2.2.1
  obtain ⟨d₁, m₁, t₁, g1, g2⟩ := Leaf_smalledge.reset_smaller_gap (s' := s₁) L bp xE EY gE fnew gnew fit gap sK
    (by omega)
  -- the intermediate walk state (a on grid k, b' on grid k+1)
  have ord : cy.stage ≤ st.cA.stage := by
    have := bit_pos (S3Core.clock k st.cB.p st.cB.i)
    have := st.order
    rw [lowy.2.1]; linarith
  let m := Leaf_jointsmaller.interMid hA hBy st.cA cy ord pr m₁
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
  -- arm y's margin is at least 2 here, so the reset branch is in its strong clause (my ≥ −1)
  have mx0 : 0 ≤ m.mx := by rw [mx_e]; push_cast; omega
  have my1 : -1 ≤ m.my := by rw [my_e]; push_cast; omega
  have cond : Cond m.jx m.jy m.mx m.my m.ex m.ey := Or.inr (Or.inl ⟨j0, mx0, my1⟩)
  -- step 2: rule 1 on arm x, in the branch my ≥ −1 (`LimitTraceHi`)
  let m1 := Leaf_jointsmaller.frMid (P := P) (v := v) arms fr
  have xl := Leaf_limitcell2.lowered data S.k0k kl arms dx m j0 m1
  obtain ⟨d₂, kk', t, hx, -, hy, hτ⟩ := lt data S.k0k kl arms dx (Or.inr rfl) m
    (by show ((0 : ℕ) : ℤ) = 0; simp) rfl rfl rfl j0 cond my1 m1 xl
  have eA : (Leaf_limitcell2.revisit m1 (Leaf_limitcell2.visitOf (v := v) t)).A0 =
      ((hmax fr.Y + 1 + kk' : ℕ) : ℤ) - (S3Core.clock (k+1) fr.cA.p fr.cA.i : ℕ) - fr.cB.j := rfl
  have eB : (Leaf_limitcell2.revisit m1 (Leaf_limitcell2.visitOf (v := v) t)).B0 =
      ((hmax fr.Y + 1 + kk' : ℕ) : ℤ) - fr.s - (S3Core.clock (k+1) fr.cB.p fr.cB.i : ℕ) -
        fr.cA.j := rfl
  have eτ : (Leaf_limitcell2.revisit m1 (Leaf_limitcell2.visitOf (v := v) t)).τ =
      (d₂ : ℤ) + ((hmax fr.Y + 1 + kk' : ℕ) : ℤ) - ((k+1 : ℕ) : ℤ) - fr.cA.j - fr.cB.j := rfl
  have hm := Leaf_jointsmaller.margins (Leaf_limitcell2.revisit m1 (Leaf_limitcell2.visitOf (v := v) t))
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

/-- **`Leaf_jointtrace.SmallerFirst`, PROVED UNDER `LimitTraceHi`.** -/
theorem smallerFirst (lt : LimitTraceHi) : SmallerFirst := by
  intro P v X V r n D l H k data Y kk st fr S sm
  rcases st.sides with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact smaller_arms lt data st fr S sm (Or.inl ⟨rfl, rfl⟩) hA hB S.dV S.dX
  · exact smaller_arms lt data st fr S sm (Or.inr ⟨rfl, rfl⟩) hA hB S.dX S.dV

/-- **`SmallerFirst` from the split form of rule 1:** `LeafLimitCell2`'s `FixedTrace` and
`LeafResetSplit`'s `ResetTraceSplit`. No `LimitTrace`, no old `ResetTrace`. -/
theorem smallerFirst_split (fixed : FixedTrace) (reset : ResetTraceSplit) : SmallerFirst :=
  smallerFirst (limitTraceHi fixed reset)

/-- **`SmallerFirst` from chain-level and gain-level inputs:** `LeafTwoArmWalk`'s `FixedChain`
(arithmetic on bases) and `LeafResetSplit`'s `ResetGain` (the gains). -/
theorem smallerFirst_chain (fc : Leaf_twoarmwalk.FixedChain) (rg : ResetGain) : SmallerFirst :=
  smallerFirst_split (Leaf_twoarmwalk.fixedTrace fc) (Leaf_resetsplit.resetSplit rg)

/-- **`Leaf_jointlanding.JointTrace`** with case 1 from `FixedChain`, `ResetGain`. -/
theorem jointTrace (fc : Leaf_twoarmwalk.FixedChain) (rg : ResetGain)
    (amp : Leaf_jointtrace.PairAmp) (wit : Leaf_jointtrace.Witness) (nr : Leaf_jointtrace.NoRun)
    (sr : Leaf_jointtrace.ShortRun) (h3 : Leaf_jointtrace.ThreeShifts) :
    Leaf_jointlanding.JointTrace :=
  Leaf_jointtrace.jointTrace (smallerFirst_chain fc rg) amp wit nr sr h3

/-- **`CWDouble.JointMove`** with case 1 from `FixedChain`, `ResetGain`. -/
theorem jointMove (fc : Leaf_twoarmwalk.FixedChain) (rg : ResetGain)
    (amp : Leaf_jointtrace.PairAmp) (wit : Leaf_jointtrace.Witness) (nr : Leaf_jointtrace.NoRun)
    (sr : Leaf_jointtrace.ShortRun) (h3 : Leaf_jointtrace.ThreeShifts) : CWDouble.JointMove :=
  Leaf_jointtrace.jointMove (smallerFirst_chain fc rg) amp wit nr sr h3

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limittrace

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limittrace.hi_of_limitTrace
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limittrace.limitTraceHi
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limittrace.smaller_arms
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limittrace.smallerFirst
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limittrace.smallerFirst_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limittrace.smallerFirst_chain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limittrace.jointTrace
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limittrace.jointMove
