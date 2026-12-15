-- `LeafChangedWitness`: `LeafDispShape`'s open input `ChangedWitness`, proved with no hypothesis.
module

public import Fusible.LeafDispShape
public import Fusible.LeafLargerWitness

@[expose] public section

/-!
# ChangedWitness: case 1 at a fixed positive lag

`Leaf_dispshape.ChangedWitness` is FixedWalk's conclusion when arm x stays the larger side, the lag
is positive and unchanged, and the first witness changes (`m1.N ≠ m.N`). The argument
handles it by the larger estimate: the new witness is at most α, `I = 0`, round the witness up
to α, amplify to α, transport on grid `m_A`.

* **A changed first witness lies at or below α (`witness_le`).** `First b a N` says N is the least
  stage-b point above a. With `a' < α` and the same base, if `N' > α` then `N'` is also the least
  stage-b point above α, so `N' = N`. Hence `N' ≠ N` gives `a' < N' ≤ α` ("N(b,a') ≤ a").
* **The larger-reset facts (`changed_facts`).** With that witness, the argument of
  `Leaf_largerwitness.largerWitness` runs unchanged: `I = 0` (a nonempty run ends at or above α and
  holds no infinite point, `no_rank_in_run`), and α has stage b
  (`S3Transport.stage_round_up_to_grid_roof`).
* **The band (`changed_band`).** `0 < s` is given, so `T^s α ≥ 15/8` by `AmplifyExit`'s
  `last_step`; the base is 1 or at least 5/4 (`limit_band`). Same proof as `ampBand`.
* **The gain (`changedWitness`).** `LeafResetGain`'s larger branch (amplification `amplify_priced`,
  `BottomTransport.transport`, `ofLargerGen`) gives `Gain false false K s K' s' 0`, i.e.
  `K + 2 + s' ≤ K' + s`; with `s' = s` this is `K + 2 ≤ K'` ("K' − s' ≥ K − s + (K − m_A)
  + 2"). The trace is nonempty because `Y' ≤ α < Y` and distinct points have distinct cells.

Nothing is restated: states are `CWDouble.Mid`, the binders are `Leaf_descent.AtShift`.
-/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_changedwitness
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (k0 baseOf)
open CWDouble (Mid Cond)
open Leaf_onemove (clx xcore)
open Leaf_limitcell2 (XLowered mx_eq my_eq)
open Leaf_resetsplit (Gain)
open S3Project (Projection Lag First)
noncomputable section

/-! ## The changed witness lies at or below α -/

/-- **A changed first witness lies at or below the old core** ("N(b,a') ≤ a"). If the
first stage-b point above `a' < α` is not the first one above α, it is at most α. -/
theorem witness_le {b : OmegaBase} {a' α N N' : ℚ} (lt : a' < α)
    (f : First b α N) (f' : First b a' N') (ne : N' ≠ N) : N' ≤ α := by
  by_contra h
  push Not at h
  exact ne (S3Project.First.unique ⟨h, f'.2.1, fun y ay sy => f'.2.2 y (lt.trans ay) sy⟩ f)

/-- Distinct occupied points have ordered cells (as `Leaf_roofstages.cellR_lt_cellR`). -/
theorem cell_lt_cell {a z : ℚ} (fa : IsFusible a) (fz : IsFusible z) (lt : a < z)
    (i j : ℕ) : cellR a i < cellR z j := by
  have sl : a + gapOf a ≤ z := by
    by_contra! h
    exact (succ_eq fa).2 z fz ⟨lt, h⟩
  have g1 : 0 < gapOf a / 2^i := div_pos (gapOf_pos a) (by positivity)
  have g2 : gapOf z / 2^j ≤ gapOf z :=
    div_le_self (gapOf_pos z).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))
  unfold cellR
  linarith

/-! ## The case-1 facts -/

/-- **Case 1's larger-reset facts.** Arm x larger before and after, the first
witness changed: `I = 0`, `N(b,a') ≤ α`, and α has stage at least b. Exactly the conclusion of
`Leaf_resetgain.LargerWitness`, from `m1.N ≠ m.N` instead of a lag change. -/
theorem changed_facts {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    {gy : ℕ} {R R1 : ℚ} (m : Mid P v x y k gy (k+1) R) (m1 : Mid P v x y (k+1) gy (k+1) R1)
    (low : XLowered m m1) (hm : m.flip = false) (hm1 : m1.flip = false) (hN : m1.N ≠ m.N) :
    m1.jx = 0 ∧ m1.N ≤ m.cA.core ∧ OrderedOmegaDerivative (baseOf m1.cB) m.cA.core := by
  have ih := data.ih
  obtain ⟨bb, hj1, nx, below, aP, gα, cl⟩ :=
    Leaf_largerwitness.setting data hk kl arms m m1 low hm hm1
  have fα : First (baseOf m1.cB) m.cA.core m.N := by rw [bb]; exact m.proj.2.1
  have wα : m1.N ≤ m.cA.core := witness_le below fα m1.proj.2.1 hN
  have aw : m1.cA.core < m1.N := m1.proj.2.1.1
  have sw : OrderedOmegaDerivative (baseOf m1.cB) m1.N := m1.proj.2.1.2.1
  -- I = 0: a nonempty run ends at or above α and holds no infinite point
  have I0 : m1.cA.j = 0 := by
    by_contra hI
    have rc := m1.cA.run_clock (Nat.pos_of_ne_zero hI)
    rw [cl] at rc
    have e := Splits.sj_c m1.cA.core m1.cA.j
    have bl : bit (clx m - 1) ≤ 1 / 2 ^ (hmax m1.cA.core + m1.cA.j) := Theorem6.bit_le (by omega)
    have top : m.cA.core ≤ m1.cA.core + 2 * gapOf m1.cA.core := by linarith
    exact Leaf_largerwitness.no_rank_in_run m1.cA.limit (WalkAdapter.core_one m1.cA) aw
      (wα.trans top) sw.infinite
  have a' : m1.cA.core = m.cA.core - bit (clx m - 1) := by
    rw [← nx, I0]; simp [Splits.sj]
  refine ⟨by rw [hj1]; exact I0, wα, ?_⟩
  -- round the new witness up to α
  exact S3Transport.stage_round_up_to_grid_roof ih (baseOf m1.cB) gα (by linarith)
    (by rw [← a']; exact aw) wα sw

/-- **Case 1's band.** At positive lag `T^s α ≥ 15/8` (`AmplifyExit`'s `last_step`
from `T^{s−1} α ≥ b+1 ≥ 2`), and the limit base is 1 or at least 5/4. -/
theorem changed_band {P v x y : ℚ} {k gy : ℕ} {R : ℚ} (m : Mid P v x y k gy (k+1) R)
    (spos : 0 < m.s) :
    15/8 ≤ T^[m.s] m.cA.core ∧ ((baseOf m.cB).val = 1 ∨ 5/4 ≤ (baseOf m.cB).val) := by
  refine ⟨?_, Leaf_largerwitness.limit_band m.cB.limit (WalkAdapter.core_one m.cB)⟩
  have lagα := m.proj.1
  obtain ⟨t, ht⟩ : ∃ t, m.s = t + 1 := ⟨m.s - 1, by omega⟩
  rw [ht, Function.iterate_succ_apply']
  apply Leaf_amplifyexit.last_step
  have := lagα.2 t (by omega)
  have := (baseOf m.cB).2.2
  linarith

/-! ## ChangedWitness -/

/-- **`Leaf_dispshape.ChangedWitness`, proved.** In case 1 (x larger
before and after, positive fixed lag, changed witness) the larger estimate gives a trace
from the visited cell to the new midpoint's cell with `K' ≥ K + 2`. -/
theorem changedWitness : Leaf_dispshape.ChangedWitness := by
  intro k P v X V r n D l H data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond R1 m1
    low hs hfl
  intro hm hm1 spos hN
  obtain ⟨I0, Nα, wα⟩ := changed_facts data hk kl arms m m1 low hm hm1 hN
  obtain ⟨lo, core⟩ := changed_band m spos
  -- from here on: `LeafResetGain`'s larger branch (Leaf_resetgain.resetGain)
  obtain ⟨c2, b2, gα⟩ := Leaf_resetgain.old_clock data hk kl arms m
  obtain ⟨mx1, my2⟩ := Leaf_resetsplit.cond_low j0 cond
  have ex := mx_eq m
  have ih := data.ih
  have fa : IsFusible m.cA.core := m.cA.limit.1
  obtain ⟨aP, NP⟩ := Leaf_resetgain.mid_N_le data m
  have hK' : m.K = hmax ((m.cA.core + m.N) / 2) + 1 + kk := by rw [hY]; exact hK
  have ey := my_eq m
  rw [hm] at ex ey
  simp only [cond_false] at ex ey
  obtain ⟨-, -, -, -, ea, -⟩ := Mid.arms_false m hm
  obtain ⟨-, -, -, -, ea1, -⟩ := Mid.arms_false m1 hm1
  have nx := low.2.1
  -- the new core a' = α − b_{m_A}, on grid m_A = clx m − 1 with α
  have a' : m1.cA.core = m.cA.core - bit (clx m - 1) := by
    rw [← ea1, ← ea, ← nx, I0]; simp [Splits.sj]
  have gα' : EnxLimit.Grid m.cA.core (clx m - 1) := by rw [← ea]; exact gUp gα (by omega)
  have ga' : EnxLimit.Grid m1.cA.core (clx m - 1) := by
    rw [a']; exact gSub gα' (ColumnWalkCore.gbit le_rfl)
  -- the base b on grid m_B − 1
  have hcy := Leaf_limitcell2.y_clock m m1
  have cB1 : S3Core.clock (k+1) m1.cB.p m1.cB.i = clx m.swap := by
    rw [← hcy]; unfold clx
    show _ = (bif (!m1.flip) then S3Core.clock (k+1) m1.cB.p m1.cB.i
      else S3Core.clock (k+1) m1.cA.p m1.cA.i)
    rw [hm1]; rfl
  have gb : EnxLimit.Grid (baseOf m1.cB).val (clx m.swap - 1) := by
    rw [← cB1]; exact Leaf_smalledge.core_grid m1.cB
  have cy1 : 1 ≤ clx m.swap := by rw [← cB1]; exact Leaf_jointsmaller.clock_pos m1.cB
  have tr := BottomTransport.transport ih (baseOf m1.cB) m1.cA.limit.1 fa
    (Leaf_resetgain.base_le m1.proj) (by linarith) wα m1.proj Nα ga' gα' gb
  -- the amplification to α at K₁ ≥ 2K − s + 2
  have unit : (baseOf m.cB).val = 1 → T^[m.s] m.cA.core < 2 := fun h => by
    have := m.proj.1.1; rw [h] at this; linarith
  have grid : EnxLimit.Grid (S^[0] m.cA.core) (hmax ((m.cA.core + m.N) / 2) + kk) := by
    have gα2 : EnxLimit.Grid m.cA.core (clx m - 2) := by rw [← ea]; exact gα
    simp only [Function.iterate_zero, id_eq]; exact gUp gα2 (by omega)
  obtain ⟨d₁, m₁, amp, gain⟩ :=
    Translate.amplify_priced ih fa m.proj NP m.cA.limit lo core unit 0 grid
  simp only [Function.iterate_zero, id_eq] at amp gain
  -- below α and above 1
  have bp := bit_pos (clx m - 1)
  have below : (m1.cA.core + m1.N) / 2 ≤ m.cA.core := by linarith
  have Y1 : 1 ≤ (m1.cA.core + m1.N) / 2 := by
    have := Leaf_resetgain.base_le m1.proj
    have := (baseOf m1.cB).2.2
    have := m1.proj.2.1.1
    linarith
  obtain ⟨d, kk', t, g⟩ := Leaf_resetgain.ofLargerGen amp gain tr below (by omega) (by omega) Y1
  -- the trace takes at least one step: Y' ≤ α < Y, so the two cells differ
  have d1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with dz | h
    · exfalso
      have e := t.at_end
      rw [dz] at e
      simp only [Function.iterate_zero, id_eq] at e
      have αN := m.proj.2.1.1
      have := cell_lt_cell m1.proj.2.2.2.2.2.1 m.proj.2.2.2.2.2.1 (by linarith) kk' kk
      linarith
    · exact h
  refine ⟨d, kk', ?_, ?_, d1⟩
  · rw [← hY]; exact t
  · rcases g with ⟨-, -, -, -, h2⟩ | ⟨h, -⟩
    · rw [hK', I0]; omega
    · simp at h

/-! ## Built into the consumers -/

/-- `Leaf_fixedtrace.FixedWalk`, now with no hypothesis. -/
theorem fixedWalk : Leaf_fixedtrace.FixedWalk := Leaf_dispshape.fixedWalk changedWitness

/-- `Leaf_limitcell2.FixedTrace`, now with no hypothesis. -/
theorem fixedTrace : Leaf_limitcell2.FixedTrace := Leaf_dispshape.fixedTrace changedWitness

/-- `Leaf_limitsplit.LimitCellSplit`, now with no hypothesis. -/
theorem limitCellSplit : Leaf_limitsplit.LimitCellSplit :=
  Leaf_largerwitness.limitCellSplit fixedTrace

/-- **Walk** with the fixed-lag trace and the reset inputs discharged. -/
theorem walk_leaves (iw : CWStart.InitialWalk) (joint : CWDouble.JointMove)
    (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) : Integration.Walk :=
  Leaf_largerwitness.walk_leaves iw fixedTrace joint hd atL

end

#print axioms witness_le
#print axioms cell_lt_cell
#print axioms changed_facts
#print axioms changed_band
#print axioms changedWitness
#print axioms fixedWalk
#print axioms fixedTrace
#print axioms limitCellSplit
#print axioms walk_leaves

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_changedwitness
