module

public import Fusible.Leaves6
public import Fusible.LeafLimitSplit
public import Fusible.LeafLimitCell2
public import Fusible.LeafDatum
public import Fusible.WalkApi

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaves7
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0)
open CWDouble (Mid Cond)
open Leaf_onemove (clx xcore)
open Leaf_limitcell2 (revisit visitOf XLowered)
noncomputable section

/-! ## The limit change with ResetTraceS

`LeafLimitSplit`'s slot `LimitCellSplit` asks τ+2 and the restored moving exception only when
the other margin is at least −1. `LeafLimitCell2`'s `ResetTrace` asks them for
every reset, Cond's third case included (my = −2), where the stronger bound does not follow.
`ResetTraceS` is `ResetTrace` with its conclusion split the same way: τ+1 always, τ+2 and the
restored exception only when `-1 ≤ m.my`. One copy of `revisit`/`visitOf` is used (`LeafLimitCell2`'s;
`LeafLimitSplit`'s copies are the same definitions and are not referenced here).

`LimitCellSplit` is proved directly from `FixedTrace` and `ResetTraceS` with `LeafLimitCell2`'s proved
`newMid`, `lowered` and `fixed_pays`. `LeafLimitSplit`'s own route (`LimitCellMain`, `NewFrame`,
`ExcFixed`, `ExcReset`) is not used: its `ExcFixed`/`ExcReset` quantify over every new state with
x's clock kept, while `FixedTrace`/`ResetTrace` are asked only at states with `XLowered`, so they
do not imply ExcFixed/ExcReset as stated. -/

/-- **Named input: the resets, split form.** `LeafLimitCell2`'s
`ResetTrace` with τ+2 and the restored moving exception asked only when the other margin is at
least −1. -/
def ResetTraceS : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  ∀ {Y : ℚ} {kk : ℕ}, R = cellR Y kk → (m.cA.core + m.N) / 2 = Y → m.K = hmax Y + 1 + kk →
    m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∀ {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1), XLowered m m1 →
    ¬ (m1.s = m.s ∧ (m1.flip = m.flip ∨ m.s = 0)) →
  ∃ (d kk' : ℕ) (t : CellTrace 2 R d (cellR ((m1.cA.core + m1.N) / 2) kk')),
    m.mx + 1 ≤ (revisit m1 (visitOf t)).mx ∧
    m.my + 1 ≤ (revisit m1 (visitOf t)).my ∧ m.τ + 1 ≤ (revisit m1 (visitOf t)).τ ∧
    (-1 ≤ m.my → (1 ≤ (revisit m1 (visitOf t)).mx ∨ S3Core.Eligible (revisit m1 (visitOf t)).ex) ∧
      m.τ + 2 ≤ (revisit m1 (visitOf t)).τ)

/-- `ResetTraceS` is weaker than `LeafLimitCell2`'s `ResetTrace`. -/
theorem resetTraceS_of (h : Leaf_limitcell2.ResetTrace) : ResetTraceS := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond R1 m1 low hf
  obtain ⟨d, kk', t, a, b, c, e⟩ := h data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hf
  exact ⟨d, kk', t, a, c, by omega, fun _ => ⟨b, e⟩⟩

/-- **`LimitCellSplit`, PROVED UNDER `FixedTrace` and `ResetTraceS`.**
The new state (`newMid`) with its lowered x core (`lowered`); with the lag kept, `LeafLimitCell2`'s
`fixed_pays` pays every demand in every case of Cond; otherwise the split reset trace. -/
theorem limitCellSplit_of (fixed : Leaf_limitcell2.FixedTrace) (reset : ResetTraceS) :
    Leaf_limitsplit.LimitCellSplit := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 ⟨kk, hR, hK⟩ j0 cond
  obtain ⟨R1, ⟨m1⟩⟩ := Leaf_limitcell2.newMid data hk kl arms hgy m
  have low := Leaf_limitcell2.lowered data hk kl arms dx m j0 m1
  by_cases hf : m1.s = m.s ∧ (m1.flip = m.flip ∨ m.s = 0)
  · obtain ⟨d, kk', t, hK', hd, run⟩ :=
      fixed data hk kl arms dx hgy m d0 hR rfl hK j0 cond m1 low hf.1 hf.2
    have mx1 : -1 ≤ m.mx := by
      rcases cond with h | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
      · omega
      · omega
      · omega
      · exact h
    have hjy : (revisit m1 (visitOf (v := v) t)).jy = m.jy := by
      obtain ⟨jy, -⟩ := CWDouble.y_stable m m1; exact jy
    obtain ⟨a, b, c, e⟩ := Leaf_limitcell2.fixed_pays m (revisit m1 (visitOf (v := v) t))
      hf.1 hf.2 low.2.2 (Leaf_limitcell2.y_clock m (revisit m1 (visitOf (v := v) t))) hjy j0 d0
      hK' (show (1 : ℤ) ≤ (d : ℤ) by exact_mod_cast hd) mx1 run
    exact ⟨revisit m1 (visitOf (v := v) t), show (0 : ℤ) ≤ (d : ℤ) by positivity, a, c,
      by omega, fun _ => ⟨Or.inl b, e⟩⟩
  · obtain ⟨d, kk', t, a, c, e, more⟩ :=
      reset data hk kl arms dx hgy m d0 hR rfl hK j0 cond m1 low hf
    exact ⟨revisit m1 (visitOf (v := v) t), show (0 : ℤ) ≤ (d : ℤ) by positivity, a, c, e, more⟩

/-- `Leaves5.OneLimitAt` from `LimitCellSplit` (it asks τ+1 only, in every case of Cond). -/
theorem oneLimitAt_of_split (split : Leaf_limitsplit.LimitCellSplit) : Leaves5.OneLimitAt := by
  intro P v X V r n D l H k data hk kD x y arms dx gy hgy R m re j0 cond
  obtain ⟨m', re', a, b, c, -⟩ :=
    Leaf_limitsplit.limitAt split data hk (lt_of_lt_of_le kD data.start) arms dx hgy m re j0 cond
  exact ⟨m', re', a, b, c⟩

/-- **Column walk** with the limit side as `LimitCellSplit`: `HeadWalk`,
`LimitCellSplit`, `JointLanding` and `HeadAtL`. -/
theorem walk_leaves7 (hw : Leaf_initialwalk.HeadWalk) (split : Leaf_limitsplit.LimitCellSplit)
    (land : Leaf_jointmove.JointLanding) (atL : ColumnWalk2.HeadAtL) : Integration.Walk :=
  Leaves5.walk_leaves5 hw (Leaf_limitsplit.limitMoveCell split) (oneLimitAt_of_split split) land atL

/-! ## The cut: datum and `WalkApi` together

`LeafDatum` replaces `CaseCut` by `CaseCutT` (case 2 carries `StrictLag (V−b_H) p (Z−b_j) 0`).
`WalkApi` derives CaseCut's conjunct `Z+1 ≤ R+ξ` from its stage conjunct
(`caseCut_of_core`). `CaseCutCoreT` is `CaseCutT` without that conjunct; the derivation is the same
(it does not read the case split). -/

/-- **Named input: the cut construction with the case-2 datum.** `Leaf_datum.CaseCutT`
word for word without the conjunct `Z+1 ≤ ref P v n−θ+ξ`; equivalently `WalkApi`'s `CaseCutCore`
with case 2's `∃ A i, StrictLag (V−b_H) p A i` replaced by the datum `StrictLag (V−b_H) p (Z−b_j) 0`. -/
def CaseCutCoreT : Prop := ∀ {C n K k l D : ℕ} {P v F g θ X V ξ a ρ : ℚ} {f p q : ℕ},
  Integration.Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = Integration.tail P v g n →
  Integration.Proper θ ξ (hmax g) k → 0 < ξ → InfiniteLeftRank (V-bit (hmax g)+ξ) →
  Integration.VisitA (V-bit (hmax g)+ξ) (ref P v n-θ+ξ) →
  StrictLag (V-bit (hmax g)+ξ) p a 0 → InteriorPrefix (ref P v n-θ+ξ) q (a+1+ρ) → q < p →
  EnxLimit.Grid a f → p+f ≤ k → 0 < ρ → ρ < bit (f+1) →
  ∃ (Z : ℚ) (j : ℕ), IsFusible Z ∧ a < Z ∧ EnxLimit.Grid Z j ∧ j < f ∧ Z-a < bit j ∧
    (∃ b : OmegaBase, b.val = Z ∧
      OrderedOmegaDerivative b (ref P v n-θ+(ξ-bit p*(bit j-(Z-a))))) ∧
    ((hmax g ≤ p+j ∧ 0 ≤ ξ-bit p*(bit j-(Z-a)) ∧
        EnxLimit.Grid (ξ-bit p*(bit j-(Z-a))) (p+j) ∧
        InfiniteLeftRank (V-bit (hmax g)+(ξ-bit p*(bit j-(Z-a)))) ∧
        ∃ i, j = hmax Z+1+i ∧
          CellTrace 1 (V-bit (hmax g)+(ξ-bit p*(bit j-(Z-a)))) (p-1) (cellR Z i)) ∨
      (p+j = hmax g ∧ ξ = bit p*(bit j-(Z-a)) ∧ StrictLag (V-bit (hmax g)) p (Z-bit j) 0 ∧
        ∃ b : OmegaBase, b.val = Z ∧ OrderedOmegaDerivative b V))

/-- `CaseCutCoreT` is weaker than `CaseCutT`. -/
theorem coreT_of_caseCutT (cut : Leaf_datum.CaseCutT) : CaseCutCoreT := by
  intro C n K k l D P v F g θ X V ξ a ρ f p q N h hθ pr ξp inf vis lag pre qp ga pf ρ0 ρb
  obtain ⟨Z, j, fZ, aZ, gZ, jf, sm, -, stage, cases⟩ :=
    cut N h hθ pr ξp inf vis lag pre qp ga pf ρ0 ρb
  exact ⟨Z, j, fZ, aZ, gZ, jf, sm, stage, cases⟩

/-- **`CaseCutT` from `CaseCutCoreT`** (`WalkApi`'s `caseCut_of_core` argument):
`Leaf_loweredge.stage_floor` gives `Z+1 ≤ R+(ξ−δ)` with `δ > 0`. -/
theorem caseCutT_of_coreT (core : CaseCutCoreT) : Leaf_datum.CaseCutT := by
  intro C n K k l D P v F g θ X V ξ a ρ f p q N h hθ pr ξp inf vis lag pre qp ga pf ρ0 ρb
  obtain ⟨Z, j, fZ, aZ, gZ, jf, sm, stage, cases⟩ :=
    core N h hθ pr ξp inf vis lag pre qp ga pf ρ0 ρb
  refine ⟨Z, j, fZ, aZ, gZ, jf, sm, ?_, stage, cases⟩
  obtain ⟨b, bZ, ord⟩ := stage
  obtain ⟨_, _, _, ξθ, _⟩ := pr
  have δpos : 0 < bit p * (bit j - (Z - a)) := mul_pos (bit_pos p) (by linarith)
  have below : ref P v n - θ + (ξ - bit p * (bit j - (Z - a))) ≤ P := by
    linarith [h.ref_lt]
  have fl := Leaf_loweredge.stage_floor h.failed.ih below ord
  rw [bZ] at fl
  linarith

/-- **The cut with the datum**: `MakeCutT` under `CaseCutCoreT` only (FirstCells is
`WalkApi`'s `firstCells_proved`). -/
theorem makeCutT_of_coreT (core : CaseCutCoreT) : Leaf_datum.MakeCutT :=
  Leaf_datum.makeCutT_proved
    (Leaf_datum.cutCellsT_proved Leaf_walkapi.firstCells_proved (caseCutT_of_coreT core))

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaves7

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves7.resetTraceS_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves7.limitCellSplit_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves7.oneLimitAt_of_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves7.walk_leaves7
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves7.coreT_of_caseCutT
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves7.caseCutT_of_coreT
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves7.makeCutT_of_coreT
