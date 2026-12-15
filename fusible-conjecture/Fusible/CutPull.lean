-- `CutPull`: the `Integration` slots MakeCut and Lower.
module

public import Fusible.Integration

@[expose] public section

/-! # `Integration.MakeCut` and `Integration.Lower`

* `lower_proved : LowerEdge → Integration.Lower`. The one hypothesis `LowerEdge` is
  a strengthening of the `lowerEq` bound in `Walk6.crossing_visits_Z`: after the
  suffix `δ` is removed, the crossing step is a lower equality (the required input
  shift equals `δ`) and the lowered input reaches the crossing chart's lower edge in
  `t` steps. From it, the cut bound `t'+M' < C'` is derived here by the
  argument's digit comparison, and the shift bound is its `≤` half.
* `makeCut_proved : CutCells → Integration.MakeCut`. The one hypothesis `CutCells` is
  the cell construction: translate first cell, second
  cell `a+1+ρ` with `0<ρ<b_{f₁+1}`, the limit `Z` on grids `f₁` and `j*`, the cut `C'`
  with its stage and the two cases. The fields `ih`, `below`, `old`, `pos`, `wide`
  (via `PullBack.gap_exceeds_two_rho`), `rise` and `delta`
  are derived here.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.L_cutpull
open FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
noncomputable section

/-- **Hypothesis (`LowerEdge`).** Same antecedents as `Integration.Lower`.
After removing `δ`, the crossing step is a lower equality: the input shift that moves the
step-`t` departure onto the chart's lower edge, `2^{-(t+1)}(w' - (z' - b_{M'}))`, equals `δ`,
and the lowered input `R+(ξ-δ)` reaches that lower edge `cellR z' i'` in `t` actual steps. -/
def LowerEdge : Prop := ∀ {P V R θ ξ Z a ρ δ : ℚ} {H k p q j t : ℕ},
  Integration.Cut P V R θ ξ Z a ρ δ H k p q j →
  ∀ e : StrictRankEdge (T^[t+1] (R+ξ)) (T^[t] (R+ξ)),
  let w := T^[t+1] (R+ξ) - 1
  t+1 ≤ q → Z ≤ e.base → a+ρ ≤ w → w < Z →
  bit (t+1)*(e.base-w) < bit (t+1+e.scale) →
  bit q*(Z-a-ρ) ≤ bit (t+1)*(e.base-w) → bit p*(Z-a) < bit q*(Z-a-ρ) →
  bit (t+1)*(w-(e.base-bit e.scale)) = δ ∧
    CellTrace 1 (R+(ξ-δ)) t (cellR e.base e.idx)

/-- **Cut bound by digits.** If the removed suffix
`δ = 2^{-p*}(b_{j*}-(Z-a))` equals the lower-equality shift at a crossing chart of scale
`M'` at step `t' = t+1`, and `2^{-p*}(Z-a) < 2^{-q*}(Z-a-ρ) ≤ 2^{-t'}(z'-w')`, then
`t'+M' < C' = p*+j*`. -/
theorem cut_bound {Z a ρ δ w z : ℚ} {p q j t M : ℕ}
    (delta : δ = bit p*(bit j-(Z-a)))
    (eq : bit (t+1)*(w-(z-bit M)) = δ)
    (b2 : bit q*(Z-a-ρ) ≤ bit (t+1)*(z-w)) (b3 : bit p*(Z-a) < bit q*(Z-a-ρ)) :
    t+1+M < p+j := by
  rw [PullBack.delta_cut] at delta
  have sc : bit (t+1)*(w-(z-bit M)) = bit (t+1+M) - bit (t+1)*(z-w) := by
    rw [PullBack.bit_add]; ring
  by_contra hle
  have le := bit_le (not_lt.mp hle)
  linarith

/-- **Lower, under `LowerEdge`.** -/
theorem lower_proved (edge : LowerEdge) : Integration.Lower := by
  intro P V R θ ξ Z a ρ δ H k p q j t u e w tq zb lo hi b1 b2 b3
  obtain ⟨eq, tr⟩ := edge u e tq zb lo hi b1 b2 b3
  exact ⟨cut_bound u.delta eq b2 b3, eq.le, tr⟩

/-- **Hypothesis.** Same antecedents as `Integration.MakeCut`.
The cell construction: the first cell of the source is a translate (`StrictLag … p a 0`),
the second input reaches `a+1+ρ` in `q < p` strict steps with `0 < ρ < b_{f₁+1}` and `a` on
grid `f₁`; the cut gives a limit `Z > a` on grids `f₁` and `j*` with `Z - a < b_{j*}` and
`Z+1 ≤ R+ξ`; the lowered second input `R+(ξ-δ)` is on grid `C' = p*+j*` with stage at least
`Z`; and case 1 (`C' < k`, iterate) or case 2 (`C' = H`, `ξ = δ`, Visit B data) holds. -/
def CutCells : Prop := ∀ {C n K k l D : ℕ} {P v F g θ X V ξ : ℚ},
  Integration.Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = Integration.tail P v g n →
  Integration.Proper θ ξ (hmax g) k → 0 < ξ → InfiniteLeftRank (V-bit (hmax g)+ξ) →
  Integration.VisitA (V-bit (hmax g)+ξ) (ref P v n-θ+ξ) →
  ∃ (Z a ρ δ : ℚ) (f p q j : ℕ),
    StrictLag (V-bit (hmax g)+ξ) p a 0 ∧
    InteriorPrefix (ref P v n-θ+ξ) q (a+1+ρ) ∧ q < p ∧
    EnxLimit.Grid a f ∧ 0 < ρ ∧ ρ < bit (f+1) ∧
    EnxLimit.Grid Z f ∧ a < Z ∧ Limit Z ∧ EnxLimit.Grid Z j ∧ Z-a < bit j ∧
    Z+1 ≤ ref P v n-θ+ξ ∧
    δ = bit p*(bit j-(Z-a)) ∧
    EnxLimit.Grid (ref P v n-θ+(ξ-δ)) (p+j) ∧
    (∃ b : OmegaBase, b.val = Z ∧ OrderedOmegaDerivative b (ref P v n-θ+(ξ-δ))) ∧
    ((p+j < k ∧ Integration.Proper θ (ξ-δ) (hmax g) (p+j) ∧
        InfiniteLeftRank (V-bit (hmax g)+(ξ-δ)) ∧
        ∃ i, j = hmax Z+1+i ∧ CellTrace 1 (V-bit (hmax g)+(ξ-δ)) (p-1) (cellR Z i)) ∨
      (p+j = hmax g ∧ ξ = δ ∧ (∃ A i, StrictLag (V-bit (hmax g)) p A i) ∧
        ∃ b : OmegaBase, b.val = Z ∧ OrderedOmegaDerivative b V))

/-- **MakeCut, under `CutCells`.** -/
theorem makeCut_proved (cells : CutCells) : Integration.MakeCut := by
  intro C n K k l D P v F g θ X V ξ z h eq proper pos inf visit
  obtain ⟨Z, a, ρ, δ, f, p, q, j, source, target, order, ga, rise, ρlt, gZf, aZ, lim, gZ,
    small, top, delta, aligned, stage, cases⟩ := cells z h eq proper pos inf visit
  obtain ⟨gap, two⟩ := PullBack.gap_exceeds_two_rho ga gZf aZ ρlt
  have ξθ := proper.2.2.2.1
  have below : ref P v n - θ + ξ < P := by linarith [h.ref_lt]
  exact ⟨Z, a, ρ, δ, p, q, j,
    { ih := h.failed.ih
      below := below
      aligned := aligned
      stage := stage
      old := proper
      pos := pos
      source := source
      target := target
      order := order
      lim := lim
      grid := gZ
      small := small
      wide := by linarith
      rise := rise
      top := top
      delta := delta
      cases := cases }⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB.L_cutpull

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_cutpull.cut_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_cutpull.lower_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_cutpull.makeCut_proved
