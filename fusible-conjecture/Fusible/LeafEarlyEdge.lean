-- `LeafEarlyEdge`: discharges `Leaf_loweredge.EarlyEdge` by purity propagation.
module

public import Fusible.LeafLowerEdge
public import Fusible.PureChart

@[expose] public section

/-! # `Leaf_loweredge.EarlyEdge`

`LeafLowerEdge.lean:268–269` give the lowered trace `CellTrace 2 (R+(ξ-δ)) t D'` with
`D' = T^[t](R+ξ) - 2^t δ ≥ L`. If the lowered walk meets a pure cell (`Bottom`) at an earlier step
`s < t`, split the trace there (`trace_drop`); the occupied cell comes from `bottom_iff`, and
`Leaf_purechart.walk_cells` keeps the suffix on pure cells, so `D'` is `Bottom` (`end_bottom`).
If `D'` were strictly above `L`, the chart `e'` of `LeafLowerEdge.lean:285–287` makes `D'` a strict
chart point, which is not `Bottom` (`edge_interior`). So `D' = L`: `EarlyEdge` holds, and
`LowerEdge` (unchanged) needs no hypothesis. No stage restart is used.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_earlyedge
open FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
noncomputable section

/-- The suffix of a trace from step `s`. -/
theorem trace_drop {f x y : ℚ} {n : ℕ} (w : CellTrace f x n y) :
    ∀ s ≤ n, CellTrace f (T^[s] x) (n - s) y := by
  induction w with
  | nil x =>
    intro s hs
    obtain rfl : s = 0 := by omega
    exact CellTrace.nil x
  | @step x d y h tl ih =>
    intro s hs
    cases s with
    | zero => exact CellTrace.step h tl
    | succ s =>
      rw [Function.iterate_succ_apply, show d + 1 - (s+1) = d - s by omega]
      exact ih s (by omega)

/-- **Purity propagation.** A trace at or above 2 that meets a pure cell at some
step `s ≤ n` ends on a pure cell. -/
theorem end_bottom {x y : ℚ} {n s : ℕ} (w : CellTrace 2 x n y) (hs : s ≤ n)
    (hb : Bottom (T^[s] x)) : Bottom y := by
  obtain ⟨b, k, fb, eq⟩ := bottom_iff.mp hb
  have eq' : T^[s] x = cellR b k := eq
  have tl := trace_drop w s hs
  rw [eq'] at tl
  obtain ⟨c, m, fc, ec⟩ := Leaf_purechart.walk_cells fb tl (n - s) le_rfl
  rw [← tl.at_end, ec]
  exact cell_bottom fc m

/-- **EarlyEdge, proved.** After an earlier pure cell, the lowered walk still lands
on the crossing chart's lower edge. -/
theorem earlyEdge_proved : Leaf_loweredge.EarlyEdge := by
  intro P V R θ ξ Z a ρ δ H k p q j t u e w tq zb lo hi b1 b2 b3 hE
  obtain ⟨s, hs, hB⟩ := hE
  have δpos : 0 < δ := by
    rw [u.delta]; exact mul_pos (bit_pos p) (by linarith [u.small])
  have δlt : δ < bit (p+j) := by
    rw [u.delta, PullBack.delta_cut]
    linarith [mul_pos (bit_pos p) (show 0 < Z - a by linarith [u.wide, u.rise])]
  have cut := Leaf_loweredge.cut_bound_free u e tq b1 b2 b3
  obtain ⟨d, hd⟩ : ∃ d, q = t + d := ⟨q - t, by omega⟩
  have tgt : InteriorPrefix (R+ξ) (t+d) (a+1+ρ) := by rw [← hd]; exact u.target
  have pre := (StrictCharts.split tgt).1
  have gx : EnxLimit.Grid (R+ξ-δ) (p+j) := by
    rw [show R+ξ-δ = R+(ξ-δ) by ring]; exact u.aligned
  -- LeafLowerEdge.lean:268–269: the lowered trace and the alignment bound.
  obtain ⟨tr, ge⟩ := Leaf_loweredge.walk_lower pre e gx δpos.le δlt (by omega)
  rw [show R+ξ-δ = R+(ξ-δ) by ring] at tr
  rw [tr.at_end]
  by_contra ne
  obtain ⟨D', hD'⟩ : ∃ D', D' = T^[t] (R+ξ) - 2^t*δ := ⟨_, rfl⟩
  rw [← hD'] at tr ge ne
  have gt : cellR e.base e.idx < D' := lt_of_le_of_ne ge (Ne.symm ne)
  have lo' : Theorem6.edge e.base e.idx ≤ D' := gt.le
  have hi' : D' < Theorem6.edge e.base (e.idx+1) := by
    have := e.upper
    linarith [mul_pos (pow_pos (by norm_num : (0:ℚ) < 2) t) δpos]
  -- LeafLowerEdge.lean:285–287: D' strictly above L is a strict chart point.
  let e' : StrictRankEdge (T D') D' :=
    { base := e.base, idx := e.idx, occupied := e.occupied, one := e.one, lower := gt,
      upper := hi', reference := (StrictCharts.half_open e.occupied lo' hi').symm }
  exact (edge_interior e').2 (end_bottom tr hs.le hB)

/-- `LowerEdge`, unchanged, with no hypothesis. -/
theorem lowerEdge_free : L_cutpull.LowerEdge :=
  Leaf_loweredge.lowerEdge_proved earlyEdge_proved

/-- The consumer `Integration.Lower` with no hypothesis from this leaf. -/
theorem lower_free : Integration.Lower :=
  Leaf_loweredge.lower_of_early earlyEdge_proved

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_earlyedge

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_earlyedge.trace_drop
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_earlyedge.end_bottom
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_earlyedge.earlyEdge_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_earlyedge.lowerEdge_free
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_earlyedge.lower_free
