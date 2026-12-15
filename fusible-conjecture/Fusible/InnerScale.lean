-- `InnerScale`: the hypothesis InnerScale of `PureChart`,
-- proved outright.
module

public import Fusible.PureChart

@[expose] public section

/-! With `q' = 0`, "all scales are at most `t₀ = 𝓛 - p` because the innermost
one is below `ν(Z)` at a translate or equals `h(Z)+i` at the extra preceding chart of a
positive edge". `Leaf_purechart.InnerScale` states the innermost bound for the strict
charts of `V - b_H`.

The proof is a grid count and needs only `Fixed.lag` (some strict prefix of length `p`
from `V - b_H`), `Column.gv` (`V ∈ G_𝓛`) and `𝓛 ≤ l < H`. It does not use `LagAtZ`.

* On a strict chart with base `c`, index `i` and scale `m = h(c)+1+i` the canonical map
  is affine, `T x = 2x - K` with `K = c + 2 g_c + 1 - b_m ∈ G_m` (`chart_affine`,
  `chart_const_grid`).
* The window `(edge c i, edge c (i+1)]` has length `b_{m+1}` above a point of `G_m`, so it
  holds no point of `G_m` (`chart_window_off_grid`).
* Write `D = V - b_H`. While the scales stay at most `N`, `T^j D + b_{H-j}` lies on
  `G_{N+(p-1-j)}` whenever `V ∈ G_{N+p-1}` (`translate_grid`); at `j = p-1` this is the
  translate of the innermost input, lifted by `b_{H-p+1}` (the "translate").
* The innermost input lies on `G_{H-p+1}` strictly below the upper edge, which lies on
  `G_{m+1} ⊆ G_{H-p+1}`, so the lifted point stays in the window. If `m ≥ 𝓛-p+1` it
  would lie on `G_m`, which is impossible. Hence `m ≤ 𝓛 - p` (`inner_scale_bound`).
  Equality is the positive-edge case (the lifted point is the upper edge). -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_innerscale
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_lt)
open Integration (Fixed Column)
open Leaf_purechart (InnerScale LagAtZ ChartTransport edgeAt charts_of_prefix least_below)
noncomputable section

variable {r q : ℚ}

/-- A strict chart is affine: `T q = 2q - (c + 2 g_c + 1 - b_m)`. -/
theorem chart_affine (e : StrictRankEdge r q) :
    r = 2*q - (e.base + 2*gapOf e.base + 1 - bit e.scale) := by
  obtain ⟨_, _, h⟩ := e.deficit_bounds
  have h2 : e.base + gapOf e.base + 1 - q = (bit e.scale + (e.base + 1 - r))/2 := h
  linarith

/-- The affine constant of a strict chart lies on the grid of its scale. -/
theorem chart_const_grid (e : StrictRankEdge r q) :
    EnxLimit.Grid (e.base + 2*gapOf e.base + 1 - bit e.scale) e.scale := by
  have hs : hmax e.base + 1 ≤ e.scale := by dsimp [StrictRankEdge.scale]; omega
  rw [Splits.two_gap]
  exact gSub (gAdd (gAdd (Splits.gridF e.occupied (by omega)) (gPow _ _ (by omega)))
    (gOne _)) (gPow _ _ le_rfl)

theorem chart_lower_val (e : StrictRankEdge r q) :
    Theorem6.edge e.base e.idx = e.base + bit (hmax e.base + 1) + 1 - bit e.scale := by
  simp only [Theorem6.edge, Theorem6.S, StrictRankEdge.scale, gapOf, bit]
  ring

theorem chart_upper_val (e : StrictRankEdge r q) :
    Theorem6.edge e.base (e.idx+1) = Theorem6.edge e.base e.idx + bit (e.scale+1) := by
  simp only [Theorem6.edge, Theorem6.S, StrictRankEdge.scale, gapOf, bit]
  ring

theorem chart_lower_grid (e : StrictRankEdge r q) :
    EnxLimit.Grid (Theorem6.edge e.base e.idx) e.scale := by
  have hs : hmax e.base + 1 ≤ e.scale := by dsimp [StrictRankEdge.scale]; omega
  rw [chart_lower_val]
  exact gSub (gAdd (gAdd (Splits.gridF e.occupied (by omega)) (gPow _ _ hs)) (gOne _))
    (gPow _ _ le_rfl)

theorem chart_upper_grid (e : StrictRankEdge r q) :
    EnxLimit.Grid (Theorem6.edge e.base (e.idx+1)) (e.scale+1) := by
  rw [chart_upper_val]
  exact gAdd (gUp (chart_lower_grid e) (Nat.le_succ _)) (gPow _ _ le_rfl)

/-- No point of `G_m` lies in `[q, edge c (i+1)]` for a strict input `q` on chart `(c,i)`
of scale `m`: the window above the lower edge is shorter than `b_m`. -/
theorem chart_window_off_grid (e : StrictRankEdge r q) {y : ℚ} (lo : q ≤ y)
    (hi : y ≤ Theorem6.edge e.base (e.idx+1)) : ¬ EnxLimit.Grid y e.scale := by
  intro g
  have st := gStep (chart_lower_grid e) g (e.lower.trans_le lo)
  rw [chart_upper_val] at hi
  have lt : bit (e.scale+1) < bit e.scale := bit_lt (Nat.lt_succ_self _)
  change Theorem6.edge e.base e.idx + bit e.scale ≤ y at st
  linarith

theorem grid_two_mul {x : ℚ} {N : ℕ} (g : EnxLimit.Grid x N) : EnxLimit.Grid (2*x) (N-1) := by
  obtain ⟨U, rfl⟩ := g
  cases N with
  | zero => exact ⟨2*U, by push_cast; simp⟩
  | succ N =>
    refine ⟨U, ?_⟩
    rw [Nat.add_sub_cancel]
    ring

theorem bit_double {H j : ℕ} (h : j < H) : bit (H - (j+1)) = 2 * bit (H - j) := by
  rw [show H - j = (H - (j+1)) + 1 by omega]
  unfold bit
  ring

/-- Scale of the strict chart at step `j` of a prefix from `y` (the scale function of
`charts_of_prefix`; local shorthand, not a new notion). -/
abbrev sc (y : ℚ) (j : ℕ) : ℕ := hmax (base (T^[j] y)) + 1 + idx (T^[j] y)

section prefix_facts
variable {V z : ℚ} {L H p : ℕ} (w : InteriorPrefix (V - bit H) p z)

include w in
theorem scales_up_to : ∀ d j, j + d = p - 1 → (sc (V - bit H) j) ≤ (sc (V - bit H) (p-1)) := by
  have C := charts_of_prefix w
  intro d
  induction d with
  | zero =>
    intro j h
    obtain rfl : j = p - 1 := by omega
    exact le_rfl
  | succ d ih =>
    intro j h
    exact (C.mono j (by omega)).trans (ih (j+1) (by omega))

include w in
/-- The translate: while the scales stay at most `N`, `T^j D + b_{H-j}` lies on
`G_{N+(p-1-j)}`, starting from `V ∈ G_{N+p-1}`. -/
theorem translate_grid {N : ℕ} (gv : EnxLimit.Grid V (N + (p-1))) (pH : p ≤ H)
    (sN : ∀ j, j < p → (sc (V - bit H) j) ≤ N) :
    ∀ j, j ≤ p - 1 → EnxLimit.Grid (T^[j] (V - bit H) + bit (H - j)) (N + (p-1-j)) := by
  intro j
  induction j with
  | zero => intro _; simpa using gv
  | succ j ih =>
    intro hj
    have hjp : j < p := by omega
    have aff := chart_affine (edgeAt w hjp)
    have kg := chart_const_grid (edgeAt w hjp)
    change T (T^[j] (V - bit H)) = 2*(T^[j] (V - bit H)) -
      (base (T^[j] (V - bit H)) + 2*gapOf (base (T^[j] (V - bit H))) + 1 - bit (sc (V - bit H) j)) at aff
    change EnxLimit.Grid (base (T^[j] (V - bit H)) + 2*gapOf (base (T^[j] (V - bit H))) + 1 - bit (sc (V - bit H) j))
      (sc (V - bit H) j) at kg
    have val : T^[j+1] (V - bit H) + bit (H - (j+1)) =
        2*(T^[j] (V - bit H) + bit (H - j)) -
        (base (T^[j] (V - bit H)) + 2*gapOf (base (T^[j] (V - bit H))) + 1 - bit (sc (V - bit H) j)) := by
      rw [Function.iterate_succ_apply', aff, bit_double (by omega : j < H)]
      ring
    rw [val]
    have g2 := grid_two_mul (ih (by omega))
    exact gSub (gUp g2 (by omega)) (gUp kg ((sN j hjp).trans (by omega)))

include w in
theorem least_steps (least : LeastGrid (V - bit H) H) :
    ∀ j, j < p → LeastGrid (T^[j] (V - bit H)) (H - j) := by
  intro j
  induction j with
  | zero => intro _; simpa using least
  | succ j ih =>
    intro hj
    have f := first w (show j < p by omega)
    have g := interior_grid_step f.1 f.2 (ih (by omega))
    rw [Function.iterate_succ_apply', show H - (j+1) = H - j - 1 by omega]
    exact g.2

include w in
/-- The innermost strict chart of `V - b_H` has scale at most `𝓛 - p`,
for any `V ∈ G_𝓛` with `𝓛 < H` and any strict prefix of length `p ≥ 1` from `V - b_H`. -/
theorem inner_scale_bound (gv : EnxLimit.Grid V L) (LH : L < H) (hp : 0 < p) :
    (sc (V - bit H) (p-1)) ≤ L - p := by
  have least := least_below gv LH
  have pH : p ≤ H := (w.grid least).1
  let e := edgeAt w (show p - 1 < p by omega)
  have eR : e.scale = sc (V - bit H) (p-1) := rfl
  by_contra bad
  rw [← eR] at bad
  have lg := least_steps w least (p-1) (by omega)
  -- the innermost scale is at most H - p (the input lies on G_{H-p+1})
  have RH : e.scale + 1 ≤ H - (p-1) := by
    by_contra big
    have g : EnxLimit.Grid (T^[p-1] (V - bit H)) e.scale := gUp lg.1 (by omega)
    exact chart_window_off_grid e le_rfl e.upper.le g
  -- the lifted innermost input stays in the window
  have up : T^[p-1] (V - bit H) + bit (H - (p-1)) ≤ Theorem6.edge e.base (e.idx+1) :=
    gStep lg.1 (gUp (chart_upper_grid e) (by omega)) e.upper
  -- and lies on G_R when R ≥ 𝓛 - p + 1
  have tg := translate_grid w (N := e.scale) (gUp gv (by omega)) pH
    (fun j hj => scales_up_to w (p-1-j) j (by omega)) (p-1) le_rfl
  rw [Nat.sub_self, Nat.add_zero] at tg
  exact chart_window_off_grid e (le_add_of_nonneg_right (bit_pos _).le) up tg

end prefix_facts

/-- `InnerScale` of `PureChart`, with no hypothesis. -/
theorem innerScale_proved : InnerScale := by
  intro P v X V R Z Y b n l H p L q k s i f u _ hp
  obtain ⟨a, j, lag⟩ := f.lag
  have LH : L < H := by have := u.length; have := f.deep; omega
  exact inner_scale_bound lag.2.2 u.gv LH hp

/-- `ChartTransport` now rests on `LagAtZ` alone. -/
theorem chartTransport_proved (h : LagAtZ) : ChartTransport :=
  Leaf_purechart.chartTransport_of h innerScale_proved

/-- The leaf `PureChartVisits` now rests on `LagAtZ` alone. -/
theorem pureChartVisits_of_lag (h : LagAtZ) : L_columncompare.PureChartVisits :=
  Leaf_purechart.pureChartVisits_proved (chartTransport_proved h)

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_innerscale

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_innerscale.chart_affine
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_innerscale.chart_window_off_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_innerscale.translate_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_innerscale.inner_scale_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_innerscale.innerScale_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_innerscale.chartTransport_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_innerscale.pureChartVisits_of_lag
