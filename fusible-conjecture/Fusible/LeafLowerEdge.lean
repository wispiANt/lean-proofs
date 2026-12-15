-- `LeafLowerEdge`: the leaf `L_cutpull.LowerEdge` of `CutPull`.
module

public import Fusible.CutPull

@[expose] public section

/-! # `L_cutpull.LowerEdge`

Setting: `x = R+ξ` walks strictly to `a+1+ρ` (`Cut.target`). A chart `e` at forward step `t+1`
has departure `D = T^[t] x`, lower edge `L = 𝒞(z',i') = cellR e.base e.idx` and image `w'+1`.
The lowered input is `x' = R+(ξ-δ)`, on grid `C' = p*+j*` with stage at least `Z` (`Cut`).

* `cut_bound_free`: `t'+M' < C'` from the digit comparison, without assuming the
  lower equality (`CutPull`'s `cut_bound` took it as an input).
* `walk_lower`: every lowered departure stays at or above its chart's lower edge
  (grid floor on `G_{C'-i+1}`), so T stays on its affine branch over the half-open charts and the
  lowered input reaches `D - 2^t δ ≥ L` in `t` actual steps.
* `stage_floor` ("descends to a pure cell on its stage, hence is at least Z+1"):
  stage at least `b` forces value at least `b+1`.
* `lowerEdge_proved`: `LowerEdge` under `EarlyEdge`. With no pure cell before step `t` the lowered
  path is strict; a strictly interior lowered crossing would carry stage `Z` to an image below
  `Z+1`, so the lowered departure is exactly `L`: the lower equality.
  `EarlyEdge` is the earlier-equality sentence.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_loweredge
open FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
noncomputable section

/-! ## Grid helpers -/

private theorem grid_half {u : ℚ} {k : ℕ} (g : EnxLimit.Grid u k) :
    EnxLimit.Grid (u/2) (k+1) := by
  obtain ⟨U, rfl⟩ := g
  exact ⟨U, by ring⟩

private theorem grid_double {u : ℚ} {k : ℕ} (g : EnxLimit.Grid u (k+1)) :
    EnxLimit.Grid (2*u) k := by
  obtain ⟨U, rfl⟩ := g
  exact ⟨U, by ring⟩

private theorem grid_zero (k : ℕ) : EnxLimit.Grid 0 k := ⟨0, by simp⟩

/-- `sj a (i+1)` (the mate of a chart on `a` with index `i`) lies on the chart's scale grid. -/
private theorem sj_grid {a : ℚ} (fa : IsFusible a) (i : ℕ) {k : ℕ} (sc : hmax a+1+i ≤ k) :
    EnxLimit.Grid (Splits.sj a (i+1)) k := by
  have e : Splits.sj a (i+1) = a + bit (hmax a) - bit (hmax a+(i+1)) := by
    rw [Splits.sj_c, Splits.two_gap]
  rw [e]
  exact gSub (gAdd (Splits.gridF fa (by omega)) (gPow _ _ (by omega))) (gPow _ _ (by omega))

/-- On a closed chart, `T`'s affine branch is `2y - sj - 1`. -/
private theorem ref_eq {a y : ℚ} {i : ℕ} (lo : Theorem6.edge a i ≤ y)
    (hi : y ≤ Theorem6.edge a (i+1)) : ref y a i = 2*y - Splits.sj a (i+1) - 1 := by
  have := (StrictCharts.closed_fusion lo hi).2
  linarith

private theorem lower_lt {r q : ℚ} (e : StrictRankEdge r q) : cellR e.base e.idx < q := by
  have el := e.lower
  change cellR e.base e.idx < q at el
  exact el

/-! ## Scales and residues along a strict prefix -/

/-- Forward chart scales do not decrease along a strict prefix. -/
theorem scale_le {z : ℚ} {n : ℕ} {y : ℚ} (w : InteriorPrefix z n y) :
    ∀ {s r : ℚ} (f : StrictRankEdge z s) (e : StrictRankEdge r y), f.scale ≤ e.scale := by
  induction w with
  | nil y => intro s r f e; exact (StrictRankEdge.step e f).2.1
  | @step x d y above inside tail ih =>
    intro s r f e
    exact (StrictRankEdge.step (StrictCharts.of_interior above inside) f).2.1.trans (ih _ e)

/-- The input modulo the walk: `x - 2^{-n}(D - L) ∈ G_{n+M}` for the chart `e` at step `n+1`
(the "zero at `t'+M'`"). -/
theorem walk_grid {x : ℚ} {n : ℕ} {y : ℚ} (w : InteriorPrefix x n y) :
    ∀ {r : ℚ} (e : StrictRankEdge r y),
      EnxLimit.Grid (x - bit n * (y - cellR e.base e.idx)) (n + e.scale) := by
  induction w with
  | nil x =>
    intro r e
    rw [show x - bit 0 * (x - cellR e.base e.idx) = cellR e.base e.idx by unfold bit; ring,
      Nat.zero_add]
    exact ReferenceBit.cell_grid e.occupied e.idx
  | @step x d y above inside tail ih =>
    intro r e
    let f := StrictCharts.of_interior above inside
    have mf : f.scale ≤ e.scale := scale_le tail f e
    have rx : ref x f.base f.idx = T x := f.reference
    have ex := ref_eq f.lower.le f.upper.le
    have g1 : EnxLimit.Grid ((Splits.sj f.base (f.idx+1) + 1)/2) (d+1+e.scale) := by
      refine gUp (grid_half (gAdd (sj_grid f.occupied f.idx (le_refl _)) (gOne _))) ?_
      change hmax f.base+1+f.idx ≤ _ at mf
      omega
    have g2 : EnxLimit.Grid ((T x - bit d * (y - cellR e.base e.idx))/2) (d+1+e.scale) := by
      have := grid_half (ih e)
      rwa [show d + e.scale + 1 = d+1+e.scale by omega] at this
    have key : x - bit (d+1) * (y - cellR e.base e.idx) =
        (Splits.sj f.base (f.idx+1) + 1)/2 + (T x - bit d * (y - cellR e.base e.idx))/2 := by
      rw [bit_succ]
      linear_combination (-1/2 : ℚ) * ex + (1/2 : ℚ) * rx
    rw [key]
    exact gAdd g1 g2

/-- **Alignment.** Lower a strict prefix by `δ` with `x-δ ∈ G_C`, `0 ≤ δ < b_C`
and `n + M < C` for the last chart `e`. Each lowered departure stays at or above its lower edge
(both on `G_{C-i}`, within `2^iδ < b_{C-i}` of the original), so `T` keeps its affine branch and
the lowered input reaches `y - 2^n δ ≥ L` in `n` actual steps. -/
theorem walk_lower {x : ℚ} {n : ℕ} {y : ℚ} (w : InteriorPrefix x n y) :
    ∀ {r δ : ℚ} {C : ℕ} (e : StrictRankEdge r y), EnxLimit.Grid (x-δ) C → 0 ≤ δ → δ < bit C →
      n + e.scale < C →
      CellTrace 2 (x-δ) n (y - 2^n*δ) ∧ cellR e.base e.idx ≤ y - 2^n*δ := by
  induction w with
  | nil x =>
    intro r δ C e g h0 hb sc
    refine ⟨by simpa using CellTrace.nil (floor := 2) (x-δ), ?_⟩
    rw [pow_zero, one_mul]
    by_contra! bad
    have gl : EnxLimit.Grid (cellR e.base e.idx) C :=
      gUp (ReferenceBit.cell_grid e.occupied e.idx) (by change e.scale ≤ C; omega)
    have := PullBack.bit_le_of_grid_lt g gl bad
    linarith [lower_lt e]
  | @step x d y above inside tail ih =>
    intro r δ C e g h0 hb sc
    let f := StrictCharts.of_interior above inside
    have mf : f.scale ≤ e.scale := scale_le tail f e
    have mfC : hmax f.base+1+f.idx+2 ≤ C := by
      change hmax f.base+1+f.idx ≤ e.scale at mf
      omega
    obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by omega⟩
    have lo : Theorem6.edge f.base f.idx ≤ x-δ := by
      by_contra! bad
      have gl : EnxLimit.Grid (cellR f.base f.idx) (C+1) :=
        gUp (ReferenceBit.cell_grid f.occupied f.idx) (by omega)
      have := PullBack.bit_le_of_grid_lt g gl bad
      linarith [lower_lt f]
    have hi : x-δ < Theorem6.edge f.base (f.idx+1) := by linarith [f.upper]
    have Tx : T (x-δ) = T x - 2*δ := by
      rw [StrictCharts.half_open f.occupied lo hi, show x - δ = x + -δ by ring,
        StrictCharts.affine, f.reference]
      ring
    have gT : EnxLimit.Grid (T x - 2*δ) C := by
      rw [← Tx, StrictCharts.half_open f.occupied lo hi, ref_eq lo hi.le]
      exact gSub (gSub (grid_double g) (sj_grid f.occupied f.idx (by omega))) (gOne _)
    have hb2 : 2*δ < bit C := by rw [bit_succ] at hb; linarith
    obtain ⟨tr, ge⟩ := ih e gT (by linarith) hb2 (by omega)
    have two : 2 ≤ x-δ := by
      have := (ReferenceBit.cell_bounds f.base f.idx).1
      have := lower_lt f
      have l2 : cellR f.base f.idx ≤ x - δ := lo
      linarith [f.one]
    have eq : y - 2^(d+1)*δ = y - 2^d*(2*δ) := by rw [pow_succ]; ring
    rw [eq]
    exact ⟨.step two (by rw [Tx]; exact tr), ge⟩

/-! ## Stage floor -/

/-- **Stage floor.** Under the induction hypothesis, a point of stage at least `b`
descends strictly to a pure cell `𝒞(c,i)` whose base is its exact stage, so `c ≥ b` and the
point is at least `b+1`. -/
theorem stage_floor {P y : ℚ} {b : OmegaBase} (ih : IH P) (yp : y ≤ P)
    (st : OrderedOmegaDerivative b y) : b.val + 1 ≤ y := by
  obtain ⟨p, c, i, lag⟩ := StrictCharts.lag_exists ih yp st.infinite
  let c' : OmegaBase := ⟨c, lag.1, lag.2.1⟩
  have ex := (StrictCharts.lag_stage lag ih yp c').mpr rfl
  have bc : b.val ≤ c := by
    by_contra! lt
    have sc : (omegaBaseSucc c').val ≤ b.val :=
      le_of_not_gt fun h => (succ_eq lag.1).2 _ b.2.1 ⟨lt, h⟩
    exact ex.2 (st.mono sc)
  have := StrictCharts.prefix_le lag.2.2
  have := (ReferenceBit.cell_bounds c i).1
  linarith

/-- A trace at or above 2 that meets no pure cell is a strict prefix. -/
theorem trace_interior {x : ℚ} {n : ℕ} {y : ℚ} (w : CellTrace 2 x n y) :
    (∀ s < n, ¬ Bottom (T^[s] x)) → InteriorPrefix x n y := by
  induction w with
  | nil x => intro _; exact .nil _
  | @step x d y h _ ih =>
    intro hyp
    refine .step h (hyp 0 (by omega)) (ih fun s hs => ?_)
    have := hyp (s+1) (by omega)
    rwa [Function.iterate_succ_apply] at this

/-! ## The cut bound without the equality -/

/-- **Cut bound.** For a chart `e` at step `t+1` of `Cut.target` with the
crossing-chain bounds, `t'+M' < C'`. Unlike `L_cutpull.cut_bound`, the lower equality is not an
input: the walk residue `x - 2^{-t}(D-L) ∈ G_{t+M'}` and `x-δ ∈ G_{C'}` would leave a grid point
strictly inside `(0, b)` if `C' ≤ t'+M'`. -/
theorem cut_bound_free {P V R θ ξ Z a ρ δ : ℚ} {H k p q j t : ℕ}
    (u : Integration.Cut P V R θ ξ Z a ρ δ H k p q j)
    (e : StrictRankEdge (T^[t+1] (R+ξ)) (T^[t] (R+ξ))) (tq : t+1 ≤ q)
    (b1 : bit (t+1)*(e.base-(T^[t+1] (R+ξ) - 1)) < bit (t+1+e.scale))
    (b2 : bit q*(Z-a-ρ) ≤ bit (t+1)*(e.base-(T^[t+1] (R+ξ) - 1)))
    (b3 : bit p*(Z-a) < bit q*(Z-a-ρ)) :
    t+1+e.scale < p+j := by
  obtain ⟨d, hd⟩ : ∃ d, q = t + d := ⟨q - t, by omega⟩
  have tgt : InteriorPrefix (R+ξ) (t+d) (a+1+ρ) := by rw [← hd]; exact u.target
  have pre := (StrictCharts.split tgt).1
  have A := walk_grid pre e
  obtain ⟨-, -, -, dep⟩ := Walk6.departure_formula e
  have r0 : bit t * (T^[t] (R+ξ) - cellR e.base e.idx) =
      bit (t+1+e.scale) - bit (t+1)*(e.base-(T^[t+1] (R+ξ) - 1)) := by
    rw [PullBack.bit_add (t+1) e.scale, bit_succ]
    linear_combination (bit t) * dep
  have dl : δ = bit (p+j) - bit p*(Z-a) := by rw [u.delta, PullBack.delta_cut]
  have εpos : 0 < bit p*(Z-a) := mul_pos (bit_pos p) (by linarith [u.wide, u.rise])
  have εη : bit p*(Z-a) < bit (t+1)*(e.base-(T^[t+1] (R+ξ) - 1)) := b3.trans_le b2
  have gx : EnxLimit.Grid (R+ξ-δ) (p+j) := by
    rw [show R+ξ-δ = R+(ξ-δ) by ring]; exact u.aligned
  by_contra! hle
  rcases hle.lt_or_eq with lt | eq
  · -- C' ≤ t+M': the point `b_{t'+M'} - η + ε` lies on `G_{t+M'}` strictly inside `(0, b_{t+M'})`.
    have gv := gAdd (gSub (gUp gx (by omega)) A) (gPow (p+j) (t+e.scale) (by omega))
    have v : R+ξ-δ - (R+ξ - bit t * (T^[t] (R+ξ) - cellR e.base e.idx)) + 1/2^(p+j) =
        bit (t+1+e.scale) - bit (t+1)*(e.base-(T^[t+1] (R+ξ) - 1)) + bit p*(Z-a) := by
      rw [r0, dl]; unfold bit; ring
    rw [v] at gv
    have := PullBack.bit_le_of_grid_lt (grid_zero _) gv (by linarith)
    have := bit_le (show t+e.scale ≤ t+1+e.scale by omega)
    linarith
  · -- C' = t'+M': the point `η - ε` lies on `G_{C'}` strictly inside `(0, b_{C'})`.
    have gv := gSub (gUp A (by omega)) gx
    have v : R+ξ - bit t * (T^[t] (R+ξ) - cellR e.base e.idx) - (R+ξ-δ) =
        bit (t+1)*(e.base-(T^[t+1] (R+ξ) - 1)) - bit p*(Z-a) := by
      rw [r0, dl, eq]; ring
    rw [v] at gv
    have := PullBack.bit_le_of_grid_lt (grid_zero _) gv (by linarith)
    rw [eq] at this
    linarith

/-! ## The leaf -/

/-- **Hypothesis (the earlier-equality sentence).** Same antecedents as
`L_cutpull.LowerEdge`. If the lowered input meets a pure cell (a lower edge: "an earlier
equality") strictly before step `t`, then pure transitions continue through the crossing: the
lowered input is at the crossing chart's lower edge after `t` steps. -/
def EarlyEdge : Prop := ∀ {P V R θ ξ Z a ρ δ : ℚ} {H k p q j t : ℕ},
  Integration.Cut P V R θ ξ Z a ρ δ H k p q j →
  ∀ e : StrictRankEdge (T^[t+1] (R+ξ)) (T^[t] (R+ξ)),
  let w := T^[t+1] (R+ξ) - 1
  t+1 ≤ q → Z ≤ e.base → a+ρ ≤ w → w < Z →
  bit (t+1)*(e.base-w) < bit (t+1+e.scale) →
  bit q*(Z-a-ρ) ≤ bit (t+1)*(e.base-w) → bit p*(Z-a) < bit q*(Z-a-ρ) →
  (∃ s < t, Bottom (T^[s] (R+(ξ-δ)))) →
  T^[t] (R+(ξ-δ)) = cellR e.base e.idx

/-- **LowerEdge, under `EarlyEdge`.** -/
theorem lowerEdge_proved (early : EarlyEdge) : L_cutpull.LowerEdge := by
  intro P V R θ ξ Z a ρ δ H k p q j t u e w tq zb lo hi b1 b2 b3
  have hw : w = T^[t+1] (R+ξ) - 1 := rfl
  have δpos : 0 < δ := by
    rw [u.delta]; exact mul_pos (bit_pos p) (by linarith [u.small])
  have δlt : δ < bit (p+j) := by
    rw [u.delta, PullBack.delta_cut]
    linarith [mul_pos (bit_pos p) (show 0 < Z - a by linarith [u.wide, u.rise])]
  have cut := cut_bound_free u e tq b1 b2 b3
  obtain ⟨d, hd⟩ : ∃ d, q = t + d := ⟨q - t, by omega⟩
  have tgt : InteriorPrefix (R+ξ) (t+d) (a+1+ρ) := by rw [← hd]; exact u.target
  have pre := (StrictCharts.split tgt).1
  have gx : EnxLimit.Grid (R+ξ-δ) (p+j) := by
    rw [show R+ξ-δ = R+(ξ-δ) by ring]; exact u.aligned
  obtain ⟨tr, ge⟩ := walk_lower pre e gx δpos.le δlt (by omega)
  rw [show R+ξ-δ = R+(ξ-δ) by ring] at tr
  obtain ⟨-, -, -, dep⟩ := Walk6.departure_formula e
  have below : R+(ξ-δ) < P := by linarith [u.below]
  -- The lowered departure at the crossing is its lower edge.
  have eqD : T^[t] (R+ξ) - 2^t*δ = cellR e.base e.idx := by
    by_contra ne
    by_cases hB : ∃ s < t, Bottom (T^[s] (R+(ξ-δ)))
    · exact ne (tr.at_end.symm.trans (early u e tq zb lo hi b1 b2 b3 hB))
    push Not at hB
    obtain ⟨D', hD'⟩ : ∃ D', D' = T^[t] (R+ξ) - 2^t*δ := ⟨_, rfl⟩
    rw [← hD'] at tr ge ne
    have gt : cellR e.base e.idx < D' := lt_of_le_of_ne ge (Ne.symm ne)
    have lo' : Theorem6.edge e.base e.idx ≤ D' := gt.le
    have hi' : D' < Theorem6.edge e.base (e.idx+1) := by
      have := e.upper
      linarith [mul_pos (pow_pos (by norm_num : (0:ℚ) < 2) t) δpos]
    let e' : StrictRankEdge (T D') D' :=
      { base := e.base, idx := e.idx, occupied := e.occupied, one := e.one, lower := gt,
        upper := hi', reference := (StrictCharts.half_open e.occupied lo' hi').symm }
    have ip := StrictCharts.append (trace_interior tr hB) (StrictCharts.edge_prefix e')
    obtain ⟨b, hb, st⟩ := u.stage
    have st' := (StrictCharts.stage_iff ip u.ih below.le b).mp st
    have fl := stage_floor u.ih ((StrictCharts.prefix_le ip).trans below.le) st'
    have TD : T D' = T^[t+1] (R+ξ) - 2^(t+1)*δ := by
      rw [StrictCharts.half_open e.occupied lo' hi',
        show D' = T^[t] (R+ξ) + -(2^t*δ) by rw [hD']; ring, StrictCharts.affine, e.reference,
        pow_succ]
      ring
    have pos : 0 < 2^(t+1)*δ := mul_pos (pow_pos (by norm_num) _) δpos
    linarith
  rw [eqD] at tr
  refine ⟨?_, tr.lower (by norm_num)⟩
  have h2 : (2:ℚ)^t*δ = (bit e.scale - (e.base - w))/2 := by linarith [dep, eqD, hw]
  have bt : bit t * (2:ℚ)^t = 1 := by unfold bit; field_simp
  rw [bit_succ]
  calc bit t / 2 * (w - (e.base - bit e.scale)) = bit t * ((bit e.scale - (e.base - w))/2) := by
        ring
    _ = bit t * (2^t*δ) := by rw [h2]
    _ = δ := by rw [← mul_assoc, bt, one_mul]

/-- The consumer still closes: `Integration.Lower` (and its `LowerFirst`, through
`Leaves5.lowerEdgeFirst_of_lowerEdge`) under `EarlyEdge` alone. -/
theorem lower_of_early (early : EarlyEdge) : Integration.Lower :=
  L_cutpull.lower_proved (lowerEdge_proved early)

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_loweredge

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_loweredge.scale_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_loweredge.walk_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_loweredge.walk_lower
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_loweredge.stage_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_loweredge.trace_interior
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_loweredge.cut_bound_free
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_loweredge.lowerEdge_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_loweredge.lower_of_early
