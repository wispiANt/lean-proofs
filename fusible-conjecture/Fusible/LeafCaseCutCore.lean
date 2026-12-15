-- `LeafCaseCutCore`: the cut construction, `Leaf_datum.CaseCutT`.
module

public import Fusible.WalkApi
public import Fusible.LeafDatum
public import Fusible.PrefixAdapter

@[expose] public section

/-! # `CaseCutT`

`CaseCutT` is `LeafCutCells`'s `CaseCut`
with the case-2 datum `StrictLag (V−b_H) p (Z−b_j) 0`; `WalkApi`'s `CaseCutCore` is the
same statement without `Z+1 ≤ R+ξ` and without the datum. Both are proved here with no hypothesis.

Write `x₀ = V−u+ξ` (u = b_H), `R = r−θ`. The source lag `x₀ →(p) 𝒞(a,0)` ends with a strict chart
`e` on `z` of scale `m' = h(z)+1+i` with image `a+1`. Walk residue
(`Leaf_loweredge.walk_grid`): `x₀ − δ₁ ∈ G_{p−1+m'}`, `δ₁ = 2^{-p}(b_{m'}−(z−a))`.

* Case 1, `H < p+m'`: `Z = z`, `j = m' < f`. The shortened prefix `ξ−δ₁ ≥ 0` is on
  `G_{p+m'}`; `Leaf_loweredge.walk_lower` walks `x₀−δ₁` to `𝒞(z,i)` in `p−1` steps. The pure cell
  has stage `z`, and inverse fusion carries it back (`trace_stage`); `prefix_order` with
  `PrefixAdapter.prefixStage_proved` gives the second floor stage `z`.
* Case 2, `p+m' ≤ H`: `j = H−p`, `Z = Up(a,b_j)`, occupied by rounding a. The
  residue `ξ + 2^{-p}(Z−a) ∈ G_H ∩ (0,2u)` gives `ξ = δ`. `V−u = x₀−ξ` stays strictly inside every
  chart (`walk_lower_strict`: `V−u ∉ G_{p−1+m'}`), so its lag is `p` steps to `Z+1−b_j`, the
  translate on `Z−b_j` (Z is a limit). Raising `x₀` by `u−ξ` to `V` stays in the closed charts and
  ends at `Z+1`; inverse fusion with the affine images gives V stage `Z` (`walk_raise`). The X,V
  split at `P₀` carries it to `R` (`stage_V_R`).
* `Z+1 ≤ R+ξ`: `Leaf_loweredge.stage_floor` on the stage of the second floor.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_casecutcore
open FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
noncomputable section

/-! ## Grid and chart helpers (LeafLowerEdge's are private) -/

theorem grid_half' {u : ℚ} {k : ℕ} (g : EnxLimit.Grid u k) : EnxLimit.Grid (u/2) (k+1) := by
  obtain ⟨U, rfl⟩ := g
  exact ⟨U, by ring⟩

theorem grid_double' {u : ℚ} {k : ℕ} (g : EnxLimit.Grid u (k+1)) : EnxLimit.Grid (2*u) k := by
  obtain ⟨U, rfl⟩ := g
  exact ⟨U, by ring⟩

theorem grid_scale {u : ℚ} {j : ℕ} (g : EnxLimit.Grid u j) (p : ℕ) :
    EnxLimit.Grid (bit p * u) (p+j) := by
  obtain ⟨U, rfl⟩ := g
  exact ⟨U, by unfold bit; rw [pow_add]; ring⟩

theorem sj_grid' {a : ℚ} (fa : IsFusible a) (i : ℕ) {k : ℕ} (sc : hmax a+1+i ≤ k) :
    EnxLimit.Grid (Splits.sj a (i+1)) k := by
  have e : Splits.sj a (i+1) = a + bit (hmax a) - bit (hmax a+(i+1)) := by
    rw [Splits.sj_c, Splits.two_gap]
  rw [e]
  exact gSub (gAdd (Splits.gridF fa (by omega)) (gPow _ _ (by omega))) (gPow _ _ (by omega))

theorem ref_eq' {a y : ℚ} {i : ℕ} (lo : Theorem6.edge a i ≤ y)
    (hi : y ≤ Theorem6.edge a (i+1)) : ref y a i = 2*y - Splits.sj a (i+1) - 1 := by
  have := (StrictCharts.closed_fusion lo hi).2
  linarith

theorem lower_lt' {r q : ℚ} (e : StrictRankEdge r q) : cellR e.base e.idx < q := by
  have el := e.lower
  change cellR e.base e.idx < q at el
  exact el

theorem pow_bit (n : ℕ) : (2:ℚ)^n * bit n = 1 := by
  unfold bit
  field_simp

/-- The ceiling of `a` on grid `j`. -/
theorem exists_up (a : ℚ) (j : ℕ) : ∃ Z, EnxLimit.Grid Z j ∧ a ≤ Z ∧ Z < a + bit j := by
  have hp : (0:ℚ) < 2^j := by positivity
  refine ⟨((⌈a * 2^j⌉ : ℤ) : ℚ) / 2^j, ⟨_, rfl⟩, ?_, ?_⟩
  · rw [le_div_iff₀ hp]
    exact Int.le_ceil _
  · rw [div_lt_iff₀ hp]
    have e : (a + bit j) * 2^j = a * 2^j + 1 := by
      have := pow_bit j
      linear_combination this
    rw [e]
    exact Int.ceil_lt_add_one _

/-! ## Walks lowered strictly, raised into closed charts, and stages along traces -/

/-- **Strict lowering.** As `Leaf_loweredge.walk_lower`, and if the lowered input is
off the grid `G_{n+M}` of every pulled-back lower edge, each lowered departure is strictly above
its lower edge, so the lowered prefix is strict. -/
theorem walk_lower_strict {x : ℚ} {n : ℕ} {y : ℚ} (w : InteriorPrefix x n y) :
    ∀ {r δ : ℚ} {C : ℕ} (e : StrictRankEdge r y), EnxLimit.Grid (x-δ) C →
      ¬ EnxLimit.Grid (x-δ) (n + e.scale) → 0 ≤ δ → δ < bit C → n + e.scale < C →
      InteriorPrefix (x-δ) n (y - 2^n*δ) ∧ cellR e.base e.idx < y - 2^n*δ := by
  induction w with
  | nil x =>
    intro r δ C e g ng h0 hb sc
    refine ⟨by simpa using InteriorPrefix.nil (x-δ), ?_⟩
    rw [pow_zero, one_mul]
    have gl : EnxLimit.Grid (cellR e.base e.idx) C :=
      gUp (ReferenceBit.cell_grid e.occupied e.idx) (by change e.scale ≤ C; omega)
    rcases lt_or_ge (cellR e.base e.idx) (x - δ) with lt | ge
    · exact lt
    · exfalso
      rcases ge.lt_or_eq with gt | eq
      · have := PullBack.bit_le_of_grid_lt g gl gt
        linarith [lower_lt' e]
      · apply ng
        rw [eq, Nat.zero_add]
        exact ReferenceBit.cell_grid e.occupied e.idx
  | @step x d y above inside tail ih =>
    intro r δ C e g ng h0 hb sc
    obtain ⟨f⟩ : Nonempty (StrictRankEdge (T x) x) := ⟨StrictCharts.of_interior above inside⟩
    have mf : f.scale ≤ e.scale := Leaf_loweredge.scale_le tail f e
    change hmax f.base+1+f.idx ≤ e.scale at mf
    obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by omega⟩
    have glo : EnxLimit.Grid (cellR f.base f.idx) (C+1) :=
      gUp (ReferenceBit.cell_grid f.occupied f.idx) (by omega)
    have lo : cellR f.base f.idx < x-δ := by
      rcases lt_or_ge (cellR f.base f.idx) (x - δ) with lt | ge
      · exact lt
      · exfalso
        rcases ge.lt_or_eq with gt | eq
        · have := PullBack.bit_le_of_grid_lt g glo gt
          linarith [lower_lt' f]
        · apply ng
          rw [eq]
          exact gUp (ReferenceBit.cell_grid f.occupied f.idx) (by omega)
    have lo' : Theorem6.edge f.base f.idx ≤ x-δ := lo.le
    have hi : x-δ < Theorem6.edge f.base (f.idx+1) := by linarith [f.upper]
    have Tx : T (x-δ) = T x - 2*δ := by
      rw [StrictCharts.half_open f.occupied lo' hi, show x - δ = x + -δ by ring,
        StrictCharts.affine, f.reference]
      ring
    have ex : T x - 2*δ = 2*(x-δ) - Splits.sj f.base (f.idx+1) - 1 := by
      rw [← Tx, StrictCharts.half_open f.occupied lo' hi, ref_eq' lo' hi.le]
    have gT : EnxLimit.Grid (T x - 2*δ) C := by
      rw [ex]
      exact gSub (gSub (grid_double' g) (sj_grid' f.occupied f.idx (by omega))) (gOne _)
    have ngT : ¬ EnxLimit.Grid (T x - 2*δ) (d + e.scale) := by
      intro bad
      apply ng
      have key : x - δ = (T x - 2*δ + Splits.sj f.base (f.idx+1) + 1)/2 := by linarith
      rw [key, show d + 1 + e.scale = (d + e.scale) + 1 by omega]
      exact grid_half' (gAdd (gAdd bad (sj_grid' f.occupied f.idx (by omega))) (gOne _))
    have hb2 : 2*δ < bit C := by rw [bit_succ] at hb; linarith
    obtain ⟨tr, ge⟩ := ih e gT ngT (by linarith) hb2 (by omega)
    have two : 2 ≤ x-δ := by
      have := (ReferenceBit.cell_bounds f.base f.idx).1
      linarith [f.one]
    have nb : ¬ Bottom (x-δ) := Leaf_visitastage.not_bottom_inside f.occupied lo hi
    have eq : y - 2^(d+1)*δ = y - 2^d*(2*δ) := by ring
    rw [eq]
    exact ⟨.step two nb (by rw [Tx]; exact tr), ge⟩

/-- **Raising into closed charts.** Raise a strict prefix by `δ` with `x+δ ∈ G_C`,
`0 ≤ δ < b_C` and `n + M + 1 ≤ C` for the last chart `e`. Every raised departure stays in its
closed chart (upper edges lie on `G_{M+1}`), where it is the legal fusion of its affine image and
the mate `S^{i+1}` of the chart base (`closed_fusion`, legal even at the closed top). So every
ordered stage of the raised final image passes back to `x+δ`. -/
theorem walk_raise {x : ℚ} {n : ℕ} {y : ℚ} (w : InteriorPrefix x n y) :
    ∀ {r δ : ℚ} {C : ℕ} (e : StrictRankEdge r y), EnxLimit.Grid (x+δ) C → 0 ≤ δ → δ < bit C →
      n + e.scale + 1 ≤ C → ∀ b : OmegaBase,
      OrderedOmegaDerivative b (r + 2^(n+1)*δ) → OrderedOmegaDerivative b (x+δ) := by
  induction w with
  | nil x =>
    intro r δ C e g h0 hb sc b st
    have ghi : EnxLimit.Grid (cellR e.base (e.idx+1)) C :=
      gUp (ReferenceBit.cell_grid e.occupied (e.idx+1))
        (by change 0 + (hmax e.base+1+e.idx) + 1 ≤ C at sc; omega)
    have eu := e.upper
    change x < cellR e.base (e.idx+1) at eu
    have up : x + δ ≤ Theorem6.edge e.base (e.idx+1) := by
      change x + δ ≤ cellR e.base (e.idx+1)
      by_contra! bad
      have := PullBack.bit_le_of_grid_lt ghi g bad
      linarith
    have lo : Theorem6.edge e.base e.idx ≤ x + δ := by linarith [e.lower]
    obtain ⟨legal, eqf⟩ := StrictCharts.closed_fusion lo up
    have rr : ref (x+δ) e.base e.idx = r + 2*δ := by rw [StrictCharts.affine, e.reference]
    rw [rr] at legal eqf
    have e2 : r + 2^(0+1)*δ = r + 2*δ := by norm_num
    rw [e2] at st
    exact st.fuse ⟨(st.infinite 0).fusible, (Splits.sj_fus e.occupied (e.idx+1)).1,
      by rwa [abs_sub_comm], by linarith⟩
  | @step x d y above inside tail ih =>
    intro r δ C e g h0 hb sc b st
    obtain ⟨f⟩ : Nonempty (StrictRankEdge (T x) x) := ⟨StrictCharts.of_interior above inside⟩
    have mf : f.scale ≤ e.scale := Leaf_loweredge.scale_le tail f e
    change hmax f.base+1+f.idx ≤ e.scale at mf
    obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by omega⟩
    have ghi : EnxLimit.Grid (cellR f.base (f.idx+1)) (C+1) :=
      gUp (ReferenceBit.cell_grid f.occupied (f.idx+1)) (by omega)
    have fu := f.upper
    change x < cellR f.base (f.idx+1) at fu
    have up : x + δ ≤ Theorem6.edge f.base (f.idx+1) := by
      change x + δ ≤ cellR f.base (f.idx+1)
      by_contra! bad
      have := PullBack.bit_le_of_grid_lt ghi g bad
      linarith
    have lo : Theorem6.edge f.base f.idx ≤ x + δ := by linarith [f.lower]
    obtain ⟨legal, eqf⟩ := StrictCharts.closed_fusion lo up
    have rr : ref (x+δ) f.base f.idx = T x + 2*δ := by rw [StrictCharts.affine, f.reference]
    have gT : EnxLimit.Grid (T x + 2*δ) C := by
      rw [← rr, ref_eq' lo up]
      exact gSub (gSub (grid_double' g) (sj_grid' f.occupied f.idx (by omega))) (gOne _)
    rw [rr] at legal eqf
    have hb2 : 2*δ < bit C := by rw [bit_succ] at hb; linarith
    have st2 : OrderedOmegaDerivative b (r + 2^(d+1)*(2*δ)) := by
      have e2 : r + 2^(d+1)*(2*δ) = r + 2^(d+1+1)*δ := by ring
      rw [e2]; exact st
    have stT := ih e gT (by linarith) hb2 (by omega) b st2
    exact stT.fuse ⟨(stT.infinite 0).fusible, (Splits.sj_fus f.occupied (f.idx+1)).1,
      by rwa [abs_sub_comm], by linarith⟩

/-- **Inverse fusion along a trace.** Every step of a trace at or above 2 is the
legal fusion of its image with the mate of its chart, so stages pass back to the start. -/
theorem trace_stage {x : ℚ} {n : ℕ} {y : ℚ} (w : CellTrace 2 x n y) (b : OmegaBase)
    (st : OrderedOmegaDerivative b y) : OrderedOmegaDerivative b x := by
  induction w with
  | nil => exact st
  | @step x d y above _ ih =>
    have st' := ih st
    have one : 1 ≤ x := by linarith
    have iv := strip_spec one
    have fb : IsFusible (base x) := (base_spec one).1
    have lo : Theorem6.edge (base x) (idx x) ≤ x := by
      simpa [Theorem6.edge, Theorem6.S] using iv.2.2.2.2.1
    have hi : x < Theorem6.edge (base x) (idx x + 1) := by
      simpa [Theorem6.edge, Theorem6.S] using iv.2.2.2.2.2
    obtain ⟨legal, eqf⟩ := StrictCharts.closed_fusion lo hi.le
    have rT : ref x (base x) (idx x) = T x := (StrictCharts.half_open fb lo hi).symm
    rw [rT] at legal eqf
    exact st'.fuse ⟨(st'.infinite 0).fusible, (Splits.sj_fus fb (idx x + 1)).1,
      by rwa [abs_sub_comm], by linarith⟩

/-! ## The X,V split at P₀ -/

/-- Every ordered stage of V is a stage of `R = r−θ`. The arms X,V are legal at `P₀ = P−θ/2`
(each exceeds `P₀−1`). At a strict `P₀` the stage passes through fusion and the strict window
(`stage_transfer_window`). At lower equality `R = R₀` is the pure cell over a base dominating
every stage of `V < R₀` (`PrefixAdapter.stage_below_bottom`; `R−V = X−c ≥ d`). -/
theorem stage_V_R {C n K : ℕ} {P v F g θ X V : ℚ} (h : Tail C P v F g n θ X V K)
    (b : OmegaBase) (st : OrderedOmegaDerivative b V) :
    OrderedOmegaDerivative b (ref P v n - θ) := by
  have row := h.failed.row
  have sum : V + X = 2*P - 1 - θ := by linarith only [h.sum, h.FV, h.gX]
  have sp : Split (P - θ/2) V X := by
    refine ⟨(st.infinite 0).fusible, h.fX, ?_, by linarith only [sum]⟩
    rw [abs_lt]
    constructor <;> linarith only [sum, h.XL, h.VL, bit_pos (hmax g), parent_lt row, h.pos]
  have XL : v + 2 * gapOf v ≤ X := h.XL
  have eR : ref P v n - θ = (V - bit (hmax g)) + g - v - 2 * gapOf v + gapOf v / 2^n := by
    rw [ref_eq]; linarith [h.sum, h.FV]
  have gp : 0 < gapOf v / 2^n := by have := gapOf_pos v; positivity
  have VR : V < ref P v n - θ := by rw [eR]; linarith [h.gX]
  have lo : Theorem6.edge v n ≤ P - θ/2 := by
    change v + gapOf v + 1 - gapOf v / 2^n ≤ P - θ/2
    linarith only [h.base_le_R, ref_eq P v n]
  have hi : P - θ/2 < Theorem6.edge v (n+1) := by
    change P - θ/2 < v + gapOf v + 1 - gapOf v / 2^(n+1)
    linarith only [(PositiveCommon.window_bounds row).2, h.pos]
  have ref0 : ref (P - θ/2) v n = ref P v n - θ := by rw [ref_eq, ref_eq P v n]; ring
  rcases lo.eq_or_lt with edge | strict
  · have tick : gapOf v / 2^n = bit (hmax v + n + 1) := by
      unfold gapOf bit
      rw [div_div, ← pow_add, show hmax v + 1 + n = hmax v + n + 1 by omega]
    have R0 : ref P v n - θ = v + 1 - bit (hmax v + n + 1) := by
      change v + gapOf v + 1 - gapOf v / 2^n = P - θ/2 at edge
      rw [← tick]
      linarith [ref_eq P v n]
    have VP : V < P := by linarith [h.ref_lt, h.pos]
    rw [R0]
    exact PrefixAdapter.stage_below_bottom h.failed.ih row.iv.1 row.band (R0 ▸ VR) VP b st
  · have stw := StageTransfer.stage_transfer_window (m := 0) h.failed.ih row.iv.1
      strict hi (by linarith only [h.pos]) st h.fX sp
    rw [← ref0]
    simpa using stw

/-! ## The cut -/

/-- **CaseCutT, proved.** `LeafDatum`'s `CaseCutT`, exactly. -/
theorem caseCutT_proved : Leaf_datum.CaseCutT := by
  intro C n K k l D P v F g θ X V ξ a ρ f p q hN h _eq proper pos _inf _visit src _tgt order ga pf
    _rise _ρlt
  obtain ⟨_Hk, _gξ, ξ0, ξθ, room⟩ := proper
  have ξu : ξ < bit (hmax g) := ξθ.trans h.small
  have p1 : 1 ≤ p := by omega
  obtain ⟨fa, a1, wsrc⟩ := src
  -- The last strict chart of the source walk.
  have w' : InteriorPrefix (V-bit (hmax g)+ξ) ((p-1)+1) (cellR a 0) := by
    rw [Nat.sub_add_cancel p1]; exact wsrc
  obtain ⟨wpre, wlast⟩ := StrictCharts.split w'
  generalize T^[p-1] (V-bit (hmax g)+ξ) = y at wpre wlast
  have fst := StrictCharts.first wlast (d := 0) Nat.one_pos
  have above : 2 ≤ y := fst.1
  have inside : ¬ Bottom y := fst.2
  have Ty : T y = a + 1 := by
    have := wlast.to_trace.at_end
    simp only [Function.iterate_one] at this
    rw [this, Leaf_walkapi.cell_zero]
  obtain ⟨e⟩ : Nonempty (StrictRankEdge (T y) y) := ⟨StrictCharts.of_interior above inside⟩
  obtain ⟨dpos, dlt, _hsc, dep⟩ := Walk6.departure_formula e
  have za : a < e.base := by linarith [Ty]
  have zlt : e.base - a < bit e.scale := by linarith [Ty]
  have ycell : y - cellR e.base e.idx = (bit e.scale - (e.base - a))/2 := by linarith [Ty]
  have hbp : bit (p-1) = 2 * bit p := by
    have := bit_succ (p-1)
    rw [Nat.sub_add_cancel p1] at this
    linarith
  have d1pos : 0 < bit p * (bit e.scale - (e.base - a)) := mul_pos (bit_pos p) (by linarith)
  have d1lt : bit p * (bit e.scale - (e.base - a)) < bit (p + e.scale) := by
    rw [PullBack.bit_add]
    exact mul_lt_mul_of_pos_left (by linarith) (bit_pos p)
  have d1eq : bit p * (bit e.scale - (e.base - a)) =
      bit (p-1) * (y - cellR e.base e.idx) := by rw [ycell, hbp]; ring
  have gA : EnxLimit.Grid (V-bit (hmax g)+ξ - bit p * (bit e.scale - (e.base - a)))
      (p-1 + e.scale) := by
    rw [d1eq]
    exact Leaf_loweredge.walk_grid wpre e
  have gz : EnxLimit.Grid e.base e.scale :=
    Splits.gridF e.occupied (by change hmax e.base ≤ hmax e.base+1+e.idx; omega)
  have mf : e.scale < f := by
    by_contra! bad
    have := PullBack.bit_le_of_grid_lt (gUp ga bad) gz za
    linarith
  have gV : EnxLimit.Grid (V - bit (hmax g)) (hmax g) := gSub h.Vgrid (PositiveCommon.grid_bit _)
  have Rlt : ref P v n < P := h.ref_lt
  by_cases c1 : hmax g < p + e.scale
  · -- Case 1: Z = z, j* = m'.
    set δ := bit p * (bit e.scale - (e.base - a)) with hδ
    have gξ' : EnxLimit.Grid (ξ - δ) (p + e.scale) := by
      have g1 := gUp gA (show p-1+e.scale ≤ p+e.scale by omega)
      have g2 := gUp gV c1.le
      rw [show ξ - δ = (V - bit (hmax g) + ξ - δ) - (V - bit (hmax g)) by ring]
      exact gSub g1 g2
    have ξ'0 : 0 ≤ ξ - δ := by
      by_contra! neg
      have := PullBack.bit_le_of_grid_lt gξ' (PullBack.grid_zero _) neg
      linarith
    have walk := Leaf_loweredge.walk_lower wpre e (δ := δ) (C := p + e.scale)
      (gUp gA (by omega)) d1pos.le d1lt (by omega)
    have endpt : y - 2^(p-1)*δ = cellR e.base e.idx := by
      rw [d1eq]
      have := pow_bit (p-1)
      linear_combination (-(y - cellR e.base e.idx)) * this
    rw [endpt, show V - bit (hmax g) + ξ - δ = V - bit (hmax g) + (ξ - δ) by ring] at walk
    let zb : OmegaBase := ⟨e.base, e.occupied, e.one⟩
    have stz : OrderedOmegaDerivative zb (cellR e.base e.idx) :=
      orderedOmegaDerivative_bottom zb e.idx e.occupied le_rfl
    have st1 := trace_stage walk.1 zb stz
    have inf' : InfiniteLeftRank (V - bit (hmax g) + (ξ - δ)) := st1.infinite
    have gf : bit f ≤ e.base - a := PullBack.bit_le_of_grid_lt ga (gUp gz mf.le) za
    have bk : bit k ≤ bit (p+f) := bit_le pf
    have proper' : Integration.Proper θ (ξ - δ) (hmax g) (p + e.scale) := by
      refine ⟨c1.le, gξ', ξ'0, by linarith, ?_⟩
      have e1 : bit (p + e.scale) = bit p * bit e.scale := PullBack.bit_add p e.scale
      have e2 : bit (p + f) = bit p * bit f := PullBack.bit_add p f
      have m : bit p * bit f ≤ bit p * (e.base - a) := mul_le_mul_of_nonneg_left gf (bit_pos p).le
      have : ξ - δ + bit (p + e.scale) = ξ + bit p * (e.base - a) := by rw [hδ, e1]; ring
      linarith
    have st2 := Integration.prefix_order PrefixAdapter.prefixStage_proved h proper' inf' zb st1
    have top : e.base + 1 ≤ ref P v n - θ + ξ := by
      have fl := Leaf_loweredge.stage_floor h.failed.ih
        (show ref P v n - θ + (ξ - δ) ≤ P by linarith) st2
      change e.base + 1 ≤ _ at fl
      linarith
    exact ⟨e.base, e.scale, e.occupied, za, gz, mf, zlt, top, ⟨zb, rfl, st2⟩,
      .inl ⟨c1.le, ξ'0, gξ', inf', e.idx, rfl, walk.1.lower (by norm_num)⟩⟩
  · -- Case 2: C' = H, j* = H − p*, Z = Up(a, b_{j*}).
    replace c1 : p + e.scale ≤ hmax g := not_lt.mp c1
    set j := hmax g - p with hj
    have phj : p + j = hmax g := by omega
    have mj : e.scale ≤ j := by omega
    have bH : bit (hmax g) = bit p * bit j := by rw [← phj]; exact PullBack.bit_add p j
    have gAH : EnxLimit.Grid (V-bit (hmax g)+ξ - bit p * (bit e.scale - (e.base - a))) (hmax g) :=
      gUp gA (by omega)
    have gzj : EnxLimit.Grid e.base j := gUp gz mj
    have gmj : EnxLimit.Grid (bit e.scale) j := gPow _ _ mj
    -- a is off G_{j*}: else ξ would be a positive point of G_H below u.
    have naj : ¬ EnxLimit.Grid a j := by
      intro gaj
      have gd := grid_scale (gSub gmj (gSub gzj gaj)) p
      rw [phj] at gd
      have gξH : EnxLimit.Grid ξ (hmax g) := by
        rw [show ξ = (V-bit (hmax g)+ξ - bit p * (bit e.scale - (e.base - a))) +
          bit p * (bit e.scale - (e.base - a)) - (V - bit (hmax g)) by ring]
        exact gSub (gAdd gAH gd) gV
      exact Integration.grid_gap gξH pos ξu
    have jf : j < f := by
      by_contra! bad
      exact naj (gUp ga bad)
    obtain ⟨Z, gZ, aZle, Zlt⟩ := exists_up a j
    have aZ : a < Z := lt_of_le_of_ne aZle (fun eq => naj (eq ▸ gZ))
    have tj : StrictProof.tick j = bit j := rfl
    have fZ : IsFusible Z :=
      Shape.rounded fa gZ (by linarith) (by rw [tj]; linarith) (by rw [tj]; linarith [bit_pos j])
    -- The residue: ξ + 2^{-p}(Z−a) ∈ G_H ∩ (0, 2u), so ξ = u − 2^{-p}(Z−a).
    have gE : EnxLimit.Grid (bit p * (bit e.scale - (e.base - Z))) (hmax g) := by
      have := grid_scale (gSub gmj (gSub gzj gZ)) p
      rwa [phj] at this
    have gS : EnxLimit.Grid (ξ + bit p * (Z - a)) (hmax g) := by
      rw [show ξ + bit p * (Z - a) = (V-bit (hmax g)+ξ - bit p * (bit e.scale - (e.base - a))) +
        bit p * (bit e.scale - (e.base - Z)) - (V - bit (hmax g)) by ring]
      exact gSub (gAdd gAH gE) gV
    have Sl : bit p * (Z - a) < bit (hmax g) := by
      rw [bH]; exact mul_lt_mul_of_pos_left (by linarith) (bit_pos p)
    have Sp : 0 < bit p * (Z - a) := mul_pos (bit_pos p) (by linarith)
    have hS := PullBack.eq_bit_of_grid gS (by linarith) (by linarith)
    have ξδ : ξ = bit p * (bit j - (Z - a)) := by linear_combination hS + bH
    have lim : Limit Z := Leaf_cutcells.limit_by_adjacency fa a1 fZ aZ gZ (by linarith)
    have Z1 : 1 < Z := by linarith
    have tp := pow_bit p
    -- The datum: V−u walks strictly in p steps to Z+1−b_{j*}.
    have lH : l < hmax g := by have := hN.deep; omega
    have ngV : ¬ EnxLimit.Grid (V-bit (hmax g)+ξ - ξ) (p-1 + e.scale) := by
      rw [show V-bit (hmax g)+ξ - ξ = V - bit (hmax g) by ring]
      intro bad
      have g1 := gUp bad (le_max_left (p-1+e.scale) l)
      have g2 := gUp hN.gridV (le_max_right (p-1+e.scale) l)
      have gu := gSub g2 g1
      rw [show V - (V - bit (hmax g)) = bit (hmax g) by ring] at gu
      exact Integration.grid_gap gu (bit_pos _) (bit_lt (max_lt (by omega) lH))
    have gVξ : EnxLimit.Grid (V-bit (hmax g)+ξ - ξ) (hmax g) := by
      rw [show V-bit (hmax g)+ξ - ξ = V - bit (hmax g) by ring]; exact gV
    obtain ⟨wV, loV⟩ := walk_lower_strict wpre e gVξ ngV ξ0 ξu (by omega)
    have hiV : y - 2^(p-1)*ξ < Theorem6.edge e.base (e.idx+1) := by
      have := e.upper
      have : 0 ≤ 2^(p-1)*ξ := by positivity
      linarith
    have twoV : 2 ≤ y - 2^(p-1)*ξ := by
      have := (ReferenceBit.cell_bounds e.base e.idx).1
      linarith [e.one]
    have nbV : ¬ Bottom (y - 2^(p-1)*ξ) := Leaf_visitastage.not_bottom_inside e.occupied loV hiV
    have pp : (2:ℚ)^p = 2^(p-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel p1]
    have TyV : T (y - 2^(p-1)*ξ) = cellR (Z - bit j) 0 := by
      have lo' : Theorem6.edge e.base e.idx ≤ y - 2^(p-1)*ξ := loV.le
      rw [StrictCharts.half_open e.occupied lo' hiV, show y - 2^(p-1)*ξ = y + -(2^(p-1)*ξ) by ring,
        StrictCharts.affine, e.reference, Ty, Leaf_walkapi.cell_zero, ξδ]
      linear_combination (-(bit j - (Z - a))) * tp + (bit p * (bit j - (Z - a))) * pp
    have one : InteriorPrefix (y - 2^(p-1)*ξ) 1 (cellR (Z - bit j) 0) :=
      .step twoV nbV (by rw [TyV]; exact .nil _)
    have full := StrictCharts.append wV one
    rw [Nat.sub_add_cancel p1, show V-bit (hmax g)+ξ - ξ = V - bit (hmax g) by ring] at full
    have fZj : IsFusible (Z - bit j) := limit_sub_grid fZ (by linarith) lim.2.2 gZ
    have Zj1 : 1 ≤ Z - bit j := by
      have := PullBack.bit_le_of_grid_lt (gOne j) gZ Z1
      linarith
    have lag : StrictLag (V - bit (hmax g)) p (Z - bit j) 0 := ⟨fZj, Zj1, full⟩
    -- V has stage at least Z: raise x₀ by u−ξ into the closed charts.
    let Zb : OmegaBase := ⟨Z, fZ, Z1.le⟩
    have stZ1 : OrderedOmegaDerivative Zb (Z + 1) := by
      have := orderedOmegaDerivative_bottom Zb 0 fZ le_rfl
      rwa [Theorem6.edge_zero] at this
    have gR : EnxLimit.Grid (V-bit (hmax g)+ξ + (bit (hmax g) - ξ)) (max l (p + e.scale)) := by
      rw [show V-bit (hmax g)+ξ + (bit (hmax g) - ξ) = V by ring]
      exact gUp hN.gridV (le_max_left _ _)
    have Cle : max l (p + e.scale) ≤ hmax g := max_le (by omega) c1
    have rise := walk_raise wpre e gR (by linarith) (by linarith [bit_le Cle])
      (by have := le_max_right l (p + e.scale); omega) Zb
    have val : T y + 2^(p-1+1) * (bit (hmax g) - ξ) = Z + 1 := by
      rw [Nat.sub_add_cancel p1, Ty, bH, ξδ]
      linear_combination (Z - a) * tp
    rw [val, show V-bit (hmax g)+ξ + (bit (hmax g) - ξ) = V by ring] at rise
    have stV := rise stZ1
    have stR := stage_V_R h Zb stV
    have top : Z + 1 ≤ ref P v n - θ + ξ := by
      have fl := Leaf_loweredge.stage_floor h.failed.ih
        (show ref P v n - θ ≤ P by linarith [h.pos]) stR
      change Z + 1 ≤ _ at fl
      linarith
    have stR' : OrderedOmegaDerivative Zb (ref P v n - θ + (ξ - bit p*(bit j - (Z - a)))) := by
      rw [← ξδ, sub_self, add_zero]; exact stR
    exact ⟨Z, j, fZ, aZ, gZ, jf, by linarith, top, ⟨Zb, rfl, stR'⟩,
      .inr ⟨phj, ξδ, lag, Zb, rfl, stV⟩⟩

/-! ## Consumers -/

/-- `WalkApi`'s `CaseCutCore`: CaseCut without `Z+1 ≤ R+ξ`. -/
theorem caseCutCore_proved : Leaf_walkapi.CaseCutCore := by
  intro C n K k l D P v F g θ X V ξ a ρ f p q z h eq proper pos inf visit s t o ga pf r rl
  obtain ⟨Z, j, fZ, aZ, gZ, jf, small, _top, stage, cases⟩ :=
    caseCutT_proved z h eq proper pos inf visit s t o ga pf r rl
  refine ⟨Z, j, fZ, aZ, gZ, jf, small, stage, cases.imp id ?_⟩
  rintro ⟨c, x, lag, st⟩
  exact ⟨c, x, ⟨_, _, lag⟩, st⟩

/-- `Leaf_cutcells.CaseCut`, for the old wiring. -/
theorem caseCut_proved : Leaf_cutcells.CaseCut := Leaf_datum.caseCut_of_T caseCutT_proved

/-- The cut slots with no hypothesis left: FirstCells (`WalkApi`) and CaseCutT (here). -/
theorem cutCellsT_full : Leaf_datum.CutCellsT :=
  Leaf_datum.cutCellsT_proved Leaf_walkapi.firstCells_proved caseCutT_proved

theorem makeCutT_full : Leaf_datum.MakeCutT := Leaf_datum.makeCutT_proved cutCellsT_full

theorem makeCut_full : Integration.MakeCut := Leaf_datum.makeCut_of_T makeCutT_full

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_casecutcore

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_casecutcore.walk_lower_strict
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_casecutcore.walk_raise
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_casecutcore.trace_stage
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_casecutcore.stage_V_R
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_casecutcore.caseCutT_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_casecutcore.caseCutCore_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_casecutcore.caseCut_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_casecutcore.cutCellsT_full
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_casecutcore.makeCutT_full
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_casecutcore.makeCut_full
