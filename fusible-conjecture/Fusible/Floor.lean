module

public import Fusible.PositiveCommon
public import Fusible.Stage2
public import Fusible.JointWalk

@[expose] public section

/-!
# Floor reduction
Write `m = gapOf v`,
`M = h(v)+1+n`, `d = b_M = gapOf v / 2^n`, `u = b_H` with `H = h(g)`, `L = Z v = v+2m`,
`c = L−d`, `R₀ = v+1−d`, `r = ref P v n`, `R = r−θ`, `P₀ = P−θ/2`.

For either tail, `Normal` supplies the width depth, `D ≤ l`, `l+6 ≤ H`, `X`,
`V` and `F = V−u+θ`. `VL` (`V−u ≥ L`) and `wide` (`H ≥ M+4`) are
**proved** here, so `PositiveCommon.Tail` is built from `Normal`, never assumed.

Main results: `wide` (H ≥ M+4), `R_grid`/`base_le_R` (R even on grid H, `R₀ ≤ R`, i.e. θ ≤ f),
`VL`, `split`/`edge_le`/`lt_edge` (X,V legal at P₀ in the window), `floorSplit`
(Stage2's FloorSplit), `R_infinite` (R occupied, infinite), `tail` (PositiveCommon.Tail on
a positive tail), `jointData` and `joint_big` (`JointWalk` inputs).
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Floor
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_succ bit_lt)

/-- The original failed pair after normalization (5), either tail. Producers: width row (`rowDepth`), roof persistence / weight bound / competing credit (`Dl`, `lH`,
`X`), initial roofs / digit facts (`V`, `FV`).
`rowDepth` is `M ≤ D+2` for `W = b_D`: carry has `W < d` (D > M), edge `W = 2d` (D = M−1),
bottom `W = 4m` with n = 0 (D = M−2). -/
structure Normal (C : ℕ) (P v F g : ℚ) (n : ℕ) (θ X V : ℚ) (D l : ℕ) : Prop where
  failed : MinimalFailure.Failed C P v F g n
  θ0 : 0 ≤ θ
  small : θ < bit (hmax g)
  rowDepth : hmax v + 1 + n ≤ D + 2
  Dl : D ≤ l
  lH : l + 6 ≤ hmax g
  fX : IsFusible X
  XL : Z v ≤ X
  Xgrid : EnxLimit.Grid X l
  gX : g = X + bit (hmax g)
  Vomega : InfiniteLeftRank V
  Vgrid : EnxLimit.Grid V l
  FV : F = V - bit (hmax g) + θ

/-! ## Grid arithmetic -/

theorem not_grid_bit (k : ℕ) : ¬ EnxLimit.Grid (bit (k+1)) k := by
  rintro ⟨U, hU⟩
  have e : (U:ℚ) = bit (k+1) * 2^k := by rw [hU]; field_simp
  have key : (2:ℚ) * U = 1 := by
    rw [e, bit_succ]; unfold bit; field_simp
  have : (2 * U : ℤ) = 1 := by exact_mod_cast key
  omega

theorem gap_div (v : ℚ) (n : ℕ) : gapOf v / 2^n = bit (hmax v + 1 + n) := by
  unfold gapOf; rw [div_div, ← pow_add]

theorem bit_zero' : bit 0 = 1 := by norm_num [Theorem6.bit]

theorem grid_one (k : ℕ) : EnxLimit.Grid (1:ℚ) k := by
  simpa using gUp (PositiveCommon.grid_bit 0) (Nat.zero_le k)

/-- `v`, `L = Z v` and `2m` lie on every grid from `h(v)+1` on. -/
theorem grid_v {v : ℚ} (fv : IsFusible v) {k : ℕ} (hk : hmax v + 1 ≤ k) :
    EnxLimit.Grid v k ∧ EnxLimit.Grid (Z v) k ∧ EnxLimit.Grid (2 * gapOf v) k := by
  have gv := Splits.gridF fv (by omega : hmax v ≤ k)
  have g2 : EnxLimit.Grid (2 * gapOf v) k := by
    rw [two_gapOf]; exact gUp (PositiveCommon.grid_bit _) (by omega)
  refine ⟨gv, ?_, g2⟩
  change EnxLimit.Grid (v + 2 * gapOf v) k
  exact gAdd gv g2

namespace Normal
variable {C : ℕ} {P v F g : ℚ} {n : ℕ} {θ X V : ℚ} {D l : ℕ}

theorem sum (h : Normal C P v F g n θ X V D l) : F + g = 2*P - 1 := by
  have := h.failed.row.split.value; linarith

/-- The arms of (5) sum to `2P₀ − 1`. -/
theorem VX_sum (h : Normal C P v F g n θ X V D l) : V + X = 2*P - 1 - θ := by
  linarith [h.sum, h.FV, h.gX]

/-- "The width calculation gives H ≥ M+4" (`D ≥ M−2`, `D ≤ l`, `l+6 ≤ H`). -/
theorem wide (h : Normal C P v F g n θ X V D l) : hmax v + 1 + n + 4 ≤ hmax g := by
  have := h.rowDepth; have := h.Dl; have := h.lH; omega

/-- `V−u ≥ L` by rounding F down on grid H (L is on grid `h(v)+1 ≤ H`). -/
theorem VL (h : Normal C P v F g n θ X V D l) : Z v ≤ V - bit (hmax g) := by
  have row := h.failed.row
  have gZ := (grid_v row.iv.1 (k := hmax g) (by have := h.wide; omega)).2.1
  have gV : EnxLimit.Grid (V - bit (hmax g)) (hmax g) :=
    gSub (gUp h.Vgrid (by have := h.lH; omega)) (PositiveCommon.grid_bit _)
  exact PositiveCommon.grid_le gV gZ (by linarith [row.high.1, h.FV, h.small])

/-- R is even on grid H, i.e. on grid `H−1`: `R = V + X − c` with V, X on `G_l`
and `c = L−d` on `G_M`. -/
theorem R_grid (h : Normal C P v F g n θ X V D l) :
    EnxLimit.Grid (ref P v n - θ) (hmax g - 1) := by
  have row := h.failed.row
  have k1 : hmax v + 1 + n ≤ hmax g - 1 := by have := h.wide; omega
  obtain ⟨gv, -, g2⟩ := grid_v row.iv.1 (k := hmax g - 1) (by omega)
  have gd : EnxLimit.Grid (gapOf v / 2^n) (hmax g - 1) := by
    rw [gap_div]; exact gUp (PositiveCommon.grid_bit _) k1
  have lk : l ≤ hmax g - 1 := by have := h.lH; omega
  have e : ref P v n - θ = V + X - v - 2 * gapOf v + gapOf v / 2^n := by
    rw [PositiveCommon.ref_eq]; linarith [h.VX_sum]
  rw [e]
  exact gAdd (gSub (gSub (gAdd (gUp h.Vgrid lk) (gUp h.Xgrid lk)) gv) g2) gd

theorem bit_H (h : Normal C P v F g n θ X V D l) : bit (hmax g) < bit (hmax g - 1) :=
  bit_lt (by have := h.lH; omega)

/-- `R₀ ≤ R`, both on grid `H−1` and `R₀ ≤ r < R + 2u`. Equivalently θ ≤ f. -/
theorem base_le_R (h : Normal C P v F g n θ X V D l) :
    v + 1 - gapOf v / 2^n ≤ ref P v n - θ := by
  have row := h.failed.row
  have k1 : hmax v + 1 + n ≤ hmax g - 1 := by have := h.wide; omega
  obtain ⟨gv, -, -⟩ := grid_v row.iv.1 (k := hmax g - 1) (by omega)
  have gd : EnxLimit.Grid (gapOf v / 2^n) (hmax g - 1) := by
    rw [gap_div]; exact gUp (PositiveCommon.grid_bit _) k1
  exact PositiveCommon.grid_le h.R_grid (gSub (gAdd gv (grid_one _)) gd)
    (by linarith [PositiveCommon.base_le_ref row, h.small, h.bit_H])

/-- "Since θ ≤ f, P₀ remains in the window" (lower edge, closed). -/
theorem edge_le (h : Normal C P v F g n θ X V D l) : Theorem6.edge v n ≤ P - θ/2 := by
  change v + gapOf v + 1 - gapOf v / 2^n ≤ P - θ/2
  linarith [h.base_le_R, PositiveCommon.ref_eq P v n]

theorem lt_edge (h : Normal C P v F g n θ X V D l) : P - θ/2 < Theorem6.edge v (n+1) := by
  change P - θ/2 < v + gapOf v + 1 - gapOf v / 2^(n+1)
  linarith [(PositiveCommon.window_bounds h.failed.row).2, h.θ0]

/-- The arms X, V are at least L and sum to `2P₀−1`, so they give a legal split. -/
theorem split (h : Normal C P v F g n θ X V D l) : Split (P - θ/2) V X := by
  have row := h.failed.row
  refine ⟨(h.Vomega 0).fusible, h.fX, ?_, by linarith [h.VX_sum]⟩
  rw [abs_lt]
  constructor <;> linarith [h.VX_sum, h.XL, h.VL, bit_pos (hmax g),
    PositiveCommon.parent_lt row, h.θ0]

/-- Stage2's floor reduction hypothesis on the actual pair. -/
theorem floorSplit (h : Normal C P v F g n θ X V D l) :
    Stage2.FloorSplit P V (ref P v n - θ) :=
  Stage2.floorSplit_of_failed h.failed h.θ0 h.edge_le h.split

theorem stageFacts (h : Normal C P v F g n θ X V D l) :
    BigRows.StageFacts P V (ref P v n - θ) :=
  Stage2.stageFacts_of_failed h.failed h.θ0 h.edge_le h.split

/-- R is occupied and infinite. Strict `P₀`: the stage of V passes through
the fusion and the strict window to R (also at `P₀ = P`). Lower equality: `R = R₀`, a pure
cell over a base ≥ 2. Same mechanism as `transfer`, without `Tail`. -/
theorem R_infinite (h : Normal C P v F g n θ X V D l) : InfiniteLeftRank (ref P v n - θ) := by
  have row := h.failed.row
  rw [← Stage2.ref_shift P v θ n]
  rcases h.edge_le.eq_or_lt with edge | strict
  · rw [← edge, PositiveCommon.ref_eq]
    have tick : gapOf v / 2^n = bit (hmax v + n + 1) := by
      unfold gapOf bit
      rw [div_div, ← pow_add, show hmax v + 1 + n = hmax v + n + 1 by omega]
    unfold Theorem6.edge Theorem6.S
    rw [tick]
    convert StageTransfer.bottom_reference_infinite row.iv.1 row.band n using 1
    ring
  · exact (StageTransfer.stage_transfer_window (m := 0) h.failed.ih row.iv.1
      strict h.lt_edge (by linarith [h.θ0]) ((orderedOmegaDerivative_one_iff V).mpr h.Vomega)
      h.fX h.split).infinite

theorem R_fusible (h : Normal C P v F g n θ X V D l) : IsFusible (ref P v n - θ) :=
  (h.R_infinite 0).fusible

theorem r_fusible (h : Normal C P v F g n θ X V D l) : IsFusible (ref P v n) :=
  membership h.failed.row.lim.1 h.failed.row.iv h.failed.ih

theorem r_lt (h : Normal C P v F g n θ X V D l) : ref P v n < P := by
  have b := (reference_bracket h.failed.row h.failed.ih).2.1
  simp only [S] at b
  linarith [gapOf_pos (ref P v n)]

/-- g = SX is exact on grid H: X on `G_(H−1)` and `g − X = u`. -/
theorem g_exact (h : Normal C P v F g n θ X V D l) : ¬ EnxLimit.Grid g (hmax g - 1) := by
  intro gg
  have lk : l ≤ hmax g - 1 := by have := h.lH; omega
  have e : bit (hmax g) = g - X := by linarith [h.gX]
  have hb : EnxLimit.Grid (bit (hmax g - 1 + 1)) (hmax g - 1) := by
    rw [Nat.sub_add_cancel (by have := h.lH; omega : 1 ≤ hmax g), e]
    exact gSub gg (gUp h.Xgrid lk)
  exact not_grid_bit _ hb

/-- The premises on a positive tail, with `VL` and `wide` proved here. -/
theorem tail (h : Normal C P v F g n θ X V D l) {K : ℕ} (pos : 0 < θ)
    (θgrid : EnxLimit.Grid θ (K+1)) (θexact : ¬ EnxLimit.Grid θ K) (deep : hmax g ≤ K)
    (Fgrid : EnxLimit.Grid F (K+1)) (Fexact : ¬ EnxLimit.Grid F K)
    (rgrid : EnxLimit.Grid (ref P v n) (K+1)) (rexact : ¬ EnxLimit.Grid (ref P v n) K) :
    PositiveCommon.Tail C P v F g n θ X V K :=
  { failed := h.failed, pos := pos, small := h.small, θgrid := θgrid, θexact := θexact,
    deep := deep, Fgrid := Fgrid, Fexact := Fexact, rgrid := rgrid, rexact := rexact,
    wide := h.wide, fX := h.fX, XL := h.XL, gX := h.gX, Vomega := h.Vomega,
    Vgrid := gUp h.Vgrid (by have := h.lH; omega), FV := h.FV, VL := h.VL }

/-- `JointWalk`'s `JointData` on the actual points, with `k0 = min(D,M)`, `Hm = H−1`,
`c = L − b_M`, `R = r − θ`, `R₀ = v+1−b_M`. All fields except the seven arguments
(digits, roofs, last g scale, weight) are proved. -/
theorem jointData (h : Normal C P v F g n θ X V D l)
    (low_zero : ∀ k, min D (hmax v + 1 + n) ≤ k → k < hmax v + 1 + n →
      Joint.dig (F + g) (k+1) = 0)
    (FP0 : Joint.roofAt F (min D (hmax v + 1 + n)) < P)
    (GP0 : Joint.roofAt g (min D (hmax v + 1 + n)) < P)
    (infF : ∀ k, min D (hmax v + 1 + n) ≤ k → k ≤ hmax g - 1 →
      InfiniteLeftRank (Joint.roofAt F k))
    (infG : ∀ k, min D (hmax v + 1 + n) ≤ k → k ≤ l → InfiniteLeftRank (Joint.roofAt g k))
    (finG : ¬ InfiniteLeftRank (Joint.roofAt g (l+1)))
    (weight : Joint.wt (Joint.roofAt g l - g) l (hmax g - 1 + 1) ≤ l + 2) :
    Joint.JointData P F g (ref P v n) (Z v - bit (hmax v + 1 + n)) (ref P v n - θ)
      (v + 1 - bit (hmax v + 1 + n)) V (min D (hmax v + 1 + n)) (hmax v + 1 + n) l
      (hmax g - 1) := by
  have row := h.failed.row
  have hZ : Z v = v + 2 * gapOf v := rfl
  have wd := h.wide
  have lH := h.lH
  obtain ⟨gvM, gZM, -⟩ := grid_v row.iv.1 (k := hmax v + 1 + n) (by omega)
  exact
  { k0M := min_le_right _ _
    MHm := by omega
    k0l := (min_le_left _ _).trans h.Dl
    lHm := by omega
    fF := row.split.left
    fg := row.split.right
    fr := h.r_fusible
    F2 := by linarith [row.high.1, row.band, gapOf_pos v]
    g2 := by linarith [row.high.2, row.band, gapOf_pos v]
    rP := h.r_lt
    nF := h.failed.offGrid
    gH := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ hmax g)]
      exact Splits.gridF row.split.right le_rfl
    ng := h.g_exact
    sum := by linarith [h.sum, PositiveCommon.ref_eq P v n, gap_div v n]
    cM := gSub gZM (PositiveCommon.grid_bit _)
    R0M := gSub (gAdd gvM (grid_one _)) (PositiveCommon.grid_bit _)
    R0r := by have := PositiveCommon.base_le_ref row; rw [gap_div] at this; exact this
    rR0 := by
      have w := (PositiveCommon.window_bounds row).2
      have e2 : gapOf v / 2^n = 2 * (gapOf v / 2^(n+1)) := by
        rw [pow_succ, ← div_div]; ring
      linarith [PositiveCommon.ref_eq P v n, gap_div v n]
    R01 := by
      have hb : bit (hmax v + 1 + n) < bit 0 := bit_lt (by omega)
      linarith [row.band, bit_zero']
    low_zero := low_zero
    RHm := h.R_grid
    Rr := by linarith [h.θ0]
    rR := by linarith [h.small, h.bit_H]
    VHm := gUp h.Vgrid (by omega)
    VF := by linarith [h.FV, h.θ0, h.bit_H]
    FV := by linarith [h.FV, h.small]
    FP0 := FP0
    GP0 := GP0
    infF := infF
    infG := infG
    finG := finG
    weight := weight }

/-- Joint walk on the actual pair: `JointData` from `jointData` and the split
classification from `Stage2.split_of_ih`. -/
theorem joint_big (h : Normal C P v F g n θ X V D l) (gain : BigRows.GainInput P)
    (low_zero : ∀ k, min D (hmax v + 1 + n) ≤ k → k < hmax v + 1 + n →
      Joint.dig (F + g) (k+1) = 0)
    (FP0 : Joint.roofAt F (min D (hmax v + 1 + n)) < P)
    (GP0 : Joint.roofAt g (min D (hmax v + 1 + n)) < P)
    (infF : ∀ k, min D (hmax v + 1 + n) ≤ k → k ≤ hmax g - 1 →
      InfiniteLeftRank (Joint.roofAt F k))
    (infG : ∀ k, min D (hmax v + 1 + n) ≤ k → k ≤ l → InfiniteLeftRank (Joint.roofAt g k))
    (finG : ¬ InfiniteLeftRank (Joint.roofAt g (l+1)))
    (weight : Joint.wt (Joint.roofAt g l - g) l (hmax g - 1 + 1) ≤ l + 2)
    (six : ∀ i j, BigRows.LowStage V i j →
      hmax (ref P v n - θ) < 2^(i+1)*(hmax g - 1 + 1 + j + 4) + (2^(i+1))^3)
    (startH : 2^(6 * min D (hmax v + 1 + n) + 1) ≤ hmax (v + 1 - bit (hmax v + 1 + n))) :
    BigRows.Big (Joint.roofAt F (min D (hmax v + 1 + n))) ∨
      BigRows.Big (Joint.roofAt g (min D (hmax v + 1 + n))) :=
  Joint.joint_big gain (h.jointData low_zero FP0 GP0 infF infG finG weight)
    (Stage2.split_of_ih h.failed.ih) six startH

end Normal
end FusibleNumber.TheoremC.HeightBridge.EB.Floor

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.not_grid_bit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.gap_div
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.grid_v
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.wide
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.VL
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.R_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.base_le_R
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.edge_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.lt_edge
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.floorSplit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.stageFacts
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.R_infinite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.R_fusible
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.g_exact
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.tail
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.jointData
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.joint_big
