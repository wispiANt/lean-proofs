module

public import Fusible.MinimalFailure
public import Fusible.InfiniteLeftRank
public import Fusible.MatchedPrice
public import Fusible.LemmaEH

@[expose] public section

/-!
# Positive tail, common reduction

Write `N = K+1`, `ε = bit N`, `H = hmax g`, `u = bit H`, `r = ref P v n`, `t = hmax F`,
`R = r - θ`, `R₀ = v + 1 - d` with `d = gapOf v / 2^n`.

* `Tail` holds the premises on a failed row.
* `Descent`, `AdjacentCellTest`, `FiniteEnd` and the stage transfer in `Imports`
  are the imported chart, finite-roof, finite-rank and stage facts. They are explicit
  hypotheses, never axioms.
* `common` proves the output `Common` that the price and pull-back steps consume.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon
open GapA2 Cell EnxLimit Freeze
open FusibleNumber.Theorem6 (bit bit_pos bit_succ)

/-! ## Grid arithmetic -/

theorem grid_bit (k : ℕ) : EnxLimit.Grid (bit k) k := ⟨1, by simp⟩

/-- Removing the last bit of a point of exact depth `K+1` lands on grid `K`. -/
theorem grid_drop {x : ℚ} {K : ℕ} (g : EnxLimit.Grid x (K+1)) (ng : ¬ EnxLimit.Grid x K) :
    EnxLimit.Grid (x - bit (K+1)) K := by
  obtain ⟨U, rfl⟩ := g
  rcases Int.even_or_odd U with ⟨W, hW⟩ | ⟨W, hW⟩
  · exact absurd ⟨W, by rw [hW, pow_succ]; push_cast; field_simp; ring⟩ ng
  · refine ⟨W, ?_⟩
    rw [hW, pow_succ]; push_cast; field_simp; ring

/-- Two points of one grid closer than its tick are ordered weakly. -/
theorem grid_le {a b : ℚ} {k : ℕ} (ga : EnxLimit.Grid a k) (gb : EnxLimit.Grid b k)
    (lt : b < a + bit k) : b ≤ a := by
  obtain ⟨A, rfl⟩ := ga
  obtain ⟨B, rfl⟩ := gb
  have pk : (0:ℚ) < 2^k := by positivity
  have l1 : (B:ℚ) < A + 1 := by
    have e : (A:ℚ)/2^k + bit k = (A+1)/2^k := by simp only [bit]; ring
    rw [e, div_lt_div_iff_of_pos_right pk] at lt
    exact lt
  have l2 : B < A + 1 := by exact_mod_cast l1
  have l3 : (B:ℚ) ≤ A := by exact_mod_cast (show B ≤ A by omega)
  exact div_le_div_of_nonneg_right l3 pk.le

theorem bit_le_of_grid {x : ℚ} {k : ℕ} (g : EnxLimit.Grid x k) (pos : 0 < x) : bit k ≤ x :=
  grid_le g (grid_bit k) (by linarith)

theorem two_sub_bit_drop (j : ℕ) : (2:ℚ) - bit (j+1) - bit (j+1) = 2 - bit j := by
  rw [bit_succ]; ring

/-! ## The row: window and reference formulas -/

section Row
variable {C : ℕ} {P v F g : ℚ} {n : ℕ}

theorem window_bounds (row : InputN C P v F g n) :
    v + gapOf v + 1 - gapOf v / 2^n ≤ P ∧ P < v + gapOf v + 1 - gapOf v / 2^(n+1) := by
  obtain ⟨-, -, -, -, mem⟩ := row.iv
  simp only [S, add_sub_cancel_left] at mem
  exact Set.mem_Ico.mp mem

theorem ref_eq (P v : ℚ) (n : ℕ) :
    ref P v n = 2*P - 1 - v - 2*gapOf v + gapOf v / 2^n := by
  simp only [ref, partner, S]; ring

/-- `R₀ ≤ r`: the lower window endpoint. -/
theorem base_le_ref (row : InputN C P v F g n) : v + 1 - gapOf v / 2^n ≤ ref P v n := by
  rw [ref_eq]; linarith [(window_bounds row).1]

/-- `P - 1 < L`, part of (2). -/
theorem parent_lt (row : InputN C P v F g n) : P < Z v + 1 := by
  have hi := (window_bounds row).2
  have d1 : 0 < gapOf v / 2^(n+1) := div_pos (gapOf_pos v) (by positivity)
  have hZ : Z v = v + 2 * gapOf v := rfl
  linarith [gapOf_pos v]

/-- A legal occupied split of a lowered parent `P - δ/2` in the same window. Both arms are
at least `L`. IH at `P` gives occupancy of `r - δ` and prices both arms against it
(the split `F_ξ, g` at `P_ξ` and the split `X, V` at `P_0`). -/
theorem lowered_split (row : InputN C P v F g n) (ih : IH P) {a b δ : ℚ}
    (fa : IsFusible a) (fb : IsFusible b) (la : Z v ≤ a) (lb : Z v ≤ b)
    (sum : a + b = 2*P - 1 - δ) (pos : 0 < δ)
    (room : v + 1 - gapOf v / 2^n + δ ≤ ref P v n) :
    IsFusible (ref P v n - δ) ∧ hmax a ≤ hmax (ref P v n - δ) ∧
      hmax b ≤ hmax (ref P v n - δ) := by
  have PL := parent_lt row
  have legal : |a - b| < 1 := by rw [abs_lt]; constructor <;> linarith
  have value : P - δ/2 = (a + b + 1)/2 := by linarith
  obtain ⟨fQ, ha, hb⟩ := Splits.fuse_lb fa fb legal value
  obtain ⟨fv, fs, lt, gap, -⟩ := row.iv
  have wb := window_bounds row
  rw [ref_eq] at room
  have window : InIv v (S v) (P - δ/2) n := by
    refine ⟨fv, fs, lt, gap, ?_⟩
    rw [Set.mem_Ico]
    simp only [S, add_sub_cancel_left]
    constructor <;> linarith
  obtain ⟨fr, hr⟩ := ih (P - δ/2) fQ (by linarith) v (S v) n window
  have e : partner v (S v) (P - δ/2) n = ref P v n - δ := by
    simp only [ref, partner]; ring
  rw [e] at fr hr
  exact ⟨fr, by omega, by omega⟩

end Row

/-! ## Positive-tail premises -/

/-- A failed residual
row (`Failed`: InputN, IH, attainment, Outside, strict loss `h(r) < t`), positive
tail `0 < θ < u` of exact depth `N = K+1 > H`, `ν(F) = ν(r) = N`, the arms `g = SX = X+u`
and `F = V - u + θ` of (5) and rows, `V ∈ Ω` on grid `H`,
`V - u ≥ L` and the width bound `H ≥ M + 4`. -/
structure Tail (C : ℕ) (P v F g : ℚ) (n : ℕ) (θ X V : ℚ) (K : ℕ) : Prop where
  failed : MinimalFailure.Failed C P v F g n
  pos : 0 < θ
  small : θ < bit (hmax g)
  θgrid : EnxLimit.Grid θ (K+1)
  θexact : ¬ EnxLimit.Grid θ K
  deep : hmax g ≤ K
  Fgrid : EnxLimit.Grid F (K+1)
  Fexact : ¬ EnxLimit.Grid F K
  rgrid : EnxLimit.Grid (ref P v n) (K+1)
  rexact : ¬ EnxLimit.Grid (ref P v n) K
  wide : hmax v + 1 + n + 4 ≤ hmax g
  fX : IsFusible X
  XL : Z v ≤ X
  gX : g = X + bit (hmax g)
  Vomega : InfiniteLeftRank V
  Vgrid : EnxLimit.Grid V (hmax g)
  FV : F = V - bit (hmax g) + θ
  VL : Z v ≤ V - bit (hmax g)

/-! ## Imported facts (explicit hypotheses) -/

/-- Imported finite-roof law with a singleton deficit, as the adjacent cell test
(imports 2).
At an occupied grid point `x` on grid `k`, a finite occupied next grid point makes the
half tick cost exactly one unit. Used only at `x = F - ε`, `k = N - 1`. -/
def AdjacentCellTest (x : ℚ) (k : ℕ) : Prop :=
  IsFusible (x + bit k) → ¬ InfiniteLeftRank (x + bit k) →
    hmax (x + bit (k+1)) = hmax x + 1

/-- Imported chart facts for one start `x₀` of exact depth `N = K+1`. Strict descent above 2 takes `p` canonical steps to an endpoint
`e` of exact depth `j = N - p`. The endpoint is a pure cell `𝒞(a,i)` over `a ≥ 1` exactly
for infinite starts, and otherwise lies in `[15/8, 2)`. Subtracting `ε` follows the same
number of affine steps to `e - b_j`, allowing lower equality. -/
structure Descent (x₀ : ℚ) (K : ℕ) where
  p : ℕ
  e : ℚ
  j : ℕ
  trace : CellTrace 2 x₀ p e
  depth : p + j = K + 1
  jpos : 1 ≤ j
  egrid : EnxLimit.Grid e j
  eexact : ¬ EnxLimit.Grid e (j - 1)
  stop : (∃ a i, IsFusible a ∧ 1 ≤ a ∧ e = cellR a i) ∨ (15/8 ≤ e ∧ e < 2)
  pure_iff : (∃ a i, IsFusible a ∧ 1 ≤ a ∧ e = cellR a i) ↔ InfiniteLeftRank x₀
  shift : CellTrace 1 (x₀ - bit (K+1)) p (e - bit j)

/-- Imported finite-rank price classification.
For finite F the infinite right neighbour forces the singleton deficit: F ends at `2 - b_j`
with exact rank `j + 1`. -/
def FiniteEnd {F : ℚ} {K : ℕ} (d : Descent F K) : Prop :=
  ¬ InfiniteLeftRank F →
    d.e = 2 - bit d.j ∧ HasLeftRank (d.j+1) F ∧ ¬ HasLeftRank (d.j+2) F

/-- The imported facts used. `transfer` is the stage transfer from V through the
legal split `X, V` at `P_0` to `R`, including the lower-equality case `R = R₀`. -/
structure Imports (P v F : ℚ) (n : ℕ) (θ V : ℚ) (K : ℕ) (dF : Descent F K) : Prop where
  adjacent : AdjacentCellTest (F - bit (K+1)) K
  transfer : InfiniteLeftRank V → InfiniteLeftRank (ref P v n - θ)
  finiteEnd : FiniteEnd dF

/-! ## Common conclusions -/

/-- Conclusions. `stage`: R occupied, infinite, pricing V and X.
`truncation`: every proper truncation `ξ` of θ at depth `k ≥ H`.
`thirteen`: (13), `h(F-ε) ≤ h(r-ε) ≤ h(r)-1 ≤ t-2`.
`upper`: `F+ε` occupied, at most r, infinite.
`priceF`, `priceR`: heights along the two descents and their ε-shifts.
`fourteen`: (14) for finite F. -/
structure Common (P v F g : ℚ) (n : ℕ) (θ X V : ℚ) (K : ℕ)
    (dF : Descent F K) (dr : Descent (ref P v n) K) : Prop where
  stage : IsFusible (ref P v n - θ) ∧ InfiniteLeftRank (ref P v n - θ) ∧
    hmax V ≤ hmax (ref P v n - θ) ∧ hmax X ≤ hmax (ref P v n - θ)
  truncation : ∀ (ξ : ℚ) (k : ℕ), hmax g ≤ k → EnxLimit.Grid ξ k → 0 ≤ ξ → ξ < θ →
    θ < ξ + bit k →
    IsFusible (V - bit (hmax g) + ξ) ∧ IsFusible (ref P v n - θ + ξ) ∧
      hmax (V - bit (hmax g) + ξ) ≤ hmax (ref P v n - θ + ξ)
  lower : IsFusible (F - bit (K+1)) ∧ IsFusible (ref P v n - bit (K+1))
  thirteen : hmax (F - bit (K+1)) ≤ hmax (ref P v n - bit (K+1)) ∧
    hmax (ref P v n - bit (K+1)) + 1 ≤ hmax (ref P v n) ∧ hmax (ref P v n) + 1 ≤ hmax F
  upper : IsFusible (F + bit (K+1)) ∧ F + bit (K+1) ≤ ref P v n ∧
    InfiniteLeftRank (F + bit (K+1))
  priceF : hmax F = dF.p + hmax dF.e ∧
    hmax (F - bit (K+1)) = dF.p + hmax (dF.e - bit dF.j)
  priceR : hmax (ref P v n) = dr.p + hmax dr.e ∧
    hmax (ref P v n - bit (K+1)) = dr.p + hmax (dr.e - bit dr.j)
  fourteen : ¬ InfiniteLeftRank F →
    3 ≤ dF.j ∧ dF.e = 2 - bit dF.j ∧ hmax F = K + 1 + dF.j + 2 ∧
      hmax (F - bit (K+1)) + 2 = hmax F ∧
      HasLeftRank (dF.j+1) F ∧ ¬ HasLeftRank (dF.j+2) F

/-! ## Proofs -/

namespace Tail
variable {C : ℕ} {P v F g : ℚ} {n : ℕ} {θ X V : ℚ} {K : ℕ}

theorem sum (h : Tail C P v F g n θ X V K) : F + g = 2*P - 1 := by
  have := h.failed.row.split.value; linarith

theorem ref_lt (h : Tail C P v F g n θ X V K) : ref P v n < P := by
  have b := (reference_bracket h.failed.row h.failed.ih).2.1
  simp only [S] at b
  linarith [gapOf_pos (ref P v n)]

theorem F_lt_ref (h : Tail C P v F g n θ X V K) : F < ref P v n :=
  (reference_bracket h.failed.row h.failed.ih).1

theorem ref_fusible (h : Tail C P v F g n θ X V K) : IsFusible (ref P v n) :=
  membership h.failed.row.lim.1 h.failed.row.iv h.failed.ih

/-- `R = r - θ` lies on grid H: `R = (V - u) + g - c` with `c = L - d` on grid `M ≤ H`. -/
theorem R_grid (h : Tail C P v F g n θ X V K) :
    EnxLimit.Grid (ref P v n - θ) (hmax g) := by
  have row := h.failed.row
  have hv : hmax v ≤ hmax g := by have := h.wide; omega
  have gv : EnxLimit.Grid v (hmax g) := Splits.gridF row.iv.1 hv
  have gg : EnxLimit.Grid g (hmax g) := Splits.gridF row.split.right le_rfl
  have g2 : EnxLimit.Grid (2 * gapOf v) (hmax g) := by
    rw [two_gapOf]; exact gUp (grid_bit _) hv
  have gd : EnxLimit.Grid (gapOf v / 2^n) (hmax g) := by
    have e : gapOf v / 2^n = bit (hmax v + 1 + n) := by
      unfold gapOf; rw [div_div, ← pow_add]
    rw [e]; exact gUp (grid_bit _) (by have := h.wide; omega)
  have gu : EnxLimit.Grid (V - bit (hmax g)) (hmax g) := gSub h.Vgrid (grid_bit _)
  have e : ref P v n - θ = (V - bit (hmax g)) + g - v - 2 * gapOf v + gapOf v / 2^n := by
    rw [ref_eq]; linarith [h.sum, h.FV]
  rw [e]
  exact gAdd (gSub (gSub (gAdd gu gg) gv) g2) gd

/-- `R₀ ≤ R`: both on grid H and `R₀ ≤ r = R + θ < R + u`. This is `θ ≤ f`. -/
theorem base_le_R (h : Tail C P v F g n θ X V K) :
    v + 1 - gapOf v / 2^n ≤ ref P v n - θ := by
  have hv : hmax v ≤ hmax g := by have := h.wide; omega
  have g1 : EnxLimit.Grid (1:ℚ) (hmax g) := by
    simpa using gUp (grid_bit 0) (Nat.zero_le (hmax g))
  have gd : EnxLimit.Grid (gapOf v / 2^n) (hmax g) := by
    have e : gapOf v / 2^n = bit (hmax v + 1 + n) := by
      unfold gapOf; rw [div_div, ← pow_add]
    rw [e]; exact gUp (grid_bit _) (by have := h.wide; omega)
  have g0 : EnxLimit.Grid (v + 1 - gapOf v / 2^n) (hmax g) :=
    gSub (gAdd (Splits.gridF h.failed.row.iv.1 hv) g1) gd
  exact grid_le h.R_grid g0 (by linarith [base_le_ref h.failed.row, h.small])

/-- For a proper truncation `ξ` of θ cut at depth `k ≥ H`,
`F_ξ = V - u + ξ` is occupied by rounding down F, and IH at `P_ξ = P - (θ-ξ)/2`
gives occupancy of `R + ξ` and `h(F_ξ) ≤ h(R + ξ)`. -/
theorem truncation (h : Tail C P v F g n θ X V K) {ξ : ℚ} {k : ℕ} (Hk : hmax g ≤ k)
    (gξ : EnxLimit.Grid ξ k) (ξ0 : 0 ≤ ξ) (lt : ξ < θ) (cut : θ < ξ + bit k) :
    IsFusible (V - bit (hmax g) + ξ) ∧ IsFusible (ref P v n - θ + ξ) ∧
      hmax (V - bit (hmax g) + ξ) ≤ hmax (ref P v n - θ + ξ) := by
  have row := h.failed.row
  have hZ : Z v = v + 2 * gapOf v := rfl
  have gB : EnxLimit.Grid (V - bit (hmax g) + ξ) k :=
    gAdd (gSub (gUp h.Vgrid Hk) (gUp (grid_bit _) Hk)) gξ
  have fF : IsFusible F := row.split.left
  have fB : IsFusible (V - bit (hmax g) + ξ) :=
    Shape.rounded fF gB (by linarith [h.VL, row.band, gapOf_pos v])
      (show V - bit (hmax g) + ξ - bit k < F by rw [h.FV]; linarith [bit_pos k])
      (show F < V - bit (hmax g) + ξ + bit k by rw [h.FV]; linarith)
  have room : v + 1 - gapOf v / 2^n + (θ - ξ) ≤ ref P v n := by
    linarith [h.base_le_R]
  obtain ⟨fr, ha, -⟩ := lowered_split row h.failed.ih fB row.split.right
    (by linarith [h.VL]) row.high.2 (by linarith [h.sum, h.FV]) (by linarith) room
  have e : ref P v n - (θ - ξ) = ref P v n - θ + ξ := by ring
  rw [e] at fr ha
  exact ⟨fB, fr, ha⟩

/-- (ξ = 0 with X, V): the split `X, V` at `P_0` prices both arms
against the occupied `R`, and the imported stage transfer makes R infinite. -/
theorem stage (h : Tail C P v F g n θ X V K)
    (transfer : InfiniteLeftRank V → InfiniteLeftRank (ref P v n - θ)) :
    IsFusible (ref P v n - θ) ∧ InfiniteLeftRank (ref P v n - θ) ∧
      hmax V ≤ hmax (ref P v n - θ) ∧ hmax X ≤ hmax (ref P v n - θ) := by
  have fV : IsFusible V := (h.Vomega 0).fusible
  have room : v + 1 - gapOf v / 2^n + θ ≤ ref P v n := by linarith [h.base_le_R]
  obtain ⟨fr, hx, hv⟩ := lowered_split h.failed.row h.failed.ih h.fX fV h.XL
    (by linarith [h.VL, bit_pos (hmax g)]) (by linarith [h.sum, h.FV, h.gX]) h.pos room
  exact ⟨fr, transfer h.Vomega, hv, hx⟩

theorem eps_le_theta (h : Tail C P v F g n θ X V K) : bit (K+1) ≤ θ :=
  bit_le_of_grid h.θgrid h.pos

/-- The last proper truncation `ξ = θ - ε`. -/
theorem last (h : Tail C P v F g n θ X V K) :
    IsFusible (F - bit (K+1)) ∧ IsFusible (ref P v n - bit (K+1)) ∧
      hmax (F - bit (K+1)) ≤ hmax (ref P v n - bit (K+1)) := by
  have bs := bit_succ K
  obtain ⟨a, b, c⟩ := h.truncation h.deep (grid_drop h.θgrid h.θexact)
    (by linarith [h.eps_le_theta]) (by linarith [bit_pos (K+1)])
    (by linarith [bit_pos (K+1)])
  have e1 : V - bit (hmax g) + (θ - bit (K+1)) = F - bit (K+1) := by rw [h.FV]; ring
  have e2 : ref P v n - θ + (θ - bit (K+1)) = ref P v n - bit (K+1) := by ring
  rw [e1] at a c
  rw [e2] at b c
  exact ⟨a, b, c⟩

/-- (13): `h(F-ε) ≤ h(r-ε) ≤ h(r)-1 ≤ t-2`. The middle step is the
right-grid gain at `r - ε` on grid `N - 1`, the last one strict failure. -/
theorem thirteen (h : Tail C P v F g n θ X V K) :
    hmax (F - bit (K+1)) ≤ hmax (ref P v n - bit (K+1)) ∧
      hmax (ref P v n - bit (K+1)) + 1 ≤ hmax (ref P v n) ∧
      hmax (ref P v n) + 1 ≤ hmax F := by
  obtain ⟨-, fr, le⟩ := h.last
  have row := h.failed.row
  have bs := bit_succ K
  have gap : bit (K+1) ≤ ref P v n - F :=
    bit_le_of_grid (gSub h.rgrid h.Fgrid) (by linarith [h.F_lt_ref])
  have hZ : Z v = v + 2 * gapOf v := rfl
  have x1 : 1 ≤ ref P v n - bit (K+1) := by
    linarith [row.high.1, row.band, gapOf_pos v]
  have gain := right_grid_gain h.failed.ih x1 (grid_drop h.rgrid h.rexact) h.ref_fusible
    (by linarith [bit_pos (K+1)]) (by linarith [bit_pos (K+1)]) h.ref_lt
  exact ⟨le, gain, h.failed.loss⟩

/-- `F + ε` is occupied by rounding and at most r by Outside. -/
theorem upper_occupied (h : Tail C P v F g n θ X V K) :
    IsFusible (F + bit (K+1)) ∧ F + bit (K+1) ≤ ref P v n := by
  have bs := bit_succ K
  have e : F + bit (K+1) = (F - bit (K+1)) + bit K := by linarith
  have gU : EnxLimit.Grid (F + bit (K+1)) K := by
    rw [e]; exact gAdd (grid_drop h.Fgrid h.Fexact) (grid_bit K)
  have hZ : Z v = v + 2 * gapOf v := rfl
  have row := h.failed.row
  refine ⟨Shape.rounded row.split.left gU ?_ ?_ ?_, h.failed.outside (K+1) h.Fgrid⟩
  · linarith [row.high.1, row.band, gapOf_pos v, bit_pos (K+1)]
  · show F + bit (K+1) - bit K < F
    linarith [bit_pos (K+1)]
  · show F < F + bit (K+1) + bit K
    linarith [bit_pos (K+1), bit_pos K]

/-- `F + ε` is infinite. A finite one would give `t = h(F-ε)+1`
by the adjacent cell test at `F - ε`, contradicting (13). -/
theorem upper_infinite (h : Tail C P v F g n θ X V K)
    (adj : AdjacentCellTest (F - bit (K+1)) K) : InfiniteLeftRank (F + bit (K+1)) := by
  by_contra fin
  have bs := bit_succ K
  have e1 : F - bit (K+1) + bit K = F + bit (K+1) := by linarith
  have occ := h.upper_occupied.1
  rw [← e1] at occ fin
  have eq := adj occ fin
  rw [show F - bit (K+1) + bit (K+1) = F by ring] at eq
  have t := h.thirteen
  omega

end Tail

/-- Heights along a descent and along its ε-shift, priced by IH below P
("These are still priced steps"). -/
theorem Descent.price {P x₀ : ℚ} {K : ℕ} (d : Descent x₀ K) (ih : IH P)
    (fx : IsFusible x₀) (xp : x₀ < P) (fl : IsFusible (x₀ - bit (K+1))) :
    hmax x₀ = d.p + hmax d.e ∧ hmax (x₀ - bit (K+1)) = d.p + hmax (d.e - bit d.j) :=
  ⟨(CellTrace.price_below ih fx xp (d.trace.lower (by norm_num))).2.2,
   (CellTrace.price_below ih fl (by linarith [bit_pos (K+1)]) d.shift).2.2⟩

theorem fourteen_arith {j p K t s : ℕ} {e : ℚ} (j3 : 3 ≤ j) (he : e = 2 - bit j)
    (sum : p + j = K + 1) (ht : t = p + hmax e) (hs : s = p + hmax (e - bit j)) :
    t = K + 1 + j + 2 ∧ s + 2 = t := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h1 : hmax e = 2 * (j'+1) + 2 := by rw [he]; exact lemmaH_pow (j'+1)
  have h2 : hmax (e - bit (j'+1)) = 2 * j' + 2 := by
    rw [he, two_sub_bit_drop]; exact lemmaH_pow j'
  omega

/-- (14): for finite F the endpoint is `2 - b_j`, `j ≥ 3`, rank
`j + 1`, `t = p + 2j + 2 = N + j + 2` and `h(F - ε) = t - 2`. -/
theorem fourteen {P F : ℚ} {K : ℕ} (d : Descent F K) (ih : IH P) (fF : IsFusible F)
    (Fp : F < P) (fl : IsFusible (F - bit (K+1))) (fin : FiniteEnd d)
    (nF : ¬ InfiniteLeftRank F) :
    3 ≤ d.j ∧ d.e = 2 - bit d.j ∧ hmax F = K + 1 + d.j + 2 ∧
      hmax (F - bit (K+1)) + 2 = hmax F ∧
      HasLeftRank (d.j+1) F ∧ ¬ HasLeftRank (d.j+2) F := by
  obtain ⟨he, r1, r2⟩ := fin nF
  have lo : 15/8 ≤ d.e := by
    rcases d.stop with pure | ⟨lo, -⟩
    · exact absurd (d.pure_iff.mp pure) nF
    · exact lo
  have j3 : 3 ≤ d.j := by
    by_contra small
    have jp := d.jpos
    have b : bit d.j ≤ 1/8 := by rw [he] at lo; linarith
    interval_cases hj : d.j <;> norm_num [bit] at b
  obtain ⟨pF, pl⟩ := d.price ih fF Fp fl
  obtain ⟨t1, t2⟩ := fourteen_arith j3 he d.depth pF pl
  exact ⟨j3, he, t1, t2, r1, r2⟩

/-- **, the common reduction.** Under the premises and the imported
chart, finite-roof, finite-rank and stage facts, every conclusion of that use. -/
theorem common {C : ℕ} {P v F g : ℚ} {n : ℕ} {θ X V : ℚ} {K : ℕ}
    (h : Tail C P v F g n θ X V K) (dF : Descent F K) (dr : Descent (ref P v n) K)
    (imp : Imports P v F n θ V K dF) : Common P v F g n θ X V K dF dr := by
  have row := h.failed.row
  have Fp : F < P := h.F_lt_ref.trans h.ref_lt
  obtain ⟨fl, rl, -⟩ := h.last
  obtain ⟨uo, ur⟩ := h.upper_occupied
  exact
    { stage := h.stage imp.transfer
      truncation := fun _ _ Hk gξ ξ0 lt cut => h.truncation Hk gξ ξ0 lt cut
      lower := ⟨fl, rl⟩
      thirteen := h.thirteen
      upper := ⟨uo, ur, h.upper_infinite imp.adjacent⟩
      priceF := dF.price h.failed.ih row.split.left Fp fl
      priceR := dr.price h.failed.ih h.ref_fusible h.ref_lt rl
      fourteen := fourteen dF h.failed.ih row.split.left Fp fl imp.finiteEnd }

end FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.grid_bit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.grid_drop
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.grid_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.bit_le_of_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.two_sub_bit_drop
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.window_bounds
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.ref_eq
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.base_le_ref
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.parent_lt
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.lowered_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.Tail.R_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.Tail.base_le_R
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.Tail.truncation
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.Tail.stage
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.Tail.last
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.Tail.thirteen
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.Tail.upper_occupied
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.Tail.upper_infinite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.Descent.price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.fourteen_arith
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.fourteen
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveCommon.common
