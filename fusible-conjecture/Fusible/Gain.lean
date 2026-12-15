module

public import Fusible.StrictChartRanks
public import Fusible.FiniteOmegaSeedHeight
public import Fusible.PriceLaws
public import Fusible.Counts
public import Fusible.CShape

@[expose] public section

/-!
# Gain rows variable gain, low price, finite height and derivative height

* `finite_height`: occupied finite-rank `2 ≤ x < P` of least depth k has
  `h(x) ≤ 2k+2`.
* `derivative_height`: exact finite derivative j at `2 < x < P` of least
  depth k gives `j ≤ k` and `h(x) ≤ 2k+j+5`.
* `low_stage`: exact stage `3/2 - b_(i+2) - b_(i+j+2)` (low stage (i,j)) at
  `2 < x < P` of least depth k gives `i+j+1 ≤ k` and `h(x) ≤ (i+3)(k+4)`.
* `variable_gain`: occupied `x ≥ 1` on any grid `G_k`, occupied
  `x + b_(k+1) < P` and `h(x) ≥ Bk+B³`, `B ≥ 1`, give `h(x)+B ≤ h(x+b_(k+1))`.

The strict charts are imported from `StrictCharts`, not restated.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.GainBounds
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_succ bit_lt bit_le)
noncomputable section

/-! ## Small facts -/

private theorem least_unique {x : ℚ} {k m : ℕ} (a : LeastGrid x k) (b : LeastGrid x m) :
    k = m := by
  rcases lt_trichotomy k m with lt | eq | gt
  · exact (b.2 _ lt a.1).elim
  · exact eq
  · exact (a.2 _ gt b.1).elim

private theorem grid_two (k : ℕ) : EnxLimit.Grid (2:ℚ) k := by
  simpa only [one_add_one_eq_two] using gAdd (gOne k) (gOne k)

private theorem grid_nat (N k : ℕ) : EnxLimit.Grid ((N:ℚ)+1) k :=
  gAdd (gUp (n := 0) ⟨(N:ℤ), by simp⟩ (Nat.zero_le k)) (gOne _)

private theorem grid_double {x : ℚ} {l : ℕ} (g : EnxLimit.Grid x (l+1)) :
    EnxLimit.Grid (2*x) l := by
  obtain ⟨X, hX⟩ := g
  exact ⟨X, by rw [hX, pow_succ]; field_simp⟩

private theorem grid_sub_bit_least {x : ℚ} {a b : ℕ} (g : EnxLimit.Grid x a) (ab : a < b) :
    LeastGrid (x - bit b) b := by
  refine ⟨gSub (gUp g ab.le) (gPow _ _ le_rfl), ?_⟩
  intro j jb gj
  have grid := gSub (gUp g (show a ≤ b-1 by omega)) (gUp gj (show j ≤ b-1 by omega))
  have bitGrid : EnxLimit.Grid (bit b) (b-1) := by convert grid using 1; ring
  rw [← Nat.sub_add_cancel (show 1 ≤ b by omega)] at bitGrid
  exact Splits.not_grid_half _ bitGrid

private theorem bit_le_half {i : ℕ} (h : 1 ≤ i) : bit i ≤ 1/2 :=
  (bit_le h).trans (by norm_num [Theorem6.bit])

private theorem bit_le_quarter {i : ℕ} (h : 2 ≤ i) : bit i ≤ 1/4 :=
  (bit_le h).trans (by norm_num [Theorem6.bit])

private theorem gap_eq (v : ℚ) : gapOf v = bit (hmax v + 1) := rfl

private theorem bit_half (k : ℕ) : bit (k+1) + bit (k+1) = bit k := by
  rw [bit_succ]; ring

private theorem edge_val (v : ℚ) (n : ℕ) :
    Theorem6.edge v n = v + bit (hmax v + 1) + 1 - bit (hmax v + 1 + n) := by
  rw [PriceLaws.edge_eq_succ]; rfl

private theorem cellR_edge (a : ℚ) (n : ℕ) : cellR a n = Theorem6.edge a n := by
  unfold cellR Theorem6.edge Theorem6.S; ring

/-- Good at a point of the window `n` over an occupied base, below the parent. -/
private theorem window_good {P v q : ℚ} {n : ℕ} (ih : IH P) (fv : IsFusible v)
    (fq : IsFusible q) (qp : q < P) (lo : Theorem6.edge v n ≤ q)
    (hi : q < Theorem6.edge v (n+1)) :
    IsFusible (v + 1 - bit (hmax v + 1 + n) + 2*(q - Theorem6.edge v n)) ∧
      hmax q = hmax (v + 1 - bit (hmax v + 1 + n) + 2*(q - Theorem6.edge v n)) + 1 := by
  have g := ih q fq qp _ _ _ (Theorem6.iv_of_edges fv lo hi)
  have e : partner v (Theorem6.S v) q n =
      v + 1 - bit (hmax v + 1 + n) + 2*(q - Theorem6.edge v n) := by
    rw [Theorem6.partner_eq, edge_val]
    unfold Theorem6.Z
    rw [gap_eq]
    ring
  rw [e] at g
  exact g

/-- Good at the bottom of a window. -/
private theorem edge_good {P v : ℚ} {n : ℕ} (ih : IH P) (fv : IsFusible v) (v0 : 0 < v)
    (lt : Theorem6.edge v n < P) :
    IsFusible (Theorem6.edge v n) ∧ IsFusible (v + 1 - bit (hmax v + 1 + n)) ∧
      hmax (Theorem6.edge v n) = hmax (v + 1 - bit (hmax v + 1 + n)) + 1 := by
  have fe := (Theorem6.edge_limit fv v0 n).1
  have g := window_good ih fv fe lt le_rfl (Theorem6.edge_strict v (Nat.lt_succ_self n))
  simp only [sub_self, mul_zero, add_zero] at g
  exact ⟨fe, g⟩

/-- A base whose successor lies above 1 is at least 1. -/
private theorem base_one_le {z : ℚ} (fz : IsFusible z) (big : 1 < z + gapOf z) : 1 ≤ z := by
  by_contra! small
  exact (succ_eq fz).2 1 R2.one_fus ⟨small, big⟩

/-! ## Level one -/

/-- Points of `[1,2)` on grid l have height at most `2l+2` (`level_one_height`). -/
theorem level_one_bound {x : ℚ} {l : ℕ} (fx : IsFusible x) (x1 : 1 ≤ x) (x2 : x < 2)
    (g : EnxLimit.Grid x l) : hmax x ≤ 2*l + 2 := by
  rcases x1.eq_or_lt with e | x1
  · rw [← e, R2.hmax_one_eq]; omega
  · have gg : EnxLimit.Grid (2 - x) (0 + l) := by rw [Nat.zero_add]; exact gSub (grid_two l) g
    obtain ⟨w, ord, val, bits⟩ := Theorem6.digits_of_grid l 0 (2 - x) gg (by linarith)
      (by norm_num [Theorem6.bit]; linarith)
    cases w with
    | nil => rw [Theorem6.value_nil] at val; linarith
    | cons a r =>
      have wd : Theorem6.Digits (a :: r) := ⟨ord, fun j jj => (bits j jj).1⟩
      have pe : Theorem6.Point 1 (a :: r) = x := by
        unfold Theorem6.Point; rw [val]; push_cast; ring
      have hh := (Theorem6.level_one_height wd).2.2 (pe.symm ▸ fx)
      rw [pe] at hh
      have ea : a ≤ l := by have := (bits a (by simp)).2; omega
      have eb : Theorem6.endBit (a :: r) ≤ l := by
        have := (bits _ (Theorem6.endBit_mem (by simp))).2; omega
      rw [hh]; split_ifs <;> omega

/-! ## Strict descent never lands on 2 -/

private theorem prefix_zero {x z : ℚ} (w : InteriorPrefix x 0 z) : z = x := by
  cases w; rfl

private theorem prefix_one {q z : ℚ} (w : InteriorPrefix q 1 z) :
    2 ≤ q ∧ ¬ Bottom q ∧ T q = z := by
  cases w with
  | step h nb rest => exact ⟨h, nb, (prefix_zero rest).symm⟩

/-- The canonical reference of a strict point at least 2 is never 2. -/
theorem strict_ref_ne_two {q : ℚ} (q2 : 2 ≤ q) (nb : ¬ Theorem6.Bottom q) : T q ≠ 2 := by
  intro hT
  obtain ⟨fv, v1, lo, hi⟩ := strict_canonical_edges q2 nb
  have e := T_eq (Theorem6.iv_of_edges fv lo.le hi)
  rw [Theorem6.partner_eq, hT] at e
  rw [edge_val] at lo hi
  unfold Theorem6.Z at e
  rw [gap_eq] at e
  generalize base q = v at *
  generalize idx q = n at *
  have hk : bit (hmax v + 1 + (n+1)) = bit (hmax v + 1 + n) / 2 := by
    rw [show hmax v + 1 + (n+1) = hmax v + 1 + n + 1 by omega, bit_succ]
  rw [hk] at hi
  have vlt : v < 1 + bit (hmax v + 1 + n) := by linarith
  have vgt : 1 < v := by linarith
  have bK : bit (hmax v + 1 + n) ≤ bit (hmax v + 1) := bit_le (by omega)
  have s1 : ¬ (1 < v ∧ v < 1 + 1/2^(hmax (1:ℚ) + 1)) := (succ_eq R2.one_fus).2 v fv
  rw [R2.hmax_one_eq] at s1
  have v98 : 1 + bit 3 ≤ v := by
    by_contra! bad
    exact s1 ⟨vgt, by simpa [Theorem6.bit] using bad⟩
  rcases Nat.lt_or_ge (hmax v + 1) 3 with small | large
  · have gv : EnxLimit.Grid v 1 := Splits.gridF fv (by omega)
    have st := gStep (gOne 1) gv vgt
    change 1 + bit 1 ≤ v at st
    have : bit (hmax v + 1) ≤ bit 1 := bit_le (by omega)
    linarith
  · have : bit (hmax v + 1) ≤ bit 3 := bit_le large
    linarith

private theorem no_strict_two {x : ℚ} {p : ℕ} (w : InteriorPrefix x (p+1) 2) : False := by
  have last := (StrictCharts.split (p := p) (d := 1) w).2
  obtain ⟨q2, nb, hT⟩ := prefix_one last
  exact strict_ref_ne_two q2 (fun h => nb (StrictCharts.bottom_iff.mpr h)) hT

/-! ## Finite height -/

/-- **Finite height**. An occupied finite-rank point `2 ≤ x < P` of least
depth k has `h(x) ≤ 2k+2`. -/
theorem finite_height {P x : ℚ} {k : ℕ} (ih : IH P) (fx : IsFusible x) (x2 : 2 ≤ x)
    (xp : x < P) (fin : ¬ InfiniteLeftRank x) (depth : LeastGrid x k) : hmax x ≤ 2*k + 2 := by
  obtain ⟨k', p, z, gk', w, pk, gz, fz, -, stop, pure⟩ := StrictCharts.chart ih fx x2 xp.le
  have kk : k' = k := least_unique gk' depth
  subst kk
  have notPure : ¬ ∃ a i, IsFusible a ∧ 1 ≤ a ∧ z = cellR a i := fun h => fin (pure.mp h)
  have zlo : 15/8 ≤ z ∧ z < 2 := stop.resolve_left notPure
  have hz := level_one_bound fz (by linarith [zlo.1]) zlo.2 gz.1
  have pr := (StrictCharts.price w ih fx xp).2.2
  omega

/-! ## Low-stage bases and their cells -/

/-- The low stage (i,j): `z_ij = 3/2 - b_(i+2) - b_(i+j+2)`. -/
private def lowBase (i j : ℕ) : ℚ := 3/2 - bit (i+2) - bit (i+j+2)

private theorem lowBase_zero (i : ℕ) : lowBase i 0 = PriceLaws.Zlow i := by
  unfold lowBase PriceLaws.Zlow; simp only [Theorem6.bit]; ring

private theorem lowBase_succ (i j : ℕ) : lowBase i (j+1) = lowBase i j + bit (i+j+3) := by
  unfold lowBase; simp only [Theorem6.bit]; ring

private theorem lowBase_seed (j : ℕ) : lowBase 0 j = omegaSeedBase j := by
  rw [omegaSeedBase_value]; unfold lowBase; simp only [Theorem6.bit]; ring

private theorem lowBase_data (i j : ℕ) :
    IsFusible (lowBase i j) ∧ hmax (lowBase i j) = i+j+2 := by
  induction j with
  | zero => rw [lowBase_zero]; simpa using PriceLaws.Zlow_data i
  | succ j ih =>
    obtain ⟨f, h⟩ := ih
    have e : lowBase i (j+1) = lowBase i j + 1/2^(hmax (lowBase i j) + 1) := by
      rw [lowBase_succ, h, show i+j+2+1 = i+j+3 by omega]
    rw [e]
    exact ⟨(succ_eq f).1, by rw [hmax_succ f, h]; omega⟩

private theorem lowBase_bounds (i j : ℕ) : 1 ≤ lowBase i j ∧ lowBase i j < 3/2 := by
  have b1 : bit (i+2) ≤ 1/4 := bit_le_quarter (by omega)
  have b2 : bit (i+j+2) ≤ 1/4 := bit_le_quarter (by omega)
  unfold lowBase
  constructor <;> linarith [bit_pos (i+2), bit_pos (i+j+2)]

private theorem ih_three : IH (3:ℚ) := fun x fx xp => good_first_band ⟨x, fx⟩ (by linarith)

/-- Below 3/2 a cell costs one more than its reference (Good below 3). -/
private theorem cell_price {y : ℚ} (fy : IsFusible y) (y1 : 1 ≤ y) (ys : y < 3/2) (n : ℕ) :
    hmax (Theorem6.edge y n) = hmax (y + 1 - bit (hmax y + 1 + n)) + 1 :=
  (edge_good ih_three fy (by linarith) (by
    rw [edge_val]
    have : bit (hmax y + 1) ≤ 1/2 := bit_le_half (by omega)
    linarith [bit_pos (hmax y + 1 + n)])).2.2

/-- The exact height of the cell of index n on the low stage (i,j) :
`E(i,j,n) = (i+2)(n+j)+j+(i+3)²`. -/
private theorem lowCell_height (i : ℕ) : ∀ j n : ℕ,
    hmax (Theorem6.edge (lowBase i j) n) = (i+2)*(n+j)+j+(i+3)^2 := by
  induction i with
  | zero =>
    intro j n
    rw [lowBase_seed, omegaSeedEdge_height]; ring
  | succ i ihi =>
    intro j
    induction j with
    | zero =>
      intro n
      obtain ⟨f, h⟩ := lowBase_data (i+1) 0
      obtain ⟨b1, b2⟩ := lowBase_bounds (i+1) 0
      have key : lowBase (i+1) 0 + 1 - bit (hmax (lowBase (i+1) 0) + 1 + n) =
          Theorem6.edge (lowBase i (n+2)) 0 := by
        rw [h, Theorem6.edge_zero]; unfold lowBase; simp only [Theorem6.bit]; ring
      rw [cell_price f b1 b2, key, ihi]; ring
    | succ j ihj =>
      intro n
      obtain ⟨f, h⟩ := lowBase_data (i+1) (j+1)
      obtain ⟨b1, b2⟩ := lowBase_bounds (i+1) (j+1)
      have key : lowBase (i+1) (j+1) + 1 - bit (hmax (lowBase (i+1) (j+1)) + 1 + n) =
          Theorem6.edge (lowBase (i+1) j) (n+1) := by
        rw [h, edge_val, (lowBase_data (i+1) j).2, lowBase_succ]
        simp only [Theorem6.bit]; ring
      rw [cell_price f b1 b2, key, ihj]; ring

private theorem lowBase_least_pos (i j : ℕ) : LeastGrid (lowBase i (j+1)) (i+j+3) := by
  have e : lowBase i (j+1) = (3/2 - bit (i+2)) - bit (i+j+3) := by
    unfold lowBase; rw [show i+(j+1)+2 = i+j+3 by omega]
  rw [e]
  exact grid_sub_bit_least (gSub (gUp (⟨3, by norm_num⟩ : EnxLimit.Grid (3/2:ℚ) 1)
    (show 1 ≤ i+2 by omega)) (gPow _ _ le_rfl)) (by omega)

private theorem lowBase_least_zero (i : ℕ) : LeastGrid (lowBase (i+1) 0) (i+2) := by
  have e : lowBase (i+1) 0 = 3/2 - bit (i+2) := by
    unfold lowBase; simp only [Theorem6.bit]; ring
  rw [e]
  exact grid_sub_bit_least (⟨3, by norm_num⟩ : EnxLimit.Grid (3/2:ℚ) 1) (by omega)

private theorem low_two : cellR (lowBase 0 0) 0 = 2 := by
  rw [cellR_edge, Theorem6.edge_zero]; unfold lowBase; simp only [Theorem6.bit]; norm_num

/-- The terminal data of a strict lag ending on a low cell. -/
private theorem low_core {P x : ℚ} {i j k p n : ℕ} (ih : IH P) (fx : IsFusible x)
    (x2 : 2 < x) (xp : x < P) (lag : StrictCharts.StrictLag x p (lowBase i j) n)
    (depth : LeastGrid x k) :
    p ≤ k ∧ hmax x = p + ((i+2)*(n+j)+j+(i+3)^2) ∧
      ((0 < n ∧ k = p + (i+j+3+n)) ∨ (n = 0 ∧ 0 < j ∧ k = p + (i+j+2)) ∨
        (n = 0 ∧ j = 0 ∧ 0 < i ∧ k = p + (i+1))) := by
  have pk := (StrictCharts.lag_grid lag depth).1
  have pr := (StrictCharts.price lag.2.2 ih fx xp).2.2
  have hc : hmax (cellR (lowBase i j) n) = (i+2)*(n+j)+j+(i+3)^2 := by
    rw [cellR_edge]; exact lowCell_height i j n
  refine ⟨pk, by rw [pr, hc], ?_⟩
  rcases StrictCharts.lag_reduced_depth lag depth with ⟨n0, ga⟩ | ⟨npos, hk⟩
  · subst n0
    rcases j with _ | j
    · rcases i with _ | i
      · exfalso
        have w := lag.2.2
        rw [low_two] at w
        rcases p with _ | p
        · have := prefix_zero w; linarith
        · exact no_strict_two w
      · have e := least_unique ga (lowBase_least_zero i)
        right; right; exact ⟨rfl, rfl, by omega, by omega⟩
    · have e := least_unique ga (lowBase_least_pos i j)
      right; left; exact ⟨rfl, by omega, by omega⟩
  · left
    rw [(lowBase_data i j).2] at hk
    exact ⟨npos, by omega⟩

/-! ## Low price and derivative height -/

/-- Every occupied base in `[1,3/2)` is a low stage (SE1 `chain_mem`). -/
theorem low_base_index (b : OmegaBase) (lt : b.val < 3/2) :
    ∃ i j : ℕ, b.val = 3/2 - bit (i+2) - bit (i+j+2) := by
  have one := Theorem6.add_one_limit (a := 0) IsFusible.zero
  rw [zero_add] at one
  have g1 : gapOf (1:ℚ) = 1/8 := by rw [gap_eq, R2.hmax_one_eq]; norm_num [Theorem6.bit]
  obtain ⟨i, j, e, -⟩ := SE1.chain_mem R2.one_fus (by norm_num) one.2.2 b.2.1 b.2.2
    (by rw [g1]; linarith)
  refine ⟨i, j, ?_⟩
  rw [e, g1]; simp only [Theorem6.bit]; ring

/-- **Low price**. At a low stage (i,j), i.e. exact ordered
derivative at the base `3/2 - b_(i+2) - b_(i+j+2)`, a point `2 < x < P` of least
depth k has `i+j+1 ≤ k` and `h(x) ≤ (i+3)(k+4)`. -/
theorem low_stage {P x : ℚ} {b : OmegaBase} {i j k : ℕ} (ih : IH P) (x2 : 2 < x)
    (xp : x < P) (stage : ExactOrderedOmegaDerivative b x)
    (hb : b.val = 3/2 - bit (i+2) - bit (i+j+2)) (depth : LeastGrid x k) :
    i + j + 1 ≤ k ∧ hmax x ≤ (i+3)*(k+4) := by
  have inf : InfiniteLeftRank x := stage.1.infinite
  have fx : IsFusible x := (show OmegaDerivative 0 x from inf).fusible
  obtain ⟨p, a, n, lag⟩ := StrictCharts.lag_exists ih xp.le inf
  have ab : a = lowBase i j := ((StrictCharts.lag_stage lag ih xp.le b).mp stage).trans hb
  subst ab
  obtain ⟨pk, hx, cases⟩ := low_core ih fx x2 xp lag depth
  rw [hx]
  rcases cases with ⟨_, hk⟩ | ⟨hn, _, hk⟩ | ⟨hn, hj, _, hk⟩
  · subst hk
    refine ⟨by omega, ?_⟩
    nlinarith [Nat.zero_le (i*p), Nat.zero_le (i*n), Nat.zero_le (i*j), Nat.zero_le (n*j)]
  · subst hk; subst hn
    refine ⟨by omega, ?_⟩
    nlinarith [Nat.zero_le (i*p), Nat.zero_le (i*j)]
  · subst hk; subst hn; subst hj
    refine ⟨by omega, ?_⟩
    nlinarith [Nat.zero_le (i*p)]

/-- **Derivative height**. A point `2 < x < P` of exact finite derivative j and
least depth k has `j ≤ k` and `h(x) ≤ 2k+j+5`. -/
theorem derivative_height {P x : ℚ} {j k : ℕ} (ih : IH P) (x2 : 2 < x) (xp : x < P)
    (rank : ExactOmegaDerivative j x) (depth : LeastGrid x k) :
    j ≤ k ∧ hmax x ≤ 2*k + j + 5 := by
  have stage : ExactOrderedOmegaDerivative (orderedOmegaFiniteBase j) x :=
    ⟨(orderedOmegaDerivative_finite_iff j x).mpr rank.1,
      fun bad => rank.2 ((orderedOmegaDerivative_finite_iff (j+1) x).mp bad)⟩
  have hb : (orderedOmegaFiniteBase j).val = lowBase 0 j := (lowBase_seed j).symm
  have inf : InfiniteLeftRank x := stage.1.infinite
  have fx : IsFusible x := (show OmegaDerivative 0 x from inf).fusible
  obtain ⟨p, a, n, lag⟩ := StrictCharts.lag_exists ih xp.le inf
  have ab : a = lowBase 0 j :=
    ((StrictCharts.lag_stage lag ih xp.le _).mp stage).trans hb
  subst ab
  obtain ⟨pk, hx, cases⟩ := low_core ih fx x2 xp lag depth
  have hx' : hmax x = p + 2*n + 3*j + 9 := by rw [hx]; ring
  rcases cases with ⟨_, hk⟩ | ⟨hn, _, hk⟩ | ⟨_, _, h0, _⟩
  · omega
  · subst hn; omega
  · omega

/-! ## Variable gain -/

/-- The variable gain at a fixed B under IH P. -/
private def GainAt (P : ℚ) (B : ℕ) : Prop :=
  ∀ (x : ℚ) (l : ℕ), IsFusible x → 1 ≤ x → EnxLimit.Grid x l → IsFusible (x + bit (l+1)) →
    x + bit (l+1) < P → B*l + B^3 ≤ hmax x → hmax x + B ≤ hmax (x + bit (l+1))

/-- B = 1 is right-grid gain (`aligned_height_gain`). -/
private theorem gain_one {P : ℚ} (ih : IH P) : GainAt P 1 := by
  intro x l fx x1 gx fy yp _
  exact Theorem6.GridCredit.aligned_height_gain ih fx x1 l gx fy yp

/-! ### Prefix credit for one added bit moved earlier -/

private theorem ceil_sub_small {E ε : ℚ} {l k : ℕ} (g : EnxLimit.Grid E l) (e0 : 0 ≤ ε)
    (el : ε < bit l) (kl : k ≤ l) : ⌈(E - ε) * 2^k⌉ = ⌈E * 2^k⌉ := by
  set z := ⌈(E - ε) * 2^k⌉
  have pow : (0:ℚ) < 2^k := by positivity
  have above : E - ε ≤ (z:ℚ)/2^k := (le_div_iff₀ pow).mpr (Int.le_ceil _)
  have gz : EnxLimit.Grid ((z:ℚ)/2^k) l := gUp ⟨z, rfl⟩ kl
  have edge : E ≤ (z:ℚ)/2^k := by
    by_contra! bad
    have step := gStep gz g bad
    change _ + bit l ≤ E at step
    linarith
  apply le_antisymm
  · exact Int.ceil_le_ceil (mul_le_mul_of_nonneg_right (by linarith) pow.le)
  · exact Int.ceil_le.mpr ((le_div_iff₀ pow).mp edge)

private theorem cnt_of_ceil {X : ℚ} {s n : ℕ} (hn : 1 ≤ n) (h1 : (n:ℚ) - 1 < X * 2^s)
    (h2 : X * 2^s ≤ n) : GapA2.cnt X (-(s:ℤ)) = GapA2.pc (n - 1) := by
  rw [Cell.cnt_neg]
  have c : ⌈X * 2^s⌉ = (n:ℤ) := by rw [Int.ceil_eq_iff]; push_cast; exact ⟨h1, h2⟩
  rw [c]; congr 1; omega

private theorem cnt_after_split {E : ℚ} {l m k : ℕ} {z : ℤ} (hz : E = z / 2^l) (z1 : 1 ≤ z)
    (lm : l < m) (lk : l ≤ k) :
    GapA2.cnt (E - bit m) (-(k:ℤ)) =
      GapA2.pc (z-1).toNat + GapA2.cnt (bit l - bit m) (-(k:ℤ)) := by
  have hb : (2:ℚ)^(k-l) * (2:ℚ)^(-(k:ℤ)) = bit l := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
    have h : (((k-l : ℕ) : ℤ)) + -(k:ℤ) = -(l:ℤ) := by omega
    rw [h, zpow_neg, zpow_natCast]
    exact (one_div _).symm
  have L0 : 0 < bit l - bit m := by linarith [bit_lt lm]
  have L1 : bit l - bit m ≤ (2:ℚ)^(k-l) * 2^(-(k:ℤ)) := by rw [hb]; linarith [bit_pos m]
  have sp := cnt_split ((z-1).toNat) (k-l) (-(k:ℤ)) (bit l - bit m) L0 L1
  rw [hb] at sp
  have h0 : (((z-1).toNat : ℕ) : ℤ) = z - 1 := Int.toNat_of_nonneg (by omega)
  have hq : (((z-1).toNat : ℕ) : ℚ) = (z:ℚ) - 1 := by
    rw [show (((z-1).toNat : ℕ) : ℚ) = ((((z-1).toNat : ℕ) : ℤ) : ℚ) by norm_cast, h0]
    push_cast; ring
  have e : (((z-1).toNat : ℕ) : ℚ) * bit l + (bit l - bit m) = E - bit m := by
    rw [hq, hz]; simp only [Theorem6.bit]; field_simp; ring
  rw [e] at sp
  exact sp

private theorem cnt_half_tail {l k : ℕ} (lk : l < k) :
    GapA2.cnt (bit l - bit (l+1)) (-(k:ℤ)) = k - l - 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, k = l + 1 + t := ⟨k - l - 1, by omega⟩
  have v : (bit l - bit (l+1)) * 2^(l+1+t) = ((2^t : ℕ) : ℚ) := by
    push_cast; simp only [Theorem6.bit]; field_simp; ring
  rw [cnt_of_ceil (n := 2^t) Nat.one_le_two_pow (by rw [v]; linarith) (le_of_eq v),
    GapA2.pc_pow_sub_one]
  omega

private theorem cnt_moved_fine {l a k : ℕ} (lk : l < k) (ka : k ≤ a) :
    GapA2.cnt (bit l - bit (a+1)) (-(k:ℤ)) = k - l := by
  obtain ⟨s, rfl⟩ : ∃ s, k = l + s := ⟨k - l, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, a + 1 = l + s + (t+1) := ⟨a - l - s, by omega⟩
  have v : (bit l - bit (a+1)) * 2^(l+s) = ((2^s : ℕ) : ℚ) - 1/2^(t+1) := by
    rw [ht]; push_cast; simp only [Theorem6.bit]; field_simp; ring
  have tp : (0:ℚ) < 1/2^(t+1) := by positivity
  have t1 : (1:ℚ)/2^(t+1) < 1 := by
    rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by omega)
  rw [cnt_of_ceil (n := 2^s) Nat.one_le_two_pow (by rw [v]; linarith) (by rw [v]; linarith),
    GapA2.pc_pow_sub_one]
  omega

private theorem pc_two_pow_sub_two (s : ℕ) : GapA2.pc (2^(s+1) - 2) = s := by
  have e : 2^(s+1) - 2 = 2^1 * (2^s - 1) + 0 := by
    have := Nat.one_le_two_pow (n := s); rw [pow_succ]; omega
  rw [e, GapA2.pc_split 1 _ 0 (by norm_num), GapA2.pc_pow_sub_one, GapA2.pc_zero]
  omega

private theorem cnt_moved_last {l a : ℕ} (la : l < a) :
    GapA2.cnt (bit l - bit (a+1)) (-((a+1 : ℕ) : ℤ)) = a - l := by
  obtain ⟨s, hs⟩ : ∃ s, a + 1 = l + (s+1) := ⟨a - l, by omega⟩
  have v : (bit l - bit (a+1)) * 2^(a+1) = ((2^(s+1) - 1 : ℕ) : ℚ) := by
    rw [hs, Nat.cast_sub Nat.one_le_two_pow]; push_cast; simp only [Theorem6.bit]
    field_simp; ring
  have n1 : 1 ≤ 2^(s+1) - 1 := by
    have := Nat.one_le_two_pow (n := s); rw [pow_succ]; omega
  rw [cnt_of_ceil (n := 2^(s+1) - 1) n1 (by rw [v]; linarith)
    (le_of_eq v)]
  rw [show 2^(s+1) - 1 - 1 = 2^(s+1) - 2 by omega, pc_two_pow_sub_two]
  omega

/-- Moving the single added bit from column a+1 to the earlier column l+1 keeps every
prefix count (terminal credit zero). -/
private theorem moved_bit_credit {N l a : ℕ} {x : ℚ} (gx : EnxLimit.Grid x l)
    (xt : x < (N:ℚ)+1) (la : l < a) :
    Theorem6.GridCredit.PrefixCredit N (x + bit (a+1)) (x + bit (l+1)) (a+1) 0 := by
  have gE : EnxLimit.Grid ((N:ℚ)+1-x) l := gSub (grid_nat N l) gx
  have Epos : 0 < (N:ℚ)+1-x := by linarith
  obtain ⟨z, hz⟩ := id gE
  have zq : (0:ℚ) < z := by
    have h2 : (0:ℚ) < 2^l := by positivity
    have := Epos
    rw [hz, lt_div_iff₀ h2, zero_mul] at this
    exact this
  have z1 : 1 ≤ z := by
    have : 0 < z := by exact_mod_cast zq
    omega
  have eX : (N:ℚ)+1-(x+bit (a+1)) = ((N:ℚ)+1-x) - bit (a+1) := by ring
  have eY : (N:ℚ)+1-(x+bit (l+1)) = ((N:ℚ)+1-x) - bit (l+1) := by ring
  have bY : bit (l+1) < bit l := bit_lt (by omega)
  have bX : bit (a+1) < bit l := bit_lt (by omega)
  dsimp only [Theorem6.GridCredit.PrefixCredit]
  rw [eX, eY]
  refine ⟨gSub (gUp gE (by omega)) (gPow _ _ le_rfl), gSub (gUp gE (by omega)) (gPow _ _ (by omega)),
    fun k hk => ?_, ?_⟩
  · rcases le_or_gt k l with kl | lk
    · rw [Cell.cnt_neg, Cell.cnt_neg, ceil_sub_small gE (bit_pos _).le bY kl,
        ceil_sub_small gE (bit_pos _).le bX kl]
    · rw [cnt_after_split hz z1 (Nat.lt_succ_self l) lk.le,
        cnt_after_split hz z1 (show l < a+1 by omega) lk.le, cnt_half_tail lk]
      rcases Nat.lt_or_ge k (a+1) with ka | ka
      · rw [cnt_moved_fine lk (by omega)]; omega
      · have : k = a+1 := by omega
        subst this
        rw [cnt_moved_last la]; omega
  · rw [cnt_after_split hz z1 (Nat.lt_succ_self l) (by omega),
      cnt_after_split hz z1 (show l < a+1 by omega) (by omega), cnt_half_tail (by omega),
      cnt_moved_last la]
    omega

/-! ### The translate terminal -/

private theorem gain_translate {P : ℚ} (ih : IH P) {c : ℕ} (c1 : 1 ≤ c) (prev : GainAt P c)
    {w : ℚ} {l : ℕ} (fw : IsFusible w) (w₁ : 1 ≤ w) (al : l ≤ hmax w)
    (gw : EnxLimit.Grid w l) (fx : IsFusible (w+1)) (fx' : IsFusible (w + 1 + bit (l+1)))
    (xp : w + 1 + bit (l+1) < P) (tall : c*l + (c+1)^3 ≤ hmax (w+1)) :
    hmax (w+1) + (c+1) ≤ hmax (w + 1 + bit (l+1)) := by
  have cl : l ≤ c*l := Nat.le_mul_of_pos_left l c1
  have c3 : 8 ≤ (c+1)^3 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ c+1 by omega) 3)
  have bl : bit (l+1) < bit l := bit_lt (Nat.lt_succ_self l)
  have bpos := bit_pos (l+1)
  have ba : bit (hmax w + 1) ≤ bit (l+1) := bit_le (by omega)
  have w₀ : (0:ℚ) < w := by linarith
  -- y = w + b_(l+1) is occupied by rounding S w, and h(y) > h(w)
  have fy : IsFusible (w + bit (l+1)) := by
    refine Shape.rounded (g := w + bit (hmax w + 1)) (s := l+1) (succ_eq fw).1
      (gAdd (gUp gw (Nat.le_succ l)) (gPow _ _ le_rfl)) (by linarith) ?_ ?_
    · show w + bit (l+1) - bit (l+1) < w + bit (hmax w + 1)
      linarith [bit_pos (hmax w + 1)]
    · show w + bit (hmax w + 1) < w + bit (l+1) + bit (l+1)
      linarith
  have hy : hmax w < hmax (w + bit (l+1)) :=
    right_grid_gain ih w₁ gw fy (by linarith) (by linarith) (by linarith)
  -- Good at x' = y + 1, then climb from x = w + 1 (right_grid_bits)
  have ey : w + 1 + bit (l+1) = Theorem6.edge (w + bit (l+1)) 0 := by
    rw [Theorem6.edge_zero]; ring
  obtain ⟨-, fr, hr⟩ := edge_good ih fy (by linarith) (ey ▸ xp)
  rw [← ey] at hr
  obtain ⟨m, hm⟩ : ∃ m, hmax (w + bit (l+1)) = l + m := ⟨hmax (w + bit (l+1)) - l, by omega⟩
  have em : w + bit (l+1) + 1 - bit (hmax (w + bit (l+1)) + 1 + 0) =
      (w+1) + ((2^m - 1 : ℕ) : ℚ) / 2^(l + (m+1)) := by
    rw [hm, Nat.cast_sub Nat.one_le_two_pow]; push_cast; simp only [Theorem6.bit]
    field_simp; ring
  have climbed := CountRows.climb ih (by linarith : (1:ℚ) ≤ w+1) fx (gAdd gw (gOne l)) (m+1)
    (2^m - 1) (by have := Nat.one_le_two_pow (n := m); rw [pow_succ]; omega)
    (Or.inr (by rw [GapA2.pc_pow_sub_one]; omega))
    (by rw [← em]; linarith [bit_pos (hmax (w + bit (l+1)) + 1 + 0)])
  rw [GapA2.pc_pow_sub_one, ← em] at climbed
  have parti : hmax (w+1) + m + 1 ≤ hmax (w + 1 + bit (l+1)) := by
    have := climbed.2; omega
  by_cases big : c + 1 ≤ m + 1
  · omega
  have small : hmax w + 2 ≤ l + c := by omega
  -- the three bottoms x - δ, x + δ/2 and x + δ 
  have eE0 : Theorem6.edge w 0 = w + 1 := Theorem6.edge_zero w
  have eE1 : Theorem6.edge w 1 = w + 1 + bit (hmax w + 1 + 1) := by
    rw [edge_val]; rw [← bit_half (hmax w + 1)]; ring
  have bA2 : bit (hmax w + 1 + 1) < bit (l+1) := bit_lt (by omega)
  obtain ⟨-, fu, hu⟩ := edge_good (n := 0) ih fw w₀ (by rw [eE0]; linarith)
  obtain ⟨fe1, fu', hu'⟩ := edge_good (n := 1) ih fw w₀ (by rw [eE1]; linarith)
  rw [eE0] at hu
  simp only [Nat.add_zero] at hu fu
  have fsw : IsFusible (w + bit (hmax w + 1)) := (succ_eq fw).1
  have hsw : hmax (w + bit (hmax w + 1)) = hmax w + 1 := hmax_succ fw
  have eS : Theorem6.edge (w + bit (hmax w + 1)) 0 = w + 1 + bit (hmax w + 1) := by
    rw [Theorem6.edge_zero]; ring
  have xd : w + 1 + bit (hmax w + 1) ≤ w + 1 + bit (l+1) := by linarith
  obtain ⟨fs0, -, hs0⟩ := edge_good (n := 0) ih fsw (by linarith [bit_pos (hmax w + 1)])
    (by rw [eS]; linarith)
  have eS' : w + bit (hmax w + 1) + 1 - bit (hmax (w + bit (hmax w + 1)) + 1 + 0) =
      Theorem6.edge w 1 := by
    rw [hsw, eE1, ← bit_half (hmax w + 1)]; ring
  rw [eS', eS] at hs0
  rw [eS] at fs0
  -- induction at B-1 = c on x - δ, grid a+1
  have eu : w + 1 - bit (hmax w + 1) + bit (hmax w + 1 + 1) = w + 1 - bit (hmax w + 1 + 1) := by
    rw [← bit_half (hmax w + 1)]; ring
  have gu : EnxLimit.Grid (w + 1 - bit (hmax w + 1)) (hmax w + 1) :=
    gSub (gAdd (gUp (Splits.gridF fw le_rfl) (Nat.le_succ _)) (gOne _)) (gPow _ _ le_rfl)
  have bh1 : bit (hmax w + 1) ≤ 1/2 := bit_le_half (by omega)
  have hmul : c*(hmax w + 2) ≤ c*(l + c) := Nat.mul_le_mul_left c small
  have r1 : c*(hmax w + 2) = c*(hmax w + 1) + c := by ring
  have r2 : c*(l + c) = c*l + c*c := by ring
  have r3 : (c+1)^3 = c^3 + 3*(c*c) + 3*c + 1 := by ring
  have pu := prev (w + 1 - bit (hmax w + 1)) (hmax w + 1) fu (by linarith) gu (by rw [eu]; exact fu')
    (by rw [eu]; linarith [bit_pos (hmax w + 1 + 1)]) (by omega)
  rw [eu] at pu
  have gainDelta : hmax (w+1) + (c+1) ≤ hmax (w + 1 + bit (hmax w + 1)) := by omega
  -- prefix comparison h(x+δ) ≤ h(x') 
  rcases al.eq_or_lt with ale | alt
  · rw [← ale] at gainDelta; exact gainDelta
  · let N := ⌊w+1⌋₊
    have hN : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
    have nx : (N:ℚ) ≤ w + 1 := Nat.floor_le (by linarith)
    have next : w + 1 < (N:ℚ) + 1 := Nat.lt_floor_add_one _
    have up := gStep (gAdd gw (gOne l)) (grid_nat N l) next
    change w + 1 + bit l ≤ (N:ℚ) + 1 at up
    have sx : bit (hmax w + 1) ≤ bit (l+2) := bit_le (by omega)
    have hl2 : bit (l+2) + bit (l+2) = bit (l+1) := bit_half (l+1)
    have gsrc : gapOf (w + 1 + bit (hmax w + 1)) ≤ bit (l+2) := by
      rw [gap_eq]; exact bit_le (by omega)
    have cmp := moved_bit_credit (N := N) (gAdd gw (gOne l)) next alt
    have credit := Theorem6.GridCredit.prefix_height_credit ih hN fs0 fx'
      (by linarith [bit_pos (hmax w + 1)]) (by linarith) (by linarith) (by linarith)
      (by linarith) cmp
    omega

/-! ### The unchanged-depth chain -/

private theorem gain_chain {P : ℚ} (ih : IH P) {c : ℕ} (c1 : 1 ≤ c) (prev : GainAt P c)
    {l : ℕ} : ∀ m : ℕ, ∀ z : ℚ, hmax z = m → IsFusible z → 1 ≤ z → m + 1 ≤ l →
      IsFusible (z + 1 - bit l) → IsFusible (z + 1 - bit (l+1)) → z + 1 - bit (l+1) < P →
      c*l + (c+1)^3 + m ≤ hmax (z + 1 - bit l) →
      hmax (z + 1 - bit l) + (c+1) ≤ hmax (z + 1 - bit (l+1)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m rec =>
  intro z hz fz z1 ml fy fy' yp tall
  have bl : bit (l+1) < bit l := bit_lt (Nat.lt_succ_self l)
  rcases z1.eq_or_lt with e | z1
  · -- z = 1: the chain ends at 2 - b_l, gain two (level one)
    subst e
    have h1 : hmax ((1:ℚ) + 1 - bit l) = 2*l + 2 := by
      rw [show (1:ℚ) + 1 - bit l = 2 - 1/2^l by simp only [Theorem6.bit]; ring]
      exact lemmaH_pow l
    have h2 : hmax ((1:ℚ) + 1 - bit (l+1)) = 2*(l+1) + 2 := by
      rw [show (1:ℚ) + 1 - bit (l+1) = 2 - 1/2^(l+1) by simp only [Theorem6.bit]; ring]
      exact lemmaH_pow (l+1)
    rw [h1, h2]
    rw [h1] at tall
    rcases Nat.lt_or_ge c 2 with hc | hc
    · have : c = 1 := by omega
      subst this; omega
    · exfalso
      have cl : 2*l ≤ c*l := Nat.mul_le_mul_right l hc
      have c3 : 27 ≤ (c+1)^3 :=
        le_trans (by norm_num) (Nat.pow_le_pow_left (show 3 ≤ c+1 by omega) 3)
      omega
  · by_cases hs : IsSucc z
    · -- successor base: positive edge over p, base height one smaller
      obtain ⟨p, fp, zp⟩ := hs
      have hzp : hmax z = hmax p + 1 := by rw [zp]; exact hmax_succ fp
      have p1 : 1 ≤ p := base_one_le fp (by rw [← zp]; exact z1)
      have e1 : z + 1 - bit l = Theorem6.edge p (l - (hmax p + 1)) := by
        rw [edge_val, zp, gap_eq, show hmax p + 1 + (l - (hmax p + 1)) = l by omega]
      have e2 : z + 1 - bit (l+1) = Theorem6.edge p (l - (hmax p + 1) + 1) := by
        rw [edge_val, zp, gap_eq, show hmax p + 1 + (l - (hmax p + 1) + 1) = l + 1 by omega]
      have pz : p < z := by rw [zp]; linarith [gapOf_pos p]
      obtain ⟨-, fr, hr⟩ := edge_good ih fp (by linarith) (by rw [← e1]; linarith)
      obtain ⟨-, fr', hr'⟩ := edge_good ih fp (by linarith) (by rw [← e2]; exact yp)
      rw [show hmax p + 1 + (l - (hmax p + 1)) = l by omega] at fr hr
      rw [show hmax p + 1 + (l - (hmax p + 1) + 1) = l + 1 by omega] at fr' hr'
      rw [← e1] at hr
      rw [← e2] at hr'
      have step := rec (hmax p) (by omega) p rfl fp p1 (by omega) fr fr' (by linarith)
        (by omega)
      omega
    · -- limit base above 1: translate over z - b_l
      have gz : EnxLimit.Grid z l := Splits.gridF fz (by omega)
      have fw : IsFusible (z - bit l) := limit_sub_grid fz (by linarith) hs gz
      have gz' : EnxLimit.Grid z (hmax z - 1) := enxLimitDyadic z fz (by linarith) hs
      have st := gStep (gOne (hmax z - 1)) gz' z1
      change 1 + bit (hmax z - 1) ≤ z at st
      have w₁ : 1 ≤ z - bit l := by
        have : bit l ≤ bit (hmax z - 1) := bit_le (by omega)
        linarith
      have wl : l ≤ hmax (z - bit l) := by
        by_contra! small
        have gw := Splits.gridF fw (m := l-1) (by omega)
        have gz2 : EnxLimit.Grid z (l-1) := gUp gz' (by omega)
        have gb : EnxLimit.Grid (bit l) (l-1) := by convert gSub gz2 gw using 1; ring
        rw [← Nat.sub_add_cancel (show 1 ≤ l by omega)] at gb
        exact Splits.not_grid_half _ gb
      have gw : EnxLimit.Grid (z - bit l) l := gSub gz (gPow _ _ le_rfl)
      have ex : z - bit l + 1 = z + 1 - bit l := by ring
      have ex' : z - bit l + 1 + bit (l+1) = z + 1 - bit (l+1) := by
        rw [← bit_half l]; ring
      have res := gain_translate ih c1 prev fw w₁ wl gw (by rw [ex]; exact fy)
        (by rw [ex']; exact fy') (by rw [ex']; exact yp) (by rw [ex]; omega)
      rw [ex'] at res
      rw [ex] at res
      exact res

/-! ### The induction on B and the point -/

private theorem gain_step {P : ℚ} (ih : IH P) {c : ℕ} (c1 : 1 ≤ c) (prev : GainAt P c) :
    GainAt P (c+1) := by
  suffices key : ∀ s : {x : ℚ // IsFusible x}, ∀ l : ℕ, 1 ≤ s.val →
      EnxLimit.Grid s.val l → IsFusible (s.val + bit (l+1)) → s.val + bit (l+1) < P →
      (c+1)*l + (c+1)^3 ≤ hmax s.val → hmax s.val + (c+1) ≤ hmax (s.val + bit (l+1)) by
    intro x l fx x1 gx fy yp tall
    exact key ⟨x, fx⟩ l x1 gx fy yp tall
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
  intro l x1 gx fy yp tall
  obtain ⟨x, fx⟩ := s
  simp only at x1 gx fy yp tall ⊢
  have cl : l ≤ c*l := Nat.le_mul_of_pos_left l c1
  have c3 : 8 ≤ (c+1)^3 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ c+1 by omega) 3)
  have hcl : (c+1)*l = c*l + l := by ring
  have bl : bit (l+1) < bit l := bit_lt (Nat.lt_succ_self l)
  have bpos := bit_pos (l+1)
  -- below 2 the height is at most 2l+2 (level_one_height)
  by_cases x2 : x < 2
  · exfalso
    have := level_one_bound fx x1 x2 gx
    omega
  push Not at x2
  have xp : x < P := by linarith
  -- one strict or bottom step at unchanged B: references one column coarser
  have descend : ∀ r : ℚ, IsFusible r → r < x → 1 ≤ r → EnxLimit.Grid r (l-1) → 1 ≤ l →
      IsFusible (r + bit l) → r + bit l < P → hmax x = hmax r + 1 →
      hmax (x + bit (l+1)) = hmax (r + bit l) + 1 →
      hmax x + (c+1) ≤ hmax (x + bit (l+1)) := by
    intro r fr rx r1 gr l1 fr' rp hx hx'
    have e : l - 1 + 1 = l := by omega
    have hl : (c+1)*l = (c+1)*(l-1) + (c+1) := by
      rw [← Nat.mul_succ]; congr 1; omega
    have := rec ⟨r, fr⟩ rx (l-1) r1 gr (by rw [e]; exact fr') (by rw [e]; exact rp)
      (by simp only; omega)
    simp only [e] at this
    omega
  by_cases bot : Theorem6.Bottom x
  · obtain ⟨z, n, fz, hx⟩ := bot
    have ev := edge_val z n
    have z1 : 1 ≤ z := base_one_le fz (by rw [gap_eq]; linarith [bit_pos (hmax z + 1 + n)])
    have ev1 := edge_val z (n+1)
    have bK : bit (hmax z + 1 + (n+1)) + bit (hmax z + 1 + (n+1)) = bit (hmax z + 1 + n) := by
      rw [show hmax z + 1 + (n+1) = hmax z + 1 + n + 1 by omega]; exact bit_half _
    rcases lt_trichotomy (hmax z + 1 + n) l with lt | eq | gt
    · -- (A) the right point stays in the window: references one column coarser
      have hi' : x + bit (l+1) < Theorem6.edge z (n+1) := by
        have : bit (l+1) < bit (hmax z + 1 + (n+1)) := bit_lt (by omega)
        rw [ev1, hx, ev]; linarith
      have es : Theorem6.edge z n < Theorem6.edge z (n+1) :=
        Theorem6.edge_strict z (Nat.lt_succ_self n)
      have g0 := window_good ih fz fx xp (le_of_eq hx.symm) (by rw [hx]; exact es)
      have g1 := window_good ih fz fy yp (by rw [hx]; linarith) hi'
      rw [← hx, sub_self, mul_zero, add_zero] at g0
      have e1 : z + 1 - bit (hmax z + 1 + n) + 2*(x + bit (l+1) - Theorem6.edge z n) =
          z + 1 - bit (hmax z + 1 + n) + bit l := by
        rw [← hx, ← bit_half l]; ring
      rw [e1] at g1
      have bz : bit (hmax z + 1 + n) ≤ 1/2 := bit_le_half (by omega)
      have bh : bit (l+1) < bit (hmax z + 1) := bit_lt (by omega)
      have gr : EnxLimit.Grid (z + 1 - bit (hmax z + 1 + n)) (l-1) :=
        gSub (gAdd (Splits.gridF fz (by omega)) (gOne _)) (gPow _ _ (by omega))
      exact descend _ g0.1 (by rw [hx, ev]; linarith [bit_pos (hmax z + 1)]) (by linarith)
        gr (by omega) g1.1 (by linarith [bit_pos (hmax z + 1)]) g0.2 g1.2
    · -- (B) the right point is the next edge: the unchanged-depth chain
      have ex' : x + bit (l+1) = Theorem6.edge z (n+1) := by
        rw [ev1, hx, ev, show hmax z + 1 + (n+1) = l + 1 by omega, eq]
        linarith [bit_half l]
      obtain ⟨-, fr, hr⟩ := edge_good ih fz (by linarith) (hx ▸ xp)
      obtain ⟨-, fr', hr'⟩ := edge_good ih fz (by linarith) (ex' ▸ yp)
      rw [eq] at fr hr
      rw [show hmax z + 1 + (n+1) = l + 1 by omega] at fr' hr'
      rw [← hx] at hr
      rw [← ex'] at hr'
      have ch := gain_chain ih c1 prev (hmax z) z rfl fz z1 (by omega) fr fr'
        (by rw [ex'] at yp; linarith [bit_pos (hmax z + 1)]) (by omega)
      omega
    · -- (C) a translate x = z+1 with h(z) ≥ l
      rcases n with _ | n
      · rw [Theorem6.edge_zero] at hx
        subst hx
        have gz : EnxLimit.Grid z l := by
          have := gSub gx (gOne l); simpa using this
        exact gain_translate ih c1 prev fz z1 (by omega) gz fx fy yp (by omega)
      · exfalso
        have lg := StrictCharts.positive_depth fz n
        rw [cellR_edge, ← hx] at lg
        exact lg.2 l (by omega) gx
  · -- strict window: references one column coarser 
    obtain ⟨fa, a1, lo, hi⟩ := strict_canonical_edges x2 bot
    generalize base x = a at *
    generalize idx x = i at *
    have ev := edge_val a i
    have ev1 := edge_val a (i+1)
    have bK : bit (hmax a + 1 + (i+1)) + bit (hmax a + 1 + (i+1)) = bit (hmax a + 1 + i) := by
      rw [show hmax a + 1 + (i+1) = hmax a + 1 + i + 1 by omega]; exact bit_half _
    have gE : EnxLimit.Grid (Theorem6.edge a i) (hmax a + 1 + (i+1)) := by
      rw [ev]
      exact gSub (gAdd (gAdd (Splits.gridF fa (by omega)) (gPow _ _ (by omega))) (gOne _))
        (gPow _ _ (by omega))
    have room : hmax a + 1 + (i+1) < l := by
      by_contra! small
      have st := gStep gE (gUp gx small) lo
      change Theorem6.edge a i + bit (hmax a + 1 + (i+1)) ≤ x at st
      rw [ev] at st; rw [ev1] at hi
      linarith
    have gE1 : EnxLimit.Grid (Theorem6.edge a (i+1)) l := by
      rw [ev1]
      exact gSub (gAdd (gAdd (Splits.gridF fa (by omega)) (gPow _ _ (by omega))) (gOne _))
        (gPow _ _ (by omega))
    have st := gStep gx gE1 hi
    change x + bit l ≤ Theorem6.edge a (i+1) at st
    have hi' : x + bit (l+1) < Theorem6.edge a (i+1) := by linarith
    have g0 := window_good ih fa fx xp lo.le hi
    have g1 := window_good ih fa fy yp (by linarith) hi'
    have e1 : a + 1 - bit (hmax a + 1 + i) + 2*(x + bit (l+1) - Theorem6.edge a i) =
        (a + 1 - bit (hmax a + 1 + i) + 2*(x - Theorem6.edge a i)) + bit l := by
      rw [← bit_half l]; ring
    rw [e1] at g1
    have bz : bit (hmax a + 1 + i) ≤ 1/2 := bit_le_half (by omega)
    have bh : bit (hmax a + 1 + (i+1)) ≤ bit (hmax a + 1) := bit_le (by omega)
    have bh' : bit (l+1) < bit (hmax a + 1 + (i+1)) := bit_lt (by omega)
    have gr : EnxLimit.Grid (a + 1 - bit (hmax a + 1 + i) + 2*(x - Theorem6.edge a i)) (l-1) := by
      have g2x : EnxLimit.Grid (2*x) (l-1) :=
        grid_double (by rw [Nat.sub_add_cancel (by omega)]; exact gx)
      have gl1 : EnxLimit.Grid (Theorem6.edge a i) (l-1) := gUp gE (by omega)
      have e : a + 1 - bit (hmax a + 1 + i) + 2*(x - Theorem6.edge a i) =
          ((a + 1 - bit (hmax a + 1 + i)) - (Theorem6.edge a i + Theorem6.edge a i)) + 2*x := by
        ring
      rw [e]
      exact gAdd (gSub (gSub (gAdd (Splits.gridF fa (by omega)) (gOne _)) (gPow _ _ (by omega)))
        (gAdd gl1 gl1)) g2x
    exact descend _ g0.1 (by linarith [bit_pos (hmax a + 1)]) (by linarith)
      gr (by omega) g1.1 (by linarith [bit_pos (hmax a + 1)]) g0.2 g1.2

/-- **Variable gain**. An occupied `x ≥ 1` on any grid `G_k`
whose right half tick `x + b_(k+1)` is occupied below P, with `h(x) ≥ Bk+B³` for an
integer `B ≥ 1`, gains at least B: `h(x)+B ≤ h(x+b_(k+1))`. -/
theorem variable_gain {P x : ℚ} {k B : ℕ} (ih : IH P) (fx : IsFusible x) (x1 : 1 ≤ x)
    (gx : EnxLimit.Grid x k) (fy : IsFusible (x + bit (k+1))) (yp : x + bit (k+1) < P)
    (B1 : 1 ≤ B) (tall : B*k + B^3 ≤ hmax x) : hmax x + B ≤ hmax (x + bit (k+1)) := by
  obtain ⟨c, rfl⟩ : ∃ c, B = c + 1 := ⟨B - 1, by omega⟩
  have all : ∀ c : ℕ, GainAt P (c+1) := by
    intro c
    induction c with
    | zero => simpa using gain_one ih
    | succ c rec => exact gain_step ih (by omega) rec
  exact all c x k fx x1 gx fy yp tall

/-! ## The rows on the minimal pair -/

theorem variable_gain_minimal {C n : ℕ} {P v F g x : ℚ} {k B : ℕ}
    (m : MinimalFailure.Minimal C P v F g n) (fx : IsFusible x) (x1 : 1 ≤ x)
    (gx : EnxLimit.Grid x k) (fy : IsFusible (x + bit (k+1))) (yp : x + bit (k+1) < P)
    (B1 : 1 ≤ B) (tall : B*k + B^3 ≤ hmax x) : hmax x + B ≤ hmax (x + bit (k+1)) :=
  variable_gain m.failed.ih fx x1 gx fy yp B1 tall

theorem low_stage_minimal {C n : ℕ} {P v F g x : ℚ} {b : OmegaBase} {i j k : ℕ}
    (m : MinimalFailure.Minimal C P v F g n) (x2 : 2 < x) (xp : x < P)
    (stage : ExactOrderedOmegaDerivative b x) (hb : b.val = 3/2 - bit (i+2) - bit (i+j+2))
    (depth : LeastGrid x k) : i + j + 1 ≤ k ∧ hmax x ≤ (i+3)*(k+4) :=
  low_stage m.failed.ih x2 xp stage hb depth

theorem finite_height_minimal {C n : ℕ} {P v F g x : ℚ} {k : ℕ}
    (m : MinimalFailure.Minimal C P v F g n) (fx : IsFusible x) (x2 : 2 ≤ x) (xp : x < P)
    (fin : ¬ InfiniteLeftRank x) (depth : LeastGrid x k) : hmax x ≤ 2*k + 2 :=
  finite_height m.failed.ih fx x2 xp fin depth

theorem derivative_height_minimal {C n : ℕ} {P v F g x : ℚ} {j k : ℕ}
    (m : MinimalFailure.Minimal C P v F g n) (x2 : 2 < x) (xp : x < P)
    (rank : ExactOmegaDerivative j x) (depth : LeastGrid x k) :
    j ≤ k ∧ hmax x ≤ 2*k + j + 5 :=
  derivative_height m.failed.ih x2 xp rank depth

end
end FusibleNumber.TheoremC.HeightBridge.EB.GainBounds

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.GainBounds.level_one_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.GainBounds.strict_ref_ne_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.GainBounds.finite_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.GainBounds.low_base_index
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.GainBounds.low_stage
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.GainBounds.derivative_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.GainBounds.variable_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.GainBounds.variable_gain_minimal
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.GainBounds.low_stage_minimal
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.GainBounds.finite_height_minimal
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.GainBounds.derivative_height_minimal
