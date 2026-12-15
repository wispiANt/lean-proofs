module

public import Fusible.Gain
public import Fusible.Big

@[expose] public section

/-!
# `Gain2`: the complete `BigRows.GainInput` record

* `stage_shift`: a finer tick `x - b_m` (m above the least depth of x) follows the
  strict descent of x step by step, with the ordered stage profile unchanged.
* `stage_step`: from low stage (i,j) at depth k and m > k,
  `x - b_m` is at stage (i,j−1) if j > 0, at some (i−1,j') with j' ≤ m if j = 0 < i,
  and has finite left rank if i = j = 0.
* `lowStage_zero_iff`: low stage (0,j) is exactly finite derivative j (the adapter from
  `BigRows.LowStage` to the `ExactOmegaDerivative` form GainBounds uses).
* `gain_input`: `IH P → BigRows.GainInput P`; `gain_input_minimal` from a `Minimal`.

No new public definitions. No `axiom`, no `sorry`.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Gain2
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_succ bit_lt bit_le)
noncomputable section

/-! ## Small facts -/

private theorem two_bit {m : ℕ} (h : 1 ≤ m) : 2 * bit m = bit (m-1) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
  rw [bit_succ, Nat.add_sub_cancel]; ring

private theorem ih_le {P y : ℚ} (ih : IH P) (yP : y ≤ P) : IH y :=
  fun v fv vy => ih v fv (lt_of_lt_of_le vy yP)

private theorem exact_congr {X Y : ℚ} (h : ∀ b, OrderedOmegaDerivative b X ↔ OrderedOmegaDerivative b Y)
    (b : OmegaBase) : ExactOrderedOmegaDerivative b X ↔ ExactOrderedOmegaDerivative b Y := by
  unfold ExactOrderedOmegaDerivative; rw [h, h]

private theorem not_grid_bit (q : ℕ) : ¬ EnxLimit.Grid (bit (q+1)) q :=
  Splits.not_grid_half q

private theorem cellR_edge (a : ℚ) (n : ℕ) : cellR a n = Theorem6.edge a n := by
  unfold cellR Theorem6.edge Theorem6.S; ring

/-- Data of the low-stage base `3/2 - b_(i+2) - b_(i+j+2)`. -/
private theorem low_data (i j : ℕ) :
    IsFusible (3/2 - bit (i+2) - bit (i+j+2)) ∧ hmax (3/2 - bit (i+2) - bit (i+j+2)) = i+j+2 := by
  induction j with
  | zero =>
    have e : (3/2 - bit (i+2) - bit (i+0+2) : ℚ) = PriceLaws.Zlow i := by
      unfold PriceLaws.Zlow; simp only [Theorem6.bit]; ring
    rw [e]; simpa using PriceLaws.Zlow_data i
  | succ j ih =>
    obtain ⟨f, h⟩ := ih
    have e : (3/2 - bit (i+2) - bit (i+(j+1)+2) : ℚ) = (3/2 - bit (i+2) - bit (i+j+2)) +
        1/2^(hmax (3/2 - bit (i+2) - bit (i+j+2)) + 1) := by
      rw [h]; simp only [Theorem6.bit]; ring
    rw [e]
    exact ⟨(succ_eq f).1, by rw [hmax_succ f, h]; omega⟩

private theorem low_one (i j : ℕ) : 1 ≤ (3/2 - bit (i+2) - bit (i+j+2) : ℚ) := by
  have b1 : bit (i+2) ≤ 1/4 := (bit_le (show 2 ≤ i+2 by omega)).trans (by norm_num [Theorem6.bit])
  have b2 : bit (i+j+2) ≤ 1/4 := (bit_le (show 2 ≤ i+j+2 by omega)).trans (by norm_num [Theorem6.bit])
  linarith

/-- The low-stage base as an `OmegaBase`. -/
private def lowB (i j : ℕ) : OmegaBase := ⟨3/2 - bit (i+2) - bit (i+j+2), (low_data i j).1, low_one i j⟩

/-! ## A finer tick follows the strict descent -/

/-- **Stage shift.** Along a strict prefix from x, the finer tick `x - b_m` (m above the
least depth k of x) has the same ordered stages as `z - b_(m-p)` at the end of the prefix
("each strict window transports the subtraction to its reference with
column m−1"). -/
theorem stage_shift {P x z : ℚ} {p : ℕ} (ih : IH P) (b : OmegaBase)
    (w : InteriorPrefix x p z) : ∀ {k m : ℕ}, LeastGrid x k → k < m → x ≤ P →
      (OrderedOmegaDerivative b (x - bit m) ↔ OrderedOmegaDerivative b (z - bit (m-p))) := by
  induction w with
  | nil x => intro k m _ _ _; rw [Nat.sub_zero]
  | @step x d z above inside tail rec =>
    intro k m g km xp
    obtain ⟨k0, g'⟩ := interior_grid_step above inside g
    obtain ⟨e⟩ : Nonempty (StrictRankEdge (T x) x) := ⟨StrictCharts.of_interior above inside⟩
    obtain ⟨-, lo, hi⟩ := StrictCharts.chart_room e g.1
    have bm : bit m < bit k := bit_lt km
    have bm0 := bit_pos m
    have win := orderedOmegaDerivative_window_iff b ih e.occupied
      (show Theorem6.edge e.base e.idx < x - bit m by linarith)
      (show x - bit m < Theorem6.edge e.base (e.idx+1) by linarith [bit_pos k])
      (by linarith)
    have r : ref (x - bit m) e.base e.idx = T x - bit (m-1) := by
      have h1 := StrictCharts.affine e.base x (-bit m) e.idx
      rw [e.reference, ← sub_eq_add_neg] at h1
      rw [h1, ← two_bit (m := m) (by omega)]; ring
    have tx : T x ≤ P := (StrictCharts.prefix_le (StrictCharts.edge_prefix e)).trans xp
    rw [win, r, rec (m := m-1) g' (by omega) tx, show m-1-d = m-(d+1) by omega]

/-- At the end of a strict lag on the cell `cellR a n` of least depth K, the tick
`b_M` (M > K) lands on `a + 1 - b_M'` for some `M' ≤ M` above a grid of a
(index zero directly; positive index through the preceding window,
"reference z_ij+1−bit(m−1)"). -/
theorem cell_tick {P a : ℚ} {n K M : ℕ} (ih : IH P) (fa : IsFusible a)
    (g : LeastGrid (cellR a n) K) (KM : K < M) (zP : cellR a n - bit M ≤ P) :
    ∃ M', M' ≤ M ∧ (∃ L, EnxLimit.Grid a L ∧ L < M') ∧ ∀ b : OmegaBase,
      (OrderedOmegaDerivative b (cellR a n - bit M) ↔ OrderedOmegaDerivative b (a + 1 - bit M')) := by
  rcases n with _ | n
  · have e : cellR a 0 = a + 1 := by rw [cellR_edge, Theorem6.edge_zero]
    have ga : LeastGrid a K := StrictCharts.translate_depth.mp g
    exact ⟨M, le_rfl, ⟨K, ga.1, KM⟩, fun b => by rw [e]⟩
  · have pd := StrictCharts.positive_depth fa n
    have KK : K = hmax a + 1 + (n+1) := by
      rcases lt_trichotomy K (hmax a + 1 + (n+1)) with lt | eq | gt
      · exact (pd.2 _ lt g.1).elim
      · exact eq
      · exact (g.2 _ gt pd.1).elim
    have ez : cellR a (n+1) = Theorem6.edge a (n+1) := cellR_edge a (n+1)
    have e1 := PriceLaws.edge_eq_succ a (n+1)
    have e0 := PriceLaws.edge_eq_succ a n
    have hb : bit (hmax a + 1 + n) = 2 * bit (hmax a + 1 + (n+1)) := by
      rw [show hmax a + 1 + (n+1) = (hmax a + 1 + n) + 1 by omega, bit_succ]; ring
    have bm : bit M < bit K := bit_lt KM
    have bm0 := bit_pos M
    rw [← KK] at hb
    have e1' : Theorem6.edge a (n+1) = Theorem6.S a + 1 - bit K := by rw [KK]; exact e1
    have win := fun b => orderedOmegaDerivative_window_iff b ih fa
      (show Theorem6.edge a n < cellR a (n+1) - bit M by rw [ez, e1', e0]; linarith)
      (show cellR a (n+1) - bit M < Theorem6.edge a (n+1) by rw [ez]; linarith) zP
    have r : ref (cellR a (n+1) - bit M) a n = a + 1 - bit (M-1) := by
      have h1 := StrictCharts.affine a (Theorem6.edge a (n+1)) (-bit M) n
      rw [StrictCharts.affine_top, ← sub_eq_add_neg] at h1
      rw [ez, h1, ← two_bit (m := M) (by omega)]; ring
    refine ⟨M-1, by omega, ⟨hmax a, Splits.gridF fa le_rfl, by omega⟩, fun b => ?_⟩
    rw [win b, r]

/-! ## The terminal edge -/

/-- j > 0: `z_(i,j) + 1 - b_M` is an edge over `z_(i,j-1)`, hence of exact stage
`z_(i,j-1)` ("an edge over its immediate predecessor"). -/
private theorem terminal_pos {P : ℚ} {i j M : ℕ} (ih : IH P)
    (aP : (3/2 - bit (i+2) - bit (i+(j+1)+2) : ℚ) + 1 ≤ P)
    (deep : ∃ L, EnxLimit.Grid (3/2 - bit (i+2) - bit (i+(j+1)+2) : ℚ) L ∧ L < M)
    (b : OmegaBase) :
    ExactOrderedOmegaDerivative b ((3/2 - bit (i+2) - bit (i+(j+1)+2) : ℚ) + 1 - bit M) ↔
      (lowB i j).val = b.val := by
  obtain ⟨f', h'⟩ := low_data i j
  obtain ⟨L, gL, LM⟩ := deep
  have Mlo : i+j+3 ≤ M := by
    by_contra! small
    have g1 : EnxLimit.Grid (3/2 - bit (i+2) - bit (i+(j+1)+2) : ℚ) (i+j+2) := gUp gL (by omega)
    have g2 : EnxLimit.Grid (3/2 - bit (i+2) - bit (i+j+2) : ℚ) (i+j+2) := Splits.gridF f' h'.le
    have g3 := gSub g1 g2
    have e : (3/2 - bit (i+2) - bit (i+(j+1)+2) : ℚ) - (3/2 - bit (i+2) - bit (i+j+2)) =
        bit (i+j+3) := by simp only [Theorem6.bit]; ring
    rw [e] at g3
    exact not_grid_bit (i+j+2) g3
  have e : (3/2 - bit (i+2) - bit (i+(j+1)+2) : ℚ) + 1 - bit M =
      Theorem6.edge (lowB i j).val (M - (i+j+3)) := by
    rw [PriceLaws.edge_eq_succ]
    change _ = Theorem6.S (3/2 - bit (i+2) - bit (i+j+2)) + 1 -
      bit (hmax (3/2 - bit (i+2) - bit (i+j+2)) + 1 + (M - (i+j+3)))
    rw [h', show i+j+2+1+(M-(i+j+3)) = M by omega]
    unfold Theorem6.S gapOf; rw [h']; simp only [Theorem6.bit]; ring
  rw [e]
  exact exact_orderedOmegaDerivative_bottom_iff b _ f' (ih_le ih (by
    rw [← e]; linarith [bit_pos M]))

/-- j = 0 < i: `z_(i,0) + 1 - b_M` is the translate of `z_(i-1, M-i-1)`. -/
private theorem terminal_zero {P : ℚ} {i M : ℕ} (ih : IH P)
    (aP : (3/2 - bit (i+1+2) - bit (i+1+0+2) : ℚ) + 1 ≤ P)
    (deep : ∃ L, EnxLimit.Grid (3/2 - bit (i+1+2) - bit (i+1+0+2) : ℚ) L ∧ L < M)
    (b : OmegaBase) :
    i+2 ≤ M ∧ (ExactOrderedOmegaDerivative b ((3/2 - bit (i+1+2) - bit (i+1+0+2) : ℚ) + 1 - bit M) ↔
      (lowB i (M-i-2)).val = b.val) := by
  obtain ⟨L, gL, LM⟩ := deep
  have ea : (3/2 - bit (i+1+2) - bit (i+1+0+2) : ℚ) = 3/2 - bit (i+2) := by
    simp only [Theorem6.bit]; ring
  rw [ea] at gL aP ⊢
  have Mlo : i+2 ≤ M := by
    by_contra! small
    have g1 : EnxLimit.Grid (3/2 - bit (i+2) : ℚ) (i+1) := gUp gL (by omega)
    have g2 : EnxLimit.Grid (3/2 : ℚ) (i+1) := gUp (⟨3, by norm_num⟩ : EnxLimit.Grid (3/2:ℚ) 1) (by omega)
    have g3 := gSub g2 g1
    rw [show (3/2 : ℚ) - (3/2 - bit (i+2)) = bit (i+2) by ring] at g3
    exact not_grid_bit (i+1) g3
  refine ⟨Mlo, ?_⟩
  obtain ⟨f', -⟩ := low_data i (M-i-2)
  have e : (3/2 - bit (i+2) : ℚ) + 1 - bit M = Theorem6.edge (lowB i (M-i-2)).val 0 := by
    rw [Theorem6.edge_zero]
    change _ = (3/2 - bit (i+2) - bit (i+(M-i-2)+2) : ℚ) + 1
    rw [show i+(M-i-2)+2 = M by omega]; ring
  rw [e]
  exact exact_orderedOmegaDerivative_bottom_iff b _ f' (ih_le ih (by
    rw [← e]; linarith [bit_pos M]))

/-! ## Low price finer-tick stage step -/

/-- **Stage step**. Let x in (2,P) be of low stage (i,j) with least
depth k, and m > k. Then `x - b_m` is of stage (i,j−1) if j > 0, of stage (i−1,j') with
j' ≤ m if j = 0 < i, and of finite left rank if i = j = 0. -/
theorem stage_step {P x : ℚ} {i j k m : ℕ} (ih : IH P) (stage : BigRows.LowStage x i j)
    (xp : x < P) (depth : LeastGrid x k) (km : k < m) :
    (0 < j → BigRows.LowStage (x - bit m) i (j-1)) ∧
    (j = 0 → 0 < i → ∃ j', j' ≤ m ∧ BigRows.LowStage (x - bit m) (i-1) j') ∧
    (i = 0 → j = 0 → ¬ InfiniteLeftRank (x - bit m)) := by
  obtain ⟨b0, hb0, ex⟩ := stage
  have inf : InfiniteLeftRank x := ex.1.infinite
  obtain ⟨p, a, n, lag⟩ := StrictCharts.lag_exists ih xp.le inf
  have ha : a = 3/2 - bit (i+2) - bit (i+j+2) :=
    ((StrictCharts.lag_stage lag ih xp.le b0).mp ex).trans hb0
  obtain ⟨fa, -, w⟩ := lag
  obtain ⟨pk, gz⟩ := w.grid depth
  have zx : cellR a n ≤ x := StrictCharts.prefix_le w
  have a1z : a + 1 ≤ cellR a n := by
    rw [cellR_edge, ← Theorem6.edge_zero]; exact (Theorem6.edge_strict a).monotone (Nat.zero_le n)
  have shift := fun b => stage_shift ih b w depth km xp.le
  obtain ⟨M, Mm, deep, tick⟩ := cell_tick (M := m-p) ih fa gz (by omega) (by linarith [bit_pos (m-p)])
  have all : ∀ b, OrderedOmegaDerivative b (x - bit m) ↔ OrderedOmegaDerivative b (a + 1 - bit M) :=
    fun b => (shift b).trans (tick b)
  have aP : a + 1 ≤ P := by linarith
  subst ha
  refine ⟨fun jp => ?_, fun j0 ip => ?_, fun i0 j0 => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
    refine ⟨lowB i j, by simp [lowB], ?_⟩
    rw [exact_congr all]
    exact (terminal_pos ih aP deep _).mpr rfl
  · subst j0
    obtain ⟨i, rfl⟩ : ∃ i', i = i'+1 := ⟨i-1, by omega⟩
    obtain ⟨Mlo, hiff⟩ := terminal_zero ih aP deep (lowB i (M-i-2))
    refine ⟨M-i-2, by omega, lowB i (M-i-2), by simp [lowB], ?_⟩
    rw [exact_congr all]
    exact hiff.mpr rfl
  · subst i0; subst j0
    intro bad
    have r := ((all omegaBaseOne).mp ((orderedOmegaDerivative_one_iff _).mpr bad)).infinite
    have two := infinite_left_rank_ge_two r
    have e : (3/2 - bit (0+2) - bit (0+0+2) : ℚ) = 1 := by norm_num [Theorem6.bit]
    linarith [bit_pos M, e]

/-! ## Adapter: low stage (0,j) is exact finite derivative j -/

/-- `BigRows.LowStage x 0 j ↔ ExactOmegaDerivative j x`
("(0,j−1) is exactly finite derivative j−1 by orderedOmegaDerivative_finite_iff"). -/
theorem lowStage_zero_iff {x : ℚ} {j : ℕ} :
    BigRows.LowStage x 0 j ↔ ExactOmegaDerivative j x := by
  have hv : (orderedOmegaFiniteBase j).val = 3/2 - bit (0+2) - bit (0+j+2) := by
    change omegaSeedBase j = _
    rw [omegaSeedBase_value]; simp only [Theorem6.bit]; ring
  constructor
  · rintro ⟨b, hb, ex⟩
    have e : b = orderedOmegaFiniteBase j := Subtype.ext (hb.trans hv.symm)
    subst e
    exact ⟨(orderedOmegaDerivative_finite_iff j x).mp ex.1,
      fun bad => ex.2 ((orderedOmegaDerivative_finite_iff (j+1) x).mpr bad)⟩
  · intro r
    exact ⟨orderedOmegaFiniteBase j, hv, (orderedOmegaDerivative_finite_iff j x).mpr r.1,
      fun bad => r.2 ((orderedOmegaDerivative_finite_iff (j+1) x).mp bad)⟩

/-! ## The complete gain input -/

/-- **`GainInput P` under `IH P` alone.** Rows variable gain, low price (with the finer-tick stage
step), finite height and derivative height, in the exact form `BigRows` consumes. -/
theorem gain_input {P : ℚ} (ih : IH P) : BigRows.GainInput P :=
  { variable_gain := fun _ _ _ x1 fx gx fy yp B1 tall =>
      GainBounds.variable_gain ih fx x1 gx fy yp B1 tall
    low_price := fun _ _ _ _ st x2 xp depth => by
      obtain ⟨b, hb, ex⟩ := st
      exact GainBounds.low_stage ih x2 xp ex hb depth
    stage_step := fun _ _ _ _ _ st _ xp depth km _ _ => stage_step ih st xp depth km
    finite_height := fun _ _ x2 xp fx fin depth => GainBounds.finite_height ih fx x2 xp fin depth
    derivative_height := fun _ _ _ x2 xp st depth =>
      (GainBounds.derivative_height ih x2 xp (lowStage_zero_iff.mp st) depth).2 }

/-- The same on a minimal failure. -/
theorem gain_input_minimal {C n : ℕ} {P v F g : ℚ} (m : MinimalFailure.Minimal C P v F g n) :
    BigRows.GainInput P :=
  gain_input m.failed.ih

end
end FusibleNumber.TheoremC.HeightBridge.EB.Gain2

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Gain2.stage_shift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Gain2.cell_tick
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Gain2.stage_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Gain2.lowStage_zero_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Gain2.gain_input
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Gain2.gain_input_minimal
