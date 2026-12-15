-- `LeafVisitAStage`: the BoundVisit leaf VisitAStage, proved under one
-- named hypothesis (PureBaseGe: R's pure walk starts on a base b ≥ Z).
module

public import Fusible.BoundVisit
public import Fusible.CellErasure
public import Fusible.PullBack

@[expose] public section

/-! Visit A: R visits the exact stage Z of V at precision M₁ > H−p with t+1+M₁ < H.

* `finer_tick`: V−u copies V's strict charts one
  tick lower, so V−u's first pure cell is Z+1−b_{j*} with j* = H−p: positive on the predecessor a
  of a successor Z at precision j*, or the translate on a = Z−b_{j*} for a limit Z.
* `succ_visit`: a positive-index visit to a comes from Z = S a at one index less.
* `limit_visit`: a skip over a limit Z, or a departure from Z at precision ≤ j*,
  lands at or below a at index zero, so Z is visited at precision M₁ > j*.
* `limit_time` (CellErasure): the walk from Z to a takes at least 1+M₁−j*
  steps and arrives at index at least M₁−j*.
* `VisitAStage_proved`: the leaf, from (20) as carried by `VisitA`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitastage
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_succ bit_lt)
open Integration (Normal tail VisitA)
noncomputable section
set_option maxHeartbeats 1600000

/-! ## Named hypothesis -/

/-- R starts its pure walk on a base
b ≥ Z, where Z is V's exact stage. The argument gets it from (the split X,V at P₀, or the
explicit bottom bound). It takes all the slot's antecedents and the Visit A datum. -/
def PureBaseGe : Prop := ∀ {C n K l D : ℕ} {P v F g θ X V : ℚ},
  Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = tail P v g n →
  ¬ InfiniteLeftRank (ref P v n) → F+bit (K+1) < V →
  VisitA (V-bit (hmax g)) (ref P v n-θ) →
  ∀ {b : ℚ} {q k : ℕ} {B : OmegaBase},
    StrictLag (ref P v n-θ) q b k → ExactOrderedOmegaDerivative B V → 1 < B.val →
    B.val ≤ b

/-! ## Cells -/

theorem cell_eq_edge (y : ℚ) (n : ℕ) : cellR y n = Theorem6.edge y n := by
  simp only [cellR, Theorem6.edge, Theorem6.S]

theorem cell_lt (y : ℚ) (n : ℕ) : cellR y n < y+gapOf y+1 := by
  have : 0 < gapOf y/2^n := by have := gapOf_pos y; positivity
  unfold cellR
  linarith

theorem cell_gt {y : ℚ} {n : ℕ} (pos : 0 < n) : y+1 < cellR y n := by
  have g := gapOf_pos y
  have two : (1:ℚ) < 2^n := one_lt_pow₀ (by norm_num) (by omega)
  have : gapOf y/2^n < gapOf y := div_lt_self g two
  unfold cellR
  linarith

theorem cell_zero (y : ℚ) : cellR y 0 = y+1 := by
  unfold cellR
  rw [pow_zero, div_one]
  ring

theorem cell_bit {y : ℚ} (n : ℕ) : cellR y n = y+gapOf y+1-bit (hmax y+1+n) := by
  simp only [cellR, gapOf, bit]
  ring

/-- No occupied point lies strictly between c and its successor. -/
theorem below_succ {c Z : ℚ} (fc : IsFusible c) (fZ : IsFusible Z) (lt : c < Z) :
    c+gapOf c ≤ Z :=
  le_of_not_gt fun h => (succ_eq fc).2 Z fZ ⟨lt, h⟩

/-- A cell at or above Z+1 sits on a base at least Z. -/
theorem base_ge_of_cell {y Z : ℚ} {n : ℕ} (fy : IsFusible y) (fZ : IsFusible Z)
    (h : Z+1 ≤ cellR y n) : Z ≤ y := by
  by_contra! lt
  linarith [cell_lt y n, below_succ fy fZ lt]

theorem T_cell_val {y : ℚ} (fy : IsFusible y) (n : ℕ) :
    T (cellR y n) = y+1-bit (hmax y+1+n) := by
  rw [T_cellR fy]
  simp only [gapOf, bit]
  ring

theorem T_cell_succ {c : ℚ} (fc : IsFusible c) (n : ℕ) :
    T (cellR (c+gapOf c) n) = cellR c (n+1) := by
  have fs : IsFusible (c+gapOf c) := (succ_eq fc).1
  have hs : hmax (c+gapOf c) = hmax c+1 := hmax_succ fc
  have gh : gapOf (c+gapOf c) = gapOf c/2 := SE1.gap_half hs
  rw [T_cellR fs, gh]
  unfold cellR
  rw [pow_succ]
  ring

/-- One step of a pure walk: the image of a cell is a cell, either one index up on the
predecessor or a translate (index zero). -/
theorem step_cell {y : ℚ} (fy : IsFusible y) (y1 : 1 ≤ y) (n : ℕ) :
    ∃ y' n', IsFusible y' ∧ T (cellR y n) = cellR y' n' ∧ (y = y'+gapOf y' ∨ n' = 0) := by
  by_cases sy : IsSucc y
  · obtain ⟨c, fc, rfl⟩ := sy
    exact ⟨c, n+1, fc, T_cell_succ fc n, Or.inl rfl⟩
  · have g : EnxLimit.Grid y (hmax y+1+n) := Splits.gridF fy (by omega)
    have f : IsFusible (y-bit (hmax y+1+n)) := limit_sub_grid fy (by linarith) sy g
    refine ⟨_, 0, f, ?_, Or.inr rfl⟩
    rw [T_cell_val fy, cell_zero]
    ring

/-! ## The finer tick at V -/

theorem edge_lt_succ (v : ℚ) (n : ℕ) : Theorem6.edge v n < Theorem6.edge v (n+1) := by
  rw [← cell_eq_edge, ← cell_eq_edge]
  have p : 0 < gapOf v/2^n := by have := gapOf_pos v; positivity
  have e : gapOf v/2^(n+1) = gapOf v/2^n/2 := by rw [pow_succ]; ring
  unfold cellR
  linarith

/-- A point strictly inside a chart window is not a bottom. -/
theorem not_bottom_inside {a q : ℚ} {i : ℕ} (fa : IsFusible a)
    (lo : Theorem6.edge a i < q) (hi : q < Theorem6.edge a (i+1)) : ¬ Bottom q := by
  intro hb
  obtain ⟨v, n, fv, e⟩ := bottom_iff.mp hb
  obtain ⟨b1, i1⟩ := window_labels fa lo.le hi
  obtain ⟨b2, i2⟩ := window_labels fv (le_of_eq e.symm) (by rw [e]; exact edge_lt_succ v n)
  have hv : v = a := b2.symm.trans b1
  have hn : n = i := i2.symm.trans i1
  subst hv hn
  exact lo.ne' e

/-- The strict shift: lowering a strict prefix by less than one least tick keeps it strict. -/
theorem shift_interior {x z δ : ℚ} {p k : ℕ} (w : InteriorPrefix x p z) (g : LeastGrid x k)
    (pos : 0 < δ) (lt : δ < bit k) : InteriorPrefix (x-δ) p (z-2^p*δ) := by
  induction w generalizing k δ with
  | nil y => simpa using InteriorPrefix.nil (y-δ)
  | @step q d z above inside _ ih =>
    have e := of_interior above inside
    obtain ⟨lo, eq⟩ := shift_step e g.1 pos.le lt.le
    obtain ⟨pos', grid⟩ := interior_grid_step above inside g
    have room := (chart_room e g.1).2.1
    have nb : ¬ Bottom (q-δ) :=
      not_bottom_inside e.occupied (by linarith) (by linarith [e.upper])
    have dbl : 2*δ < bit (k-1) := by
      have hb := bit_succ (k-1)
      rw [Nat.sub_add_cancel pos'] at hb
      linarith
    apply InteriorPrefix.step lo nb
    rw [eq, pow_succ, mul_assoc]
    exact ih grid (by positivity) dbl

/-- Grid of a successor (CellErasure's private `exact_grid_succ`). -/
theorem succ_grid {c : ℚ} (fc : IsFusible c) {m : ℕ} (g : EnxLimit.Grid (c+gapOf c) m) :
    hmax (c+gapOf c) ≤ m := by
  have hc : hmax (c+gapOf c) = hmax c+1 := hmax_succ fc
  rw [hc]
  by_contra! small
  have g' := gSub (gUp g (by omega : m ≤ hmax c)) (Splits.gridF fc le_rfl)
  rw [show c+gapOf c-c = 1/2^(hmax c+1) by unfold gapOf; ring] at g'
  exact Splits.not_grid_half _ g'

/-- A strict prefix landing on Z+1−b_m with Z > 1 has reached its first pure cell: positive on
the predecessor at precision m for a successor Z, the translate on Z−b_m for a limit Z. -/
theorem translate_lag {x B : ℚ} {p m : ℕ} (w : InteriorPrefix x p (B+1-bit m))
    (fB : IsFusible B) (B1 : 1 < B)
    (hs : IsSucc B → hmax B ≤ m) (hl : ¬ IsSucc B → EnxLimit.Grid B m) :
    ∃ a j, StrictLag x p a j ∧
      ((IsFusible a ∧ a+gapOf a = B ∧ m = hmax a+1+j) ∨
       (¬ IsSucc B ∧ EnxLimit.Grid B m ∧ j = 0 ∧ a = B-bit m)) := by
  by_cases sB : IsSucc B
  · have m1 := hs sB
    obtain ⟨c, fc, e⟩ := sB
    have hc : hmax B = hmax c+1 := by rw [e]; exact hmax_succ fc
    have c1 : 1 ≤ c := by
      by_contra! small
      have : c+gapOf c ≤ 1 := below_succ fc R2.one_fus small
      linarith
    refine ⟨c, m-(hmax c+1), ⟨fc, c1, ?_⟩, Or.inl ⟨fc, e.symm, by omega⟩⟩
    rw [cell_bit, ← e, show hmax c+1+(m-(hmax c+1)) = m by omega]
    exact w
  · have g := hl sB
    have f : IsFusible (B-bit m) := limit_sub_grid fB (by linarith) sB g
    have a1 : 1 ≤ B-bit m := by
      have := PullBack.bit_le_of_grid_lt (gOne m) g B1
      linarith
    refine ⟨B-bit m, 0, ⟨f, a1, ?_⟩, Or.inr ⟨sB, g, rfl, rfl⟩⟩
    rw [cell_zero, show B-bit m+1 = B+1-bit m by ring]
    exact w

theorem bit_double (n : ℕ) : bit n = 2*bit (n+1) := by
  rw [bit_succ]
  ring

/--. V−u, u = b_H, follows V's strict charts one
tick lower. Its first pure cell is Z+1−b_{H−p}: for Z = S a it is positive on a at precision
H−p; for limit Z it is the translate on a = Z−b_{H−p}. -/
theorem finer_tick {P V : ℚ} {H l : ℕ} (ih : IH P) (vp : V < P) (gv : EnxLimit.Grid V l)
    (lH : l < H) {B : OmegaBase} (ex : ExactOrderedOmegaDerivative B V) (B1 : 1 < B.val) :
    ∃ p a j, p ≤ H ∧ StrictLag (V-bit H) p a j ∧
      ((IsFusible a ∧ a+gapOf a = B.val ∧ H-p = hmax a+1+j) ∨
       (¬ IsSucc B.val ∧ EnxLimit.Grid B.val (H-p) ∧ j = 0 ∧ a = B.val-bit (H-p))) := by
  have inf : InfiniteLeftRank V := ex.1.infinite
  have fV : IsFusible V := ex.1.infinite 0
  obtain ⟨p', a', i', lagV⟩ := lag_exists ih vp.le inf
  have aB : a' = B.val := (lag_stage lagV ih vp.le B).mp ex
  rw [aB] at lagV
  obtain ⟨k, gk⟩ := least_exists fV
  have kl : k ≤ l := le_of_not_gt fun lt => gk.2 _ lt gv
  have pk := (lag_grid lagV gk).1
  have kH : k < H := by omega
  have sh := shift_interior lagV.2.2 gk (bit_pos H) (bit_lt kH)
  rw [tick_scale (by omega : p' ≤ H)] at sh
  have fB := B.2.1
  rcases lag_reduced_depth lagV gk with ⟨i0, depth⟩ | ⟨ipos, kp⟩
  · subst i0
    rw [cell_zero] at sh
    obtain ⟨a, j, lag, cases⟩ := translate_lag sh fB B1
      (fun s => by
        obtain ⟨c, fc, e⟩ := s
        have d := depth.1
        rw [e] at d ⊢
        exact (succ_grid fc d).trans (by omega))
      (fun _ => gUp depth.1 (by omega))
    exact ⟨p', a, j, by omega, lag, cases⟩
  · obtain ⟨i0, rfl⟩ : ∃ i0, i' = i0+1 := ⟨i'-1, by omega⟩
    set w := cellR B.val (i0+1)-bit (H-p') with hw
    have e0 : Theorem6.edge B.val i0 = cellR B.val (i0+1)-bit (hmax B.val+1+(i0+1)) := by
      rw [← cell_eq_edge, cell_bit, cell_bit]
      simp only [bit]
      ring
    have ltb : bit (H-p') < bit (hmax B.val+1+(i0+1)) := bit_lt (by omega)
    have lo : Theorem6.edge B.val i0 < w := by rw [e0, hw]; linarith
    have hi : w < Theorem6.edge B.val (i0+1) := by
      rw [← cell_eq_edge, hw]; linarith [bit_pos (H-p')]
    have w₂ : 2 ≤ w := by
      have := L_boundvisit.bv_cell_ge B.val i0
      rw [cell_eq_edge] at this
      linarith
    have nb := not_bottom_inside fB lo hi
    have Tw : T w = B.val+1-bit (H-(p'+1)) := by
      rw [half_open fB lo.le hi]
      have ew : w = Theorem6.edge B.val (i0+1)+(-bit (H-p')) := by
        rw [hw, cell_eq_edge]; ring
      rw [ew, affine, affine_top]
      have hb := bit_double (H-(p'+1))
      rw [show H-(p'+1)+1 = H-p' by omega] at hb
      linarith
    have one : InteriorPrefix w 1 (B.val+1-bit (H-(p'+1))) := by
      have := InteriorPrefix.step w₂ nb (InteriorPrefix.nil (T w))
      rw [Tw, zero_add] at this
      exact this
    have sh2 := StrictCharts.append sh one
    obtain ⟨a, j, lag, cases⟩ := translate_lag sh2 fB B1
      (fun _ => by omega) (fun _ => Splits.gridF fB (by omega))
    exact ⟨p'+1, a, j, by omega, lag, cases⟩

/-! ## The pure walk to a -/

/-- At a successor stage Z = S a, a positive-index visit to a by a pure walk from a
base at least Z comes via Z, one step earlier, at one index less. -/
theorem succ_visit {c : ℚ} (fc : IsFusible c) (c1 : 1 ≤ c) {k : ℕ} (kpos : 0 < k) :
    ∀ (s : ℕ) (y : ℚ) (n : ℕ), IsFusible y → c+gapOf c ≤ y →
      CellTrace 1 (cellR y n) s (cellR c k) →
      ∃ s', s'+1 = s ∧ CellTrace 1 (cellR y n) s' (cellR (c+gapOf c) (k-1)) := by
  have fZ : IsFusible (c+gapOf c) := (succ_eq fc).1
  intro s
  induction s with
  | zero =>
    intro y n fy Zy w
    have e : cellR y n = cellR c k := by simpa using w.at_end
    linarith [cell_lt c k, L_boundvisit.bv_cell_ge y n]
  | succ s ih =>
    intro y n fy Zy w
    cases w with
    | step hx rest =>
      rcases Zy.eq_or_lt with eq | gt
      · rw [← eq, T_cell_succ fc] at rest
        obtain ⟨d0, kk⟩ := PullBack.visit_unique fc (CellTrace.nil (cellR c (n+1))) rest
        refine ⟨0, by omega, ?_⟩
        rw [← eq, show k-1 = n by omega]
        exact .nil _
      · obtain ⟨y', n', fy', e, how⟩ := step_cell fy (by linarith [gapOf_pos c]) n
        rw [e] at rest
        by_cases big : c+gapOf c+1 ≤ cellR y' n'
        · obtain ⟨s', hs', w'⟩ := ih y' n' fy' (base_ge_of_cell fy' fZ big) rest
          refine ⟨s'+1, by omega, .step hx ?_⟩
          rw [e]
          exact w'
        · exfalso
          push Not at big
          have le := PullBack.trace_le rest
          rcases lt_trichotomy y' c with lt | eq | gt'
          · linarith [cell_lt y' n', below_succ fy' fc lt, L_boundvisit.bv_cell_ge c k]
          · rw [eq] at rest how
            obtain ⟨-, kk⟩ := PullBack.visit_unique fc (CellTrace.nil (cellR c n')) rest
            rcases how with h | h
            · exact absurd h (ne_of_gt gt)
            · omega
          · have := L_boundvisit.bv_cell_ge y' n'
            exact (succ_eq fc).2 y' fy' ⟨gt', (by linarith : y' < c+gapOf c)⟩

/-- At a limit stage Z on grid J, with a = Z−b_J, a pure walk from a base at least Z
that visits a at a positive index visits Z at precision above J. A skip over Z, or a departure
from Z at precision at most J, lands at or below a at index zero. -/
theorem limit_visit {Z : ℚ} {J : ℕ} (fZ : IsFusible Z) (gZ : EnxLimit.Grid Z J)
    (fa : IsFusible (Z-bit J)) (a1 : 1 ≤ Z-bit J) {m : ℕ} (mpos : 0 < m) :
    ∀ (s : ℕ) (y : ℚ) (n : ℕ), IsFusible y → Z ≤ y →
      CellTrace 1 (cellR y n) s (cellR (Z-bit J) m) →
      ∃ s' n', s' ≤ s ∧ J < hmax Z+1+n' ∧ CellTrace 1 (cellR y n) s' (cellR Z n') ∧
        CellTrace 1 (cellR Z n') (s-s') (cellR (Z-bit J) m) := by
  have aZ : Z-bit J < Z := by linarith [bit_pos J]
  have top : cellR (Z-bit J) m < Z+1 := by
    linarith [cell_lt (Z-bit J) m, below_succ fa fZ aZ]
  have gt := cell_gt (y := Z-bit J) mpos
  intro s
  induction s with
  | zero =>
    intro y n fy Zy w
    have e : cellR y n = cellR (Z-bit J) m := by simpa using w.at_end
    linarith [L_boundvisit.bv_cell_ge y n]
  | succ s ih =>
    intro y n fy Zy w
    have w₀ := w
    cases w with
    | step hx rest =>
      have le := PullBack.trace_le rest
      rw [T_cell_val fy] at le
      -- le : cellR a m ≤ y+1−b_M, so y − b_M > a = Z − b_J
      rcases Zy.eq_or_lt with eq | gtZ
      · by_cases prec : J < hmax Z+1+n
        · rw [← eq] at w₀
          refine ⟨0, n, by omega, prec, ?_, by simpa using w₀⟩
          rw [← eq]
          exact .nil _
        · exfalso
          rw [← eq] at le
          have := PullBack.bit_anti (show hmax Z+1+n ≤ J by omega)
          linarith
      · by_cases big : Z+1 ≤ T (cellR y n)
        · obtain ⟨y', n', fy', e, -⟩ := step_cell fy (by linarith [bit_pos J]) n
          rw [e] at big rest
          obtain ⟨s', n'', hs, prec, w₁, w₂⟩ := ih y' n' fy' (base_ge_of_cell fy' fZ big) rest
          refine ⟨s'+1, n'', by omega, prec, .step hx ?_, ?_⟩
          · rw [e]; exact w₁
          · rw [show s+1-(s'+1) = s-s' by omega]
            exact w₂
        · exfalso
          push Not at big
          rw [T_cell_val fy] at big
          have hy : EnxLimit.Grid y (hmax y) := Splits.gridF fy le_rfl
          by_cases hJ : hmax y ≤ J
          · have gyJ := gUp hy hJ
            have step := PullBack.bit_le_of_grid_lt gZ gyJ gtZ
            by_cases MJ : hmax y+1+n ≤ J
            · have g1 : EnxLimit.Grid (y-bit (hmax y+1+n)) J := gSub gyJ (gPow _ _ MJ)
              have g2 : EnxLimit.Grid (Z-bit J) J := gSub gZ (gPow _ _ le_rfl)
              have := PullBack.bit_le_of_grid_lt g2 g1 (by linarith)
              linarith
            · have := bit_lt (show J < hmax y+1+n by omega)
              linarith
          · have gZy := gUp gZ (show J ≤ hmax y by omega)
            have step := PullBack.bit_le_of_grid_lt gZy hy gtZ
            have := bit_lt (show hmax y < hmax y+1+n by omega)
            linarith

/-- (CellErasure): from Z at precision M₁ > J the walk to a = Z−b_J takes at
least 1+M₁−J steps and arrives at index at least M₁−J. -/
theorem limit_time {Z : ℚ} {J n d m : ℕ} (fZ : IsFusible Z) (Z0 : 0 < Z) (ns : ¬ IsSucc Z)
    (gZ : EnxLimit.Grid Z J) (a1 : 1 ≤ Z-bit J) (prec : J < hmax Z+1+n)
    (w : CellTrace 1 (cellR Z n) d (cellR (Z-bit J) m)) :
    hmax Z+1+n-J+1 ≤ d ∧ hmax Z+1+n-J ≤ m := by
  obtain ⟨d', m', fa, er, -, idx, time⟩ :=
    counted_cell_erasure fZ Z0 n J gZ (by omega) (fun s => absurd s ns)
  obtain ⟨dd, mm⟩ := PullBack.visit_unique fa (er.lower (by linarith)) w
  have := time ns
  omega

/-! ## The leaf -/

/-- **VisitAStage**, under `PureBaseGe`. -/
theorem VisitAStage_proved (base : PureBaseGe) : L_boundvisit.VisitAStage := by
  intro C n K l D P v F g θ X V z h eq fin lt visit a p j B lag ex b1
  have ih : IH P := h.failed.ih
  have lH : l < hmax g := by have := z.deep; omega
  obtain ⟨p0, a0, j0, pH, lag0, cases⟩ := finer_tick ih z.belowV z.gridV lH ex b1
  obtain ⟨e1, e2, e3⟩ := lag_unique lag0 lag
  subst p a j
  have visit' := visit
  obtain ⟨a2, i2, m2, p2, t2, lag2, tr, mpos, time⟩ := visit'
  obtain ⟨e4, e5, e6⟩ := lag_unique lag2 lag0
  subst p2 a2 i2
  obtain ⟨b, q, k0, s, lagR, walk, rfl⟩ := L_boundvisit.reset_lag tr lag0.1 lag0.2.1
  have bB : B.val ≤ b := base z h eq fin lt visit lagR ex b1
  have head : CellTrace 1 (ref P v n-θ) q (cellR b k0) := lagR.2.2.to_trace
  have walk1 := walk.lower (by norm_num : (1:ℚ) ≤ 2)
  rcases cases with ⟨fa, hS, hp⟩ | ⟨ns, gZ, rfl, ha⟩
  · -- Successor stage Z = S a.
    obtain ⟨s', hs', w'⟩ :=
      succ_visit fa lag0.2.1 (k := j0+m2) (by omega) s b k0 lagR.1 (by rw [hS]; exact bB) walk1
    have hB : hmax B.val = hmax a0+1 := by rw [← hS]; exact hmax_succ fa
    refine ⟨q+s', j0+m2-1, ?_, ?_, ?_⟩
    · have := head.append w'
      rw [hS] at this
      exact this
    · omega
    · omega
  · -- Limit stage Z; V−u's first pure cell is the translate on a = Z−b_{H−p}.
    subst ha
    have walk0 : CellTrace 1 (cellR b k0) s (cellR (B.val-bit (hmax g-p0)) m2) := by
      simpa using walk1
    obtain ⟨s', n', hs, prec, w₁, w₂⟩ :=
      limit_visit B.2.1 gZ lag0.1 lag0.2.1 mpos s b k0 lagR.1 bB walk0
    obtain ⟨dt, -⟩ := limit_time B.2.1 (by linarith) ns gZ lag0.2.1 prec w₂
    refine ⟨q+s', n', head.append w₁, by omega, ?_⟩
    simp only [Nat.add_zero, zero_add] at time
    omega

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitastage

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitastage.VisitAStage_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitastage.finer_tick
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitastage.succ_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitastage.limit_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitastage.limit_time
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitastage.shift_interior
