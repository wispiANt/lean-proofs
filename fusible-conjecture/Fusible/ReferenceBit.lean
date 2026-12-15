module

public import Fusible.CellErasure
public import Fusible.DyadicPrice

@[expose] public section

/-! One reference bit at a real visit. A trace at cut 2 is
enough. We recover the windows while transporting the bit, then recover
the pure suffix directly from the old trace by the two cell transitions. -/

namespace FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_lt bit_le bit_succ)
noncomputable section

theorem cell_value (a : ℚ) (n : ℕ) :
    cellR a n = a + gapOf a + 1 - bit (hmax a + 1 + n) := by
  unfold cellR bit gapOf
  ring

theorem cell_width (a : ℚ) (n : ℕ) :
    cellR a (n+1) = cellR a n + bit (hmax a + 1 + n + 1) := by
  rw [cell_value, cell_value, ← Nat.add_assoc, bit_succ]
  ring

theorem cell_grid {a : ℚ} (fa : IsFusible a) (n : ℕ) :
    EnxLimit.Grid (cellR a n) (hmax a + 1 + n) := by
  rw [cell_value]
  exact gSub (gAdd (gAdd (Splits.gridF fa (by omega)) (gPow _ _ (by omega))) (gOne _))
    (gPow _ _ le_rfl)

theorem cell_bounds (a : ℚ) (n : ℕ) :
    a + 1 ≤ cellR a n ∧ cellR a n < S a + 1 := by
  have h : bit (hmax a + 1 + n) ≤ gapOf a := bit_le (by omega : hmax a + 1 ≤ hmax a + 1 + n)
  rw [cell_value]
  unfold S
  constructor <;> linarith [bit_pos (hmax a + 1 + n)]

theorem cell_base_le {a b : ℚ} {n : ℕ} (fa : IsFusible a) (fb : IsFusible b)
    (h : b + 1 ≤ cellR a n) : b ≤ a := by
  by_contra! lt
  exact (succ_eq fa).2 _ fb ⟨lt, by change b < S a; linarith [(cell_bounds a n).2]⟩

theorem cell_unique {a b : ℚ} {n m : ℕ} (fa : IsFusible a) (fb : IsFusible b)
    (e : cellR a n = cellR b m) : a = b ∧ n = m := by
  have ab := cell_base_le fb fa ((cell_bounds a n).1.trans e.le)
  have ba := cell_base_le fa fb ((cell_bounds b m).1.trans e.ge)
  have same := le_antisymm ab ba
  subst b
  rw [cell_value, cell_value] at e
  rcases lt_trichotomy n m with lt | eq | gt
  · linarith [bit_lt (show hmax a + 1 + n < hmax a + 1 + m by omega)]
  · exact ⟨rfl, eq⟩
  · linarith [bit_lt (show hmax a + 1 + m < hmax a + 1 + n by omega)]

theorem trace_start {x y : ℚ} {d i : ℕ} (y1 : 1 ≤ y)
    (walk : CellTrace 2 x d (cellR y i)) : 2 ≤ x := by
  cases d with
  | zero =>
    have eq : x = cellR y i := walk.at_end
    linarith [(cell_bounds y i).1]
  | succ d => cases walk with | step h _ => exact h

theorem successor_move {b : ℚ} (fb : IsFusible b) (n : ℕ) :
    T (cellR (S b) n) = cellR b (n+1) := by
  have fs : IsFusible (S b) := (succ_eq fb).1
  have hh : hmax (S b) = hmax b+1 := hmax_succ fb
  rw [T_cellR fs, SE1.gap_half hh]
  unfold S cellR
  ring

/-- Stopped synchronization. An arbitrary lead survives all the way to
the specified base. No regularity assumption on the new trace is needed. -/
theorem carry_lead {a y : ℚ} {n m d i : ℕ} (fa : IsFusible a) (fy : IsFusible y)
    (y1 : 1 ≤ y) (walk : CellTrace 2 (cellR a n) d (cellR y i))
    (lead : ℕ) (ahead : n + lead ≤ m) :
    ∃ D j, CellTrace 2 (cellR a m) D (cellR y j) ∧ d ≤ D ∧ i + lead ≤ j := by
  induction d generalizing a n m with
  | zero =>
    obtain ⟨rfl, rfl⟩ := cell_unique fa fy (show cellR a n = cellR y i from walk.at_end)
    exact ⟨0, m, .nil _, le_rfl, ahead⟩
  | succ d rec =>
    cases walk with
    | step start tail =>
      have a1 : 1 ≤ a := cell_base_le fa R2.one_fus (n := n) (by linarith)
      by_cases hs : IsSucc a
      · obtain ⟨b, fb, eq⟩ := hs
        change a = S b at eq
        subst a
        rw [successor_move fb] at tail
        obtain ⟨D, j, path, clock, gain⟩ := rec (m := m+1) fb tail (by omega)
        refine ⟨D+1, j, .step (by linarith [(cell_bounds (S b) m).1]) ?_, by omega, gain⟩
        rwa [successor_move fb]
      · let K := hmax a + n + 1
        have g : EnxLimit.Grid a K := Splits.gridF fa (by dsimp [K]; omega)
        have move : T (cellR a n) = cellR (a - bit K) 0 := by
          rw [T_cellR fa]
          unfold cellR K gapOf bit
          ring
        rw [move] at tail
        obtain ⟨t, l, fl, path, pos, gain, -⟩ :=
          counted_cell_erasure fa (by linarith) m K g (by dsimp [K]; omega)
            (fun h => (hs h).elim)
        have lo : 1 ≤ a - bit K :=
          cell_base_le fl R2.one_fus (n := 0) (by linarith [trace_start y1 tail])
        obtain ⟨D, j, rest, clock, out⟩ :=
          rec (m := l) fl tail (by dsimp [K] at gain; omega)
        exact ⟨t+D, j, (path.lower (by linarith : (2:ℚ) ≤ a - bit K + 1)).append rest,
          by omega, out⟩

/-- A positive index has a last digit in the precision column.
Hence a cell that is already on a coarser grid must be a translate. -/
theorem excess_translate {a : ℚ} {n q : ℕ} (fa : IsFusible a)
    (grid : EnxLimit.Grid (cellR a n) q) (excess : q < hmax a + 1 + n) :
    n = 0 ∧ EnxLimit.Grid a q ∧ q ≤ hmax a := by
  cases n with
  | zero =>
    have tr : cellR a 0 = a + 1 := by unfold cellR; ring
    rw [tr] at grid
    have ga := gSub grid (gOne q)
    rw [add_sub_cancel_right] at ga
    exact ⟨rfl, ga, by omega⟩
  | succ n =>
    let K := hmax a + 1 + n
    have g := gSub (gUp grid (show q ≤ K by dsimp [K]; omega)) (cell_grid fa n)
    rw [cell_width, add_sub_cancel_left] at g
    exact (Splits.not_grid_half K g).elim

/-- Resolve the transported bit locally, allowing q = 0. The new base
in the excess case is below the shifted translate, hence below P. -/
theorem stop {P a : ℚ} {n q : ℕ} (ih : IH P) (fa : IsFusible a) (a1 : 1 ≤ a)
    (grid : EnxLimit.Grid (cellR a n) q) (cap : cellR a n + bit (q+1) < P)
    (reached : q ≤ hmax a + 1 + n) :
    IsFusible (cellR a n + bit (q+1)) ∧
      ∃ t m, CellTrace 2 (cellR a n + bit (q+1)) t (cellR a m) ∧ n+1 ≤ m := by
  rcases reached.eq_or_lt with eq | lt
  · rw [eq, ← cell_width]
    exact ⟨(Theorem6.edge_limit fa (by linarith) (n+1)).1, 0, n+1, .nil _, le_rfl⟩
  obtain ⟨rfl, ga, height⟩ := excess_translate fa grid lt
  let b := a + bit (q+1)
  have bp : a < b := lt_add_of_pos_right _ (bit_pos _)
  have small : b < a + bit q := add_lt_add_of_le_of_lt le_rfl (bit_lt (Nat.lt_succ_self q))
  have gb : EnxLimit.Grid b (q+1) := gAdd (gUp ga (by omega)) (gPow _ _ le_rfl)
  have fb : IsFusible b := by
    have gap : gapOf a ≤ bit (q+1) := bit_le (show q+1 ≤ hmax a+1 by omega)
    apply Shape.rounded (succ_eq fa).1 gb (by linarith)
    · change b - bit (q+1) < a + gapOf a
      dsimp [b]
      linarith [gapOf_pos a]
    · change a + gapOf a < b + bit (q+1)
      dsimp [b]
      linarith [bit_pos (q+1)]
  have tr : cellR a 0 + bit (q+1) = cellR b 0 := by unfold cellR b; ring
  rw [tr] at cap ⊢
  have gain := right_grid_gain ih a1 ga fb bp small (by linarith [(cell_bounds b 0).1])
  obtain ⟨t, m, path, prec, -⟩ := grid_visit_trace fa fb (by linarith) bp.le 0 q ga (by omega)
  exact ⟨(Theorem6.edge_limit fb (by linarith) 0).1, t, m, path.lower (by linarith), by omega⟩

/-- If the shell precision already covers q, the old point is forced
to its lower edge. A strict window therefore cannot be a stop. -/
theorem forced_edge {a x : ℚ} {n q : ℕ} (fa : IsFusible a) (gx : EnxLimit.Grid x q)
    (lo : cellR a n ≤ x) (hi : x < cellR a (n+1)) (reached : q ≤ hmax a + 1 + n) :
    x = cellR a n := by
  by_contra ne
  have space := gStep (cell_grid fa n) (gUp gx reached) (lt_of_le_of_ne lo (Ne.symm ne))
  change cellR a n + bit (hmax a + 1 + n) ≤ x at space
  rw [cell_width] at hi
  exact (not_lt_of_ge space) (hi.trans (add_lt_add_of_le_of_lt le_rfl
    (bit_lt (Nat.lt_succ_self (hmax a + 1 + n)))))

/-- Strict and pure continuations use the same affine map. Even when
N = q-1 the upper edge is on grid q, leaving a whole tick of room. -/
theorem transport {x a : ℚ} {n q : ℕ} (fa : IsFusible a) (gx : EnxLimit.Grid x q)
    (lo : cellR a n ≤ x) (hi : x < cellR a (n+1)) (fine : hmax a + 1 + n < q) :
    0 < q ∧ EnxLimit.Grid (T x) (q-1) ∧
      cellR a n < x + bit (q+1) ∧ x + bit (q+1) < cellR a (n+1) ∧
      T (x + bit (q+1)) = T x + bit q ∧
      (IsFusible (T (x + bit (q+1))) → IsFusible (x + bit (q+1))) := by
  have left : cellR a n < x + bit (q+1) := by linarith [bit_pos (q+1)]
  have right : x + bit (q+1) < cellR a (n+1) := by
    have gu := gUp (cell_grid fa (n+1)) (show hmax a + 1 + (n+1) ≤ q by omega)
    exact (add_lt_add_of_le_of_lt (le_refl x) (bit_lt (Nat.lt_succ_self q))).trans_le (gStep gx gu hi)
  have iv := iv_of fa n lo hi
  have iv' := iv_of fa n left.le right
  refine ⟨by omega, ?_, left, right, ?_, ?_⟩
  · have gd : EnxLimit.Grid (2 * (x - cellR a n)) (q-1) := by
      have diff := gSub gx (gUp (cell_grid fa n) fine.le)
      obtain ⟨z, hz⟩ := diff
      refine ⟨z, ?_⟩
      rw [hz]
      conv_lhs => rw [show q = q-1+1 by omega]
      ring
    have eq : T x = a + 1 - bit (hmax a + 1 + n) + 2 * (x - cellR a n) := by
      rw [T_of iv, cell_value]
      unfold bit gapOf
      ring
    rw [eq]
    exact gAdd (gSub (gAdd (Splits.gridF fa (by omega)) (gOne _))
      (gPow _ _ (by omega))) gd
  · rw [T_of iv', T_of iv, bit_succ q]
    ring
  · intro h
    rw [T_eq iv'] at h
    exact Theorem6.inverse_window (n := n) fa left.le right h

/-- Resolve at this cell, then copy the remainder of the actual walk. -/
theorem stop_and_follow {P a y : ℚ} {q n d i : ℕ} (ih : IH P)
    (fa : IsFusible a) (a1 : 1 ≤ a) (grid : EnxLimit.Grid (cellR a n) q)
    (cap : cellR a n + bit (q+1) < P) (reached : q ≤ hmax a + 1 + n)
    (fy : IsFusible y) (y1 : 1 ≤ y) (walk : CellTrace 2 (cellR a n) d (cellR y i)) :
    IsFusible (cellR a n + bit (q+1)) ∧
      ∃ D j, CellTrace 2 (cellR a n + bit (q+1)) D (cellR y j) ∧ d ≤ D ∧ i+1 ≤ j := by
  obtain ⟨occ, t, m, first, ahead⟩ := stop ih fa a1 grid cap reached
  obtain ⟨s, j, last, clock, gain⟩ := carry_lead fa fy y1 walk 1 ahead
  exact ⟨occ, t+s, j, first.append last, by omega, gain⟩

/-- A real visit from the reference. The floor applies to departures,
and the target base need only be at least one. Both clocks start at zero. -/
theorem reference_one {P x y : ℚ} {k d i : ℕ} (ih : IH P)
    (fx : IsFusible x) (x2 : 2 ≤ x) (gx : EnxLimit.Grid x k) (cap : x + bit (k+1) < P)
    (fy : IsFusible y) (y1 : 1 ≤ y) (walk : CellTrace 2 x d (cellR y i))
    (budget : k ≤ d + (hmax y + 1 + i)) :
    IsFusible (x + bit (k+1)) ∧
      ∃ D j, CellTrace 2 (x + bit (k+1)) D (cellR y j) ∧ d ≤ D ∧ i+1 ≤ j := by
  induction d generalizing x k with
  | zero =>
    have e : x = cellR y i := walk.at_end
    subst x
    exact stop_and_follow ih fy y1 gx cap (by omega) fy y1 walk
  | succ d rec =>
    have x1 : 1 ≤ x := by linarith
    have iv := strip_spec x1
    let a := base x
    let n := idx x
    have fa : IsFusible a := iv.1
    have a1 : 1 ≤ a := (base_spec x1).2.2 _ R2.one_fus (by linarith)
    have lo : cellR a n ≤ x := by
      simpa only [cellR, a, n, add_sub_cancel_left] using iv.2.2.2.2.1
    have hi : x < cellR a (n+1) := by
      simpa only [cellR, a, n, add_sub_cancel_left] using iv.2.2.2.2.2
    by_cases reached : k ≤ hmax a + 1 + n
    · have eq := forced_edge fa gx lo hi reached
      rw [eq] at gx cap walk ⊢
      exact stop_and_follow ih fa a1 gx cap reached fy y1 walk
    obtain ⟨pos, nextGrid, -, -, doubled, liftBack⟩ :=
      transport fa gx lo hi (by omega)
    have tail : CellTrace 2 (T x) d (cellR y i) := by
      cases walk with | step _ t => exact t
    have sx : 2 ≤ x + bit (k+1) := by linarith [bit_pos (k+1)]
    have below : T x + bit k < P := by
      rw [← doubled]
      exact (T_lt (by linarith : 1 ≤ x + bit (k+1))).trans cap
    have old : IsFusible (T x) := (ih x fx (by linarith [bit_pos (k+1)]) _ _ _ iv).1
    have col : k-1+1 = k := by omega
    obtain ⟨occ, D, j, path, clock, gain⟩ := rec old (trace_start y1 tail) nextGrid
      (by rwa [col]) tail (by omega)
    rw [col, ← doubled] at occ path
    exact ⟨liftBack occ, D+1, j, .step sx path, by omega, gain⟩

theorem floor_bounds (r : ℚ) (k : ℕ) :
    EnxLimit.Grid (gridFloor r k) k ∧ gridFloor r k ≤ r ∧ r < gridFloor r k + bit k := by
  have p : (0:ℚ) < 2^k := by positivity
  refine ⟨⟨⌊r * 2^k⌋, rfl⟩, (div_le_iff₀ p).2 (Int.floor_le _), ?_⟩
  unfold gridFloor bit
  rw [← add_div]
  exact (lt_div_iff₀ p).2 (Int.lt_floor_add_one _)

/-- The unfrozen caller. The one bit means the reference lies in the
upper half of the current grid interval. Both floors are the actual
reference prefixes, with no virtual steps before time zero. -/
theorem reference_floor_one {P r y : ℚ} {k d i : ℕ} (ih : IH P)
    (fr : IsFusible r) (rp : r < P) (one : gridFloor r k + bit (k+1) ≤ r)
    (fy : IsFusible y) (y1 : 1 ≤ y) (walk : CellTrace 2 (gridFloor r k) d (cellR y i))
    (budget : k ≤ d + (hmax y + 1 + i)) :
    IsFusible (gridFloor r k) ∧ gridFloor r (k+1) = gridFloor r k + bit (k+1) ∧
      IsFusible (gridFloor r (k+1)) ∧
      ∃ D j, CellTrace 2 (gridFloor r (k+1)) D (cellR y j) ∧ d ≤ D ∧ i+1 ≤ j := by
  obtain ⟨gx, lo, hi⟩ := floor_bounds r k
  obtain ⟨gz, lz, hz⟩ := floor_bounds r (k+1)
  have x2 := trace_start y1 walk
  have fx := Shape.rounded fr gx (by linarith) (by
    change gridFloor r k - bit k < r
    linarith [bit_pos k]) hi
  have halfGrid : EnxLimit.Grid (gridFloor r k + bit (k+1)) (k+1) :=
    gAdd (gUp gx (by omega)) (gPow _ _ le_rfl)
  have eq : gridFloor r (k+1) = gridFloor r k + bit (k+1) := by
    rcases lt_trichotomy (gridFloor r (k+1)) (gridFloor r k + bit (k+1)) with lt | e | gt
    · exact (not_lt_of_ge ((gStep gz halfGrid lt).trans one) hz).elim
    · exact e
    · have h := (gStep halfGrid gz gt).trans lz
      change gridFloor r k + bit (k+1) + bit (k+1) ≤ r at h
      linarith [bit_succ k]
  refine ⟨fx, eq, ?_⟩
  rw [eq]
  exact reference_one ih fx x2 gx (one.trans_lt rp) fy y1 walk budget

end
end FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.cell_value
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.cell_width
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.cell_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.cell_bounds
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.cell_base_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.cell_unique
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.trace_start
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.successor_move
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.carry_lead
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.excess_translate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.stop
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.forced_edge
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.transport
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.stop_and_follow
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.reference_one
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.floor_bounds
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ReferenceBit.reference_floor_one
