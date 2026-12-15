-- `LeafShiftedWalk`: the leaf ShiftedWalk of `Shifts` (the chart
-- shift).
module

public import Fusible.Shifts

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_shiftedwalk
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Integration
noncomputable section

/-- The strict edge `edge a n` of Theorem6 is the cell `C(a,n)`. -/
theorem edge_cell (a : ℚ) (n : ℕ) : Theorem6.edge a n = cellR a n := by
  rw [ReferenceBit.cell_value]
  unfold Theorem6.edge Theorem6.S
  have h := Splits.pw_add (hmax a + 1) n
  change bit (hmax a + 1 + n) = gapOf a / 2 ^ n at h
  rw [h]

/-- (the chart shift, both cases at once). Walk an interior prefix of x and,
alongside, the point `x + b_L − b_J`, where L is x's least grid and `B = x + b_L` is on grid
`J ≤ L`. At each strict step of x the window of x has endpoints consecutive on grid M+1, and B
lies in `(edge, next edge]` (upper equality allowed), so `J ≥ M+1`. Hence `B − b_J` stays in the
closed lower end of the same window ("subtracting one least tick stays in that
closed chart"), the same affine map applies, and the tick doubles. The partner is a legal inverse
fusion (Theorem6.inverse_window), so occupancy lifts back. -/
theorem shift_walk {x z : ℚ} {d : ℕ} (w : InteriorPrefix x d z) :
    ∀ {L J : ℕ}, LeastGrid x L → EnxLimit.Grid (x + bit L) J → J ≤ L →
    ∃ J', J' + d = J ∧ d ≤ L ∧ EnxLimit.Grid (z + bit (L-d)) J' ∧
      CellTrace 1 (x + bit L - bit J) d (z + bit (L-d) - bit J') ∧
      (IsFusible (z + bit (L-d) - bit J') → IsFusible (x + bit L - bit J)) := by
  induction w with
  | nil x =>
    intro L J _ gB _
    exact ⟨J, by omega, Nat.zero_le _, by simpa using gB, by simpa using CellTrace.nil _, id⟩
  | @step x d z above inside tail ih =>
    intro L J gx gB JL
    have one : (1:ℚ) ≤ x := by linarith
    have fa : IsFusible (base x) := (base_spec one).1
    have iv := strip_spec one
    have lo : Theorem6.edge (base x) (idx x) ≤ x := by
      simpa [Theorem6.edge, Theorem6.S, sub_self, add_sub_cancel_left] using iv.2.2.2.2.1
    have hi : x < Theorem6.edge (base x) (idx x + 1) := by
      simpa [Theorem6.edge, Theorem6.S, sub_self, add_sub_cancel_left] using iv.2.2.2.2.2
    obtain ⟨tick, -, -, -⟩ := StrictProof.stripTick above inside gx.1
    obtain ⟨M, hM⟩ : ∃ M, M = hmax (base x) + 1 + idx x := ⟨_, rfl⟩
    rw [← hM] at tick
    -- the window's endpoints, consecutive on grid M+1
    have e0 : Theorem6.edge (base x) (idx x) = cellR (base x) (idx x) := edge_cell _ _
    have e1 : Theorem6.edge (base x) (idx x + 1) = cellR (base x) (idx x) + bit (M+1) := by
      rw [edge_cell, ReferenceBit.cell_width, hM]
    have g0 : EnxLimit.Grid (cellR (base x) (idx x)) M := by rw [hM]; exact ReferenceBit.cell_grid fa (idx x)
    have c1 := (ReferenceBit.cell_bounds (base x) (idx x)).1
    have an := nonneg fa
    rw [e0] at lo
    rw [e1] at hi
    have x0 : cellR (base x) (idx x) < x :=
      lt_of_le_of_ne lo fun h => inside (h ▸ cell_bottom fa (idx x))
    have bM := bit_lt (show M < M+1 by omega)
    -- B = x + b_L ≤ next edge, on grid J ≥ M+1
    have Bhi : x + bit L ≤ cellR (base x) (idx x) + bit (M+1) := by
      have g1 : EnxLimit.Grid (cellR (base x) (idx x) + bit (M+1)) L :=
        gAdd (gUp g0 (by omega)) (gPow _ _ (by omega))
      exact gStep gx.1 g1 hi
    have bL := bit_pos L
    have MJ : M + 1 ≤ J := by
      by_contra lt
      have st := gStep g0 (gUp gB (show J ≤ M by omega)) (by linarith)
      change cellR (base x) (idx x) + bit M ≤ x + bit L at st
      linarith
    have Ylo : cellR (base x) (idx x) ≤ x + bit L - bit J := by
      have st := gStep (gUp g0 (show M ≤ J by omega)) gB (by linarith)
      change cellR (base x) (idx x) + bit J ≤ x + bit L at st
      linarith
    have bJL := bit_le JL
    have Yhi : x + bit L - bit J < cellR (base x) (idx x) + bit (M+1) := by linarith
    -- the same affine map on both points
    have lo' : Theorem6.edge (base x) (idx x) ≤ x := by rw [e0]; exact lo
    have hi' : x < Theorem6.edge (base x) (idx x + 1) := by rw [e1]; exact hi
    have Ylo' : Theorem6.edge (base x) (idx x) ≤ x + bit L - bit J := by rw [e0]; exact Ylo
    have Yhi' : x + bit L - bit J < Theorem6.edge (base x) (idx x + 1) := by rw [e1]; exact Yhi
    have ivx := Theorem6.iv_of_edges fa lo' hi'
    have ivY := Theorem6.iv_of_edges fa Ylo' Yhi'
    have Tx : T x = 2*x - 1 - (Theorem6.Z (base x) - bit M) := by
      rw [T_eq ivx, Theorem6.partner_eq, hM]
    have TY : T (x + bit L - bit J) = 2*(x + bit L - bit J) - 1 - (Theorem6.Z (base x) - bit M) := by
      rw [T_eq ivY, Theorem6.partner_eq, hM]
    obtain ⟨L', rfl⟩ : ∃ L', L = L'+1 := ⟨L-1, by omega⟩
    obtain ⟨J', rfl⟩ : ∃ J', J = J'+1 := ⟨J-1, by omega⟩
    have sL := bit_succ L'
    have sJ := bit_succ J'
    have TY' : T (x + bit (L'+1) - bit (J'+1)) = T x + bit L' - bit J' := by
      rw [TY, Tx]; linarith
    -- the next B is on grid J'
    have gx' : LeastGrid (T x) L' := by
      have := (interior_grid_step above inside gx).2
      simpa using this
    have gc : EnxLimit.Grid (Theorem6.Z (base x) - bit M) J' := by
      have : Theorem6.Z (base x) = base x + bit (hmax (base x)) := by
        unfold Theorem6.Z; rw [Splits.two_gap]
      rw [this]
      exact gUp (gSub (gAdd (Splits.gridF fa (by omega)) (gPow _ _ (by omega))) (gPow _ _ le_rfl))
        (by omega)
    have g2B : EnxLimit.Grid (2*(x + bit (L'+1))) J' := by
      obtain ⟨U, hU⟩ := gB
      exact ⟨U, by rw [hU, pow_succ]; field_simp⟩
    have gB' : EnxLimit.Grid (T x + bit L') J' := by
      have h := gSub (gSub g2B (gOne J')) gc
      have e : 2*(x + bit (L'+1)) - 1 - (Theorem6.Z (base x) - bit M) = T x + bit L' := by
        rw [Tx]; linarith
      rwa [e] at h
    obtain ⟨J'', hJ, dL, gz, tr, fus⟩ := ih gx' gB' (by omega)
    have idx_eq : L'+1-(d+1) = L'-d := by omega
    refine ⟨J'', by omega, by omega, by rw [idx_eq]; exact gz, ?_, ?_⟩
    · rw [idx_eq]
      refine .step (by linarith) ?_
      rw [TY']; exact tr
    · intro h
      rw [idx_eq] at h
      have hp : IsFusible (partner (base x) (Theorem6.S (base x)) (x + bit (L'+1) - bit (J'+1)) (idx x)) := by
        rw [← T_eq ivY, TY']; exact fus h
      exact Theorem6.inverse_window fa Ylo' Yhi' hp

/-- **ShiftedWalk, proved.** Y = B − b_J follows R's q strict charts (closed lower
end, upper equality included), reaches `S b + 1 − b_{J−q} = C(b, J−q−h(b)−1)` after q steps (index
0 without upper equality, a later edge of b with it), then s successor
departures reach `C(Z, ·)` at precision `J − q`; occupancy lifts back by inverse fusions. -/
theorem shiftedWalk_proved : Shifts.ShiftedWalk := by
  intro P v X V R Z b n l H p q k s i J f u pos gr bs depth kp gb jl Y vy
  show IsFusible (R + bit l - bit J) ∧
    ∃ i', CellTrace 2 (R + bit l - bit J) (q+s) (cellR Z i') ∧ q+(hmax Z+1+i') = J
  obtain ⟨fb, b1, pre⟩ := u.lag
  obtain ⟨J', hJ, ql, gq, tr, fus⟩ := shift_walk pre gr gb.1 jl.le
  have lq : l - q = hmax b + 1 + k := by omega
  rw [lq] at gq tr fus
  have top : cellR b k + bit (hmax b + 1 + k) = b + gapOf b + 1 := by
    rw [ReferenceBit.cell_value]; ring
  rw [top] at gq tr fus
  -- S b + 1 is on grid J', so J' ≥ h(b) + 1
  have hJ' : hmax b + 1 ≤ J' := by
    by_contra lt
    have g1 := gSub (gSub (gUp gq (show J' ≤ hmax b by omega)) (gOne _)) (Splits.gridF fb le_rfl)
    have e : b + gapOf b + 1 - 1 - b = 1 / 2 ^ (hmax b + 1) := by unfold gapOf; ring
    rw [e] at g1
    exact Splits.not_grid_half _ g1
  obtain ⟨i0, hi0⟩ : ∃ i0, J' = hmax b + 1 + i0 := ⟨J' - (hmax b + 1), by omega⟩
  have endpt : b + gapOf b + 1 - bit J' = cellR b i0 := by
    rw [ReferenceBit.cell_value, hi0]
  rw [endpt] at tr fus
  obtain ⟨A, hA, _⟩ := f.stage
  have fZ : IsFusible Z := hA ▸ A.2.1
  have hb : hmax b = hmax Z + s := by rw [bs]; exact (Shifts.iter_spec fZ s).2
  have w₂ := Shifts.walk_succ fZ s i0
  rw [← bs] at w₂
  have full := tr.append w₂
  have Z2 : (2:ℚ) ≤ cellR Z (i0+s) := by
    linarith [(ReferenceBit.cell_bounds Z (i0+s)).1, f.major]
  refine ⟨fus ?_, i0+s, PullBack.trace_floor full Z2, by omega⟩
  rw [← edge_cell]
  exact (Theorem6.edge_limit fb (by linarith) i0).1

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_shiftedwalk.shift_walk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_shiftedwalk.shiftedWalk_proved

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_shiftedwalk
