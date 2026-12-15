-- `CWUClock`: U's grid-l clock, the input `ColumnWalkCore.UClock`.
module

public import Fusible.ColumnWalkCore

@[expose] public section

/-! "U is exact omega above 2 with a positive terminal index over 1, so
h(U) = 2E+3−p_U, H = 2l+2−p_U and m_U = l−p_U = σ−2."

For any ceiling core of U = X + b_l on grid l (its stage is 1 by `ColumnWalkCore.exact_one`),
the strict lag runs from U to the cell over 1 with index i. Along that path every point is
exact omega above 2 (`exact_omega_reference`), each strict step lowers the height by one
(IH at P) and the least grid by one (`interior_grid_step`), and the terminal cell is a
bottom over 1 above 2, so its index is positive and its height is 2d+3 (`edge_one_height`).
Hence h(U) + p_U = 2E+3, and with the price H+1 = h(U)+2(l−E) of `Integration.Local`,
H − l = l − p_U + 2 = m_U + 2. Nothing of the imported modules is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.CWUClock
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
noncomputable section

/-- **Height along a strict path to the cell over 1.** From an exact-omega point x with
2 < x < P and least grid k, a strict path of length p to `cellR 1 i` has i > 0 and
h(x) + p = 2k + 3 (the per-step part is the induction of
`ExactOmegaHeight`'s tail height, here along the given path). -/
theorem lag_height {P : ℚ} (ih : IH P) {x z : ℚ} {p : ℕ} (w : InteriorPrefix x p z) :
    ∀ {i k : ℕ}, z = cellR 1 i → 2 < x → x < P → ExactOmega x → LeastGrid x k →
      0 < i ∧ (hmax x : ℤ) + p = 2 * k + 3 := by
  induction w with
  | nil x =>
    intro i k hz x2 xP _ gk
    subst hz
    have e0 : cellR (1:ℚ) 0 = 1 + 1 := Theorem6.edge_zero 1
    have ip : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; rw [e0] at x2; norm_num at x2
      · exact h
    have h : hmax (cellR (1:ℚ) i) = 2 * k + 3 := edge_one_height ih ip xP gk
    refine ⟨ip, ?_⟩
    rw [h]; push_cast; ring
  | @step x d z above inside tail rec =>
    intro i k hz x2 xP rx gk
    have bot : ¬ Theorem6.Bottom x := fun b => inside (bottom_iff.mpr b)
    obtain ⟨fv, v1, lo, hi⟩ := strict_canonical_edges x2.le bot
    have iv := Theorem6.iv_of_edges fv lo.le hi
    obtain ⟨rr, r2⟩ := exact_omega_reference ih fv v1 lo hi xP.le rx
    have step := interior_grid_step above inside gk
    have tx : T x = ref x (base x) (idx x) := T_eq iv
    have rlt : ref x (base x) (idx x) < x := (descent_value iv).2.2.2.2
    have head : hmax x = hmax (ref x (base x) (idx x)) + 1 :=
      (ih x (rx.1 0).fusible xP _ _ _ iv).2
    obtain ⟨ip, hr⟩ := rec hz (by rw [tx]; exact r2) (by rw [tx]; exact rlt.trans xP)
      (by rw [tx]; exact rr) step.2
    rw [tx] at hr
    have k0 := step.1
    refine ⟨ip, ?_⟩
    push_cast
    omega

/-- **U's clock.** For every ceiling core of U = X + b_l on grid l: its stage
is 1, its terminal index is positive, and H − l = m_U + 2, i.e. m_U = l − p_U = σ − 2
(the equality). -/
theorem clock_eq {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    (c : S3Core.CeilingCore P v (X + bit l) l) :
    c.stage = 1 ∧ 0 < c.i ∧ H - l = S3Core.clock l c.p c.i + 2 := by
  have st : c.stage = 1 := (c.exact_stage omegaBaseOne).mp (ColumnWalkCore.exact_one data)
  have lag : StrictLag (X + bit l) c.p 1 c.i := by
    have h := c.lag; rw [st] at h; exact h
  obtain ⟨E, gE⟩ := least_exists (data.exactU.1 0)
  have hx : v + 2 * gapOf v ≤ X := data.highX
  have u2 : 2 < X + bit l := by
    linarith [data.band, gapOf_pos v, bit_pos l]
  obtain ⟨ip, hh⟩ := lag_height data.ih lag.2.2 rfl u2 data.belowU data.exactU gE
  have pr := data.price E gE
  have El : E ≤ l := le_of_not_gt fun lt => gE.2 l lt (gAdd data.gridX (gPow l l le_rfl))
  have pE := (lag_grid lag gE).1
  refine ⟨st, ip, ?_⟩
  unfold S3Core.clock
  rw [if_pos ip]
  omega

/-- `ColumnWalkCore.UClock`, proved. -/
theorem uclock : ColumnWalkCore.UClock := by
  intro P v X V r n D l H data c
  exact (clock_eq data c).2.2.le

/-- `ColumnWalkCore.columnWalk_steps` with U's clock supplied. -/
theorem columnWalk_steps (start : ColumnWalkCore.Start) (refOne : ColumnWalkCore.RefOne)
    (single : ColumnWalkCore.Single) (double : ColumnWalkCore.Double)
    (top : ColumnWalkCore.CarryTop) : WalkAdapter.ColumnWalk :=
  ColumnWalkCore.columnWalk_steps start refOne single double top uclock

/-- `ColumnWalkCore.walk_steps` with U's clock supplied. -/
theorem walk_steps (start : ColumnWalkCore.Start) (refOne : ColumnWalkCore.RefOne)
    (single : ColumnWalkCore.Single) (double : ColumnWalkCore.Double)
    (top : ColumnWalkCore.CarryTop) : Integration.Walk :=
  ColumnWalkCore.walk_steps start refOne single double top uclock

end
end FusibleNumber.TheoremC.HeightBridge.EB.CWUClock

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWUClock.lag_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWUClock.clock_eq
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWUClock.uclock
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWUClock.columnWalk_steps
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWUClock.walk_steps
