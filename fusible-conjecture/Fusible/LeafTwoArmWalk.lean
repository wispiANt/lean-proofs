module

public import Fusible.LeafFixedTrace
public import Fusible.LeafJointThreeShifts
public import Fusible.WalkApi

@[expose] public section

/-! # `LeafTwoArmWalk` · one walk mechanism for FixedWalk and RunRemoval

Both open walks (`Leaf_fixedtrace.FixedWalk`, and
`Leaf_jointthreeshifts.RunRemoval`) go from a pure cell over one base to a
pure cell over a lower base. The mechanism is the same in both: "fixed lag resolves the
first shift and the ensuing run". One shift is the erasure of one binary unit `b_c` (any grid
column at a limit, the last digit at a successor), and one run is a sequence of column moves.

`Chain y p z q d` records such a descent as pure arithmetic on bases (no `T`, no cells): from
base `y` read at precision at least `p`, through segments "erase `b_c`, then run `u` column
moves", to base `z` read at precision at least `q`, in at least `d` steps.
`chain_walk` (the shared lemma, proved) turns every chain into the actual canonical trace with
floor 2. `fixedWalk` and `runRemoval` derive the two open walks from it; what remains open in
each is only the arithmetic decomposition of the shift into a chain (`FixedChain`,
`RemovalChain`). Nothing is restated: cells are `cellR`, traces are `CellTrace`, runs are
`Splits.sj`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_twoarmwalk
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0 baseOf)
open CWDouble (Mid Cond)
open Leaf_limitcell2 (XLowered)
open Leaf_jointtrace (Runs Setup Smaller Larger)
noncomputable section

/-! ## The shared walk mechanism -/

/-- A run only rises: `z ≤ sj z u`. -/
theorem sj_ge (z : ℚ) (u : ℕ) : z ≤ Splits.sj z u := by
  unfold Splits.sj
  have h1 : (2:ℚ) / 2 ^ u ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have h2 : (0:ℚ) < 2 ^ (hmax z + 1) := by positivity
  have : (0:ℚ) ≤ (2 - 2 / 2 ^ u) / 2 ^ (hmax z + 1) := div_nonneg (by linarith) h2.le
  linarith

/-- A pure cell lies at least one above its base. -/
theorem cell_ge (b : ℚ) (n : ℕ) : b + 1 ≤ cellR b n := by
  have := div_le_self (gapOf_pos b).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^n)
  unfold cellR
  linarith

/-- **Column run with floor 2.** From the cell over `sj z u` at index n, u column
moves reach the cell over z at index n+u; precision is unchanged (`Leaf_walkapi.column_run`). -/
theorem run_trace {z : ℚ} (fz : IsFusible z) (one : 1 ≤ z) :
    ∀ (u n : ℕ), CellTrace 2 (cellR (Splits.sj z u) n) u (cellR z (n+u))
  | 0, n => by rw [RunWords.sj_zero, Nat.add_zero]; exact .nil _
  | u+1, n => by
    have fu := (Splits.sj_fus fz u).1
    have e : T (cellR (Splits.sj z (u+1)) n) = cellR (Splits.sj z u) (n+1) := by
      rw [RunWords.sj_succ fz u]; exact Distance.cell_succ_step fu n
    refine .step ?_ ?_
    · have := cell_ge (Splits.sj z (u+1)) n
      have := sj_ge z (u+1)
      linarith
    · rw [e, show n + (u+1) = (n+1) + u by omega]
      exact run_trace fz one u (n+1)

/-- **Chain (arithmetic only).** A descent from base `y` at precision at least `p` to base `z` at
precision at least `q` in at least `d` steps. A segment erases `b_c` from y (c on y's grid and at
most the precision; at a successor c is the last digit), lands on `sj z u`, and runs u column
moves to z. The landing precision is `hmax (y − b_c) + 1 + (p − c) = hmax z + u + 1 + (p − c)`
(`counted_cell_erasure`), and the run keeps it. -/
inductive Chain : ℚ → ℕ → ℚ → ℕ → ℕ → Prop
  | nil (y : ℚ) (p : ℕ) : Chain y p y p 0
  | seg {y z w : ℚ} {p q d c u : ℕ} (fy : IsFusible y) (y0 : 0 < y) (grid : EnxLimit.Grid y c)
      (cp : c ≤ p) (choice : IsSucc y → ∀ j < c, ¬ EnxLimit.Grid y j)
      (fz : IsFusible z) (one : 1 ≤ z) (shape : y - bit c = Splits.sj z u)
      (tail : Chain z (hmax z + u + 1 + (p - c)) w q d) :
      Chain y p w q (d + 1 + u)

/-- **The shared walk lemma.** Every chain is walked by the canonical map: from the cell over y
at any index with precision at least p, a `CellTrace 2` reaches a cell over z with precision at
least q, in at least d steps. Each segment is `counted_cell_erasure` followed by `run_trace`. -/
theorem chain_walk {y z : ℚ} {p q d : ℕ} (ch : Chain y p z q d) :
    ∀ n, p ≤ hmax y + 1 + n →
      ∃ d' n', CellTrace 2 (cellR y n) d' (cellR z n') ∧ d ≤ d' ∧ q ≤ hmax z + 1 + n' := by
  induction ch with
  | nil y p => intro n hp; exact ⟨0, n, .nil _, le_rfl, hp⟩
  | @seg y z w p q d c u fy y0 grid cp choice fz one shape tail ih =>
    intro n hp
    obtain ⟨d1, m, -, t1, d1p, hm, -⟩ := counted_cell_erasure fy y0 n c grid (by omega) choice
    rw [shape] at t1
    have t1' : CellTrace 2 (cellR y n) d1 (cellR (Splits.sj z u) m) :=
      t1.lower (by linarith [sj_ge z u])
    have t2 := run_trace fz one u m
    obtain ⟨d3, n3, t3, dd, qq⟩ := ih (m + u) (by omega)
    exact ⟨d1 + u + d3, n3, (t1'.append t2).append t3, by omega, qq⟩

/-- **One shift and its run.** The single-segment chain: erase `b_c` from Y, then
run I column moves to Y'. If c ≤ hmax Y' the final precision `hmax Y' + I + 1 + (p − c)` is at
least `p + 1 + I`. -/
theorem one_segment {Y Y' : ℚ} {p c I : ℕ} (fY : IsFusible Y) (grid : EnxLimit.Grid Y c)
    (cp : c ≤ p) (choice : IsSucc Y → ∀ j < c, ¬ EnxLimit.Grid Y j)
    (fY' : IsFusible Y') (one : 1 ≤ Y') (shape : Y - bit c = Splits.sj Y' I) :
    Chain Y p Y' (hmax Y' + I + 1 + (p - c)) (1 + I) := by
  have Y0 : 0 < Y := by linarith [sj_ge Y' I, bit_pos c]
  have h := Chain.seg fY Y0 grid cp choice fY' one shape (Chain.nil _ _)
  rwa [Nat.zero_add] at h

/-! ## FixedWalk -/

/-- **Named input `FixedChain`.** Same binders as
`Leaf_fixedtrace.FixedWalk`. The fixed-lag shift Y → Y' decomposes into erase-then-run segments
from Y at precision K, with final precision at least K+1+I and at least one step. With one
segment this is: Y − b_c = S^I Y' with c ≤ min(K, hmax Y') on Y's grid (`one_segment`); "fixed
lag resolves the first shift and the ensuing run". Pure arithmetic on the projections. -/
def FixedChain : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  ∀ {Y : ℚ} {kk : ℕ}, R = cellR Y kk → (m.cA.core + m.N) / 2 = Y → m.K = hmax Y + 1 + kk →
    m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∀ {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1), XLowered m m1 →
    m1.s = m.s → (m1.flip = m.flip ∨ m.s = 0) →
  ∃ (q d : ℕ), Chain Y m.K ((m1.cA.core + m1.N) / 2) q d ∧ m.K + 1 + m1.jx ≤ q ∧ 1 ≤ d

/-- **`Leaf_fixedtrace.FixedWalk`, PROVED UNDER `FixedChain`**, through `chain_walk`. -/
theorem fixedWalk (fc : FixedChain) : Leaf_fixedtrace.FixedWalk := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond R1 m1
    low hs hfl
  obtain ⟨q, d, ch, hq, hd⟩ := fc data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hs hfl
  obtain ⟨d', n', t, dd, qq⟩ := chain_walk ch kk (by omega)
  subst hR
  exact ⟨d', n', t, by omega, by omega⟩

/-- `Leaf_limitcell2.FixedTrace` under `FixedChain` (the run clause is `Leaf_fixedtrace`'s). -/
theorem fixedTrace (fc : FixedChain) : Leaf_limitcell2.FixedTrace :=
  Leaf_fixedtrace.fixedTrace (fixedWalk fc)

/-! ## RunRemoval -/

/-- **Named input `RemovalChain`.** Same binders as
`Leaf_jointthreeshifts.RunRemoval`. From the landing base `Y − b_K` at its own precision, both
runs are removed by erase-then-run segments down to the new projection, with RunRemoval's counts
on the chain's precision q and step count dR. Pure arithmetic on the projections. -/
def RemovalChain : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1)),
    Setup data st fr → ¬ Smaller st fr → ¬ Larger st fr →
    ∃ (I J q dR : ℕ), Runs st fr I J ∧
      Chain (Y - bit st.K) (hmax (Y - bit st.K) + 1) fr.Y q dR ∧
      (st.mA = st.K → st.s + st.mB = st.K → st.K + 2 + max I J ≤ q ∧ I + J ≤ dR) ∧
      (st.mA = st.K + 1 → st.K + 2 + max (I - 1) J ≤ q ∧ (I - 1) + J ≤ dR) ∧
      (st.s + st.mB = st.K + 1 → st.K + 2 + max (J - 1) I ≤ q ∧ I + (J - 1) ≤ dR)

/-- **`Leaf_jointthreeshifts.RunRemoval`, PROVED UNDER `RemovalChain`**, through `chain_walk`
from the landing cell `cellR (Y − b_K) 0`. -/
theorem runRemoval (rc : RemovalChain) : Leaf_jointthreeshifts.RunRemoval := by
  intro P v X V r n D l H k data Y kk st fr S n1 n2
  obtain ⟨I, J, q, dR, runs, ch, c1, c2, c3⟩ := rc data st fr S n1 n2
  obtain ⟨d', n', t, dd, qq⟩ := chain_walk ch 0 (by omega)
  refine ⟨I, J, d', n', runs, t, ?_, ?_, ?_⟩
  · intro a b; obtain ⟨h1, h2⟩ := c1 a b; exact ⟨by omega, by omega⟩
  · intro a; obtain ⟨h1, h2⟩ := c2 a; exact ⟨by omega, by omega⟩
  · intro a; obtain ⟨h1, h2⟩ := c3 a; exact ⟨by omega, by omega⟩

/-- `Leaf_jointtrace.ThreeShifts` under `RectLag` and `RemovalChain`. -/
theorem threeShifts (rl : Leaf_jointthreeshifts.RectLag) (rc : RemovalChain) :
    Leaf_jointtrace.ThreeShifts :=
  Leaf_jointthreeshifts.threeShifts rl (runRemoval rc)

#print axioms sj_ge
#print axioms cell_ge
#print axioms run_trace
#print axioms chain_walk
#print axioms one_segment
#print axioms fixedWalk
#print axioms fixedTrace
#print axioms runRemoval
#print axioms threeShifts

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_twoarmwalk
