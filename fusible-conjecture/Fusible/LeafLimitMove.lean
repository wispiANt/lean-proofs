-- `LeafLimitMove`: the leaves SuccStage and LimitMove
-- of `ColumnWalk2`, and HeadLimit as a corollary.
module

public import Fusible.ColumnWalk2

@[expose] public section

/-! Two reductions, both proved here.

* **The limit move does not read its start.** `LimitMoveAt` is `CWSingle.LimitMove` for every
  walk start R. It follows from `LimitMoveCell`, the same move for a state whose start is its own
  visited cell (`d₀ = 0`): the new visit is reached from the old cell (continues
  the walk forward from the visit, through transports), and the trace from any start
  R to the old cell is prepended (`CellTrace.append`). Both `CWSingle.LimitMove`
  (R = refAt (k+1)) and `ColumnWalk2.HeadLimit` (R = cellR v q, d₀ = 0) are corollaries.
* **The successor stage is a strict-lag fact.** `CWSingle.SuccStage` follows from `SuccLag`:
  the lowered roof `A − b_{k+1}` has a strict lag to the predecessor stage `S^{j−1} a` with
  clock (effective column) not above the old one ("A move gives in
  a+[i>0] strict steps z+1−b_{C_j+1}. A successor stage drops to its predecessor at unchanged
  effective column"). The ceiling core of the lowered roof comes from `CWStart.frame_exists`
  at k+1; `lag_unique` and `core_unique` identify its stage, core and run length. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limitmove
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore
noncomputable section

/-! ## The limit move at any start -/

/-- **`CWSingle.LimitMove` at an arbitrary walk start R**. -/
def LimitMoveAt : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l → ∀ {x y : ℚ},
  ((x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H)) →
  roof x (k+1) + bit (k+1) = roof x k → roof y (k+1) = roof y k →
  (∀ {A : ℚ} (c : S3Core.CeilingCore P v A k), A = roof x k → c.j = 0) →
  ∀ {R : ℚ} (st : State P v X V H k R), st.Real → st.Level 1 →
  ∃ st' : State P v X V H (k+1) R, st'.Real ∧ st'.Level 1 ∧ st.τ + 1 ≤ st'.τ

/-- **The limit move from the visited cell**, the one remaining input of the
limit side: `LimitMoveAt` for a state whose walk start is its own visited cell
`cellR Y kk` (`K = h(Y)+1+kk`) at time `d₀ = 0`. -/
def LimitMoveCell : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l → ∀ {x y : ℚ},
  ((x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H)) →
  roof x (k+1) + bit (k+1) = roof x k → roof y (k+1) = roof y k →
  (∀ {A : ℚ} (c : S3Core.CeilingCore P v A k), A = roof x k → c.j = 0) →
  ∀ {R : ℚ} (st : State P v X V H k R), st.d0 = 0 →
  (∃ kk : ℕ, R = cellR st.Y kk ∧ st.K = hmax st.Y + 1 + kk) → st.Level 1 →
  ∃ st' : State P v X V H (k+1) R, st'.Real ∧ st'.Level 1 ∧ st.τ + 1 ≤ st'.τ

/-- **The start is not read:** the move from the visited cell gives the move from any start. -/
theorem limitMoveAt (cell : LimitMoveCell) : LimitMoveAt := by
  intro P v X V r n D l H k data hk kl x y xy hx hy lim R st re lv
  obtain ⟨d, kk, t, hK, hd⟩ := st.visit.real re
  let st0 : State P v X V H k (cellR st.Y kk) :=
    { st with
      d0 := 0
      visit := ⟨cellR st.Y kk, 0, 0, 0, kk, .nil _, .nil _, hK, by simp, Or.inl rfl⟩ }
  obtain ⟨st1, re1, lv1, g1⟩ := cell data hk kl xy hx hy lim st0 rfl ⟨kk, rfl, hK⟩ lv
  obtain ⟨d', kk', t', hK', hd'⟩ := st1.visit.real re1
  let st' : State P v X V H (k+1) R :=
    { st1 with
      d0 := ((d + d' : ℕ) : ℤ)
      visit := ⟨R, 0, d + d', 0, kk', .nil _, t.append t', hK', by simp, Or.inl rfl⟩ }
  refine ⟨st', ?_, lv1, ?_⟩
  · show (0 : ℤ) ≤ ((d + d' : ℕ) : ℤ)
    positivity
  · have e0 : st0.τ = st.τ - d := by
      show (0 : ℤ) + st.K - k - st.cA.j - st.cB.j = st.d0 + st.K - k - st.cA.j - st.cB.j - d
      rw [hd]; ring
    have e1 : st'.τ = st1.τ + d := by
      show ((d + d' : ℕ) : ℤ) + st1.K - ((k+1 : ℕ) : ℤ) - st1.cA.j - st1.cB.j =
        st1.d0 + st1.K - ((k+1 : ℕ) : ℤ) - st1.cA.j - st1.cB.j + d
      rw [hd']; push_cast; ring
    rw [e1]
    have : st0.τ + 1 ≤ st1.τ := g1
    linarith

/-- The converse: `LimitMoveCell` is `LimitMoveAt` at the cell starts, so it asks nothing more. -/
theorem limitMoveCell_of (h : LimitMoveAt) : LimitMoveCell := by
  intro P v X V r n D l H k data hk kl x y xy hx hy lim R st hd _ lv
  exact h data hk kl xy hx hy lim st (show (0 : ℤ) ≤ st.d0 by rw [hd]) lv

/-- **`CWSingle.LimitMove`** (start `refAt v r n (k+1)`), from `LimitMoveAt`. -/
theorem limitMove_of (h : LimitMoveAt) : CWSingle.LimitMove := by
  intro P v X V r n D l H k data hk kl x y xy hx hy lim R _ st re lv
  exact h data hk kl xy hx hy lim st re lv

/-- **`ColumnWalk2.HeadLimit`** (start `cellR v q`, time 0, columns k₀ ≤ k ≤ M), from
`LimitMoveAt`. -/
theorem headLimit_of (h : LimitMoveAt) : ColumnWalk2.HeadLimit := by
  intro P v X V r n D l H k q data hk _ kl x y xy hx hy lim st _ hd lv
  exact h data hk kl xy hx hy lim st (show (0 : ℤ) ≤ st.d0 by rw [hd]) lv

theorem limitMove (cell : LimitMoveCell) : CWSingle.LimitMove := limitMove_of (limitMoveAt cell)

theorem headLimit (cell : LimitMoveCell) : ColumnWalk2.HeadLimit :=
  headLimit_of (limitMoveAt cell)

/-! ## The successor stage -/

/-- **The successor lag.** When roof x lowers by one tick between
columns k and k+1 and the stage `S^j a` of its ceiling core is a successor (j > 0), the lowered
roof `A − b_{k+1}` has a strict lag to a cell on the predecessor stage `S^{j−1} a`, with clock
on grid k+1 at most the old clock on grid k (the argument: p+[i>0] strict steps to a positive edge,
so equality). -/
def SuccLag : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l → ∀ {x : ℚ}, (x = V - bit H ∨ x = X + bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {A : ℚ} (c : S3Core.CeilingCore P v A k), A = roof x k → 0 < c.j →
  ∃ p' i' : ℕ, StrictLag (A - bit (k+1)) p' (Splits.sj c.core (c.j - 1)) i' ∧
    S3Core.clock (k+1) p' i' ≤ S3Core.clock k c.p c.i

/-- **`CWSingle.SuccStage`, from `SuccLag`.** -/
theorem succStage_of (h : SuccLag) : CWSingle.SuccStage := by
  intro P v X V r n D l H k data hk kl x xarm hx A c hA hj
  obtain ⟨p', i', lag', hm⟩ := h data hk kl xarm hx c hA hj
  obtain ⟨fr⟩ := CWStart.frame_exists data (k := k+1) (hk.trans (Nat.le_succ k)) kl
  have pick : ∃ (A' : ℚ) (_ : S3Core.CeilingCore P v A' (k+1)), A' = roof x (k+1) := by
    rcases xarm with rfl | rfl <;> rcases fr.sides with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨_, fr.cA, a⟩
    · exact ⟨_, fr.cB, b⟩
    · exact ⟨_, fr.cB, b⟩
    · exact ⟨_, fr.cA, a⟩
  obtain ⟨A', c', hA'⟩ := pick
  have e : A' = A - bit (k+1) := by rw [hA', hA]; linarith
  subst e
  obtain ⟨hp, hs, hi⟩ := StrictCharts.lag_unique c'.lag lag'
  obtain ⟨hc, hjj⟩ := S3Core.core_unique c'.limit c.limit (c'.run.trans hs)
  refine ⟨c', hc, by omega, ?_⟩
  rw [hp, hi]
  exact hm

/-! ## Plugged into `ColumnWalk2` -/

/-- `ColumnWalk2.walk_leaves` with SuccStage, LimitMove and HeadLimit replaced by `SuccLag`
and `LimitMoveCell`. -/
theorem walk_leaves2 (iw : CWStart.InitialWalk) (sl : SuccLag) (cell : LimitMoveCell)
    (one : CWDouble.OneMove) (joint : CWDouble.JointMove) (hd : CWCarryTop.HeadDouble)
    (atL : ColumnWalk2.HeadAtL) : Integration.Walk :=
  ColumnWalk2.walk_leaves iw (succStage_of sl) (limitMove cell) one joint (headLimit cell) hd atL

theorem columnWalk_leaves2 (iw : CWStart.InitialWalk) (sl : SuccLag) (cell : LimitMoveCell)
    (one : CWDouble.OneMove) (joint : CWDouble.JointMove) (hd : CWCarryTop.HeadDouble)
    (atL : ColumnWalk2.HeadAtL) : WalkAdapter.ColumnWalk :=
  ColumnWalk2.columnWalk_leaves iw (succStage_of sl) (limitMove cell) one joint (headLimit cell)
    hd atL

#print axioms limitMoveAt
#print axioms limitMoveCell_of
#print axioms limitMove_of
#print axioms headLimit_of
#print axioms limitMove
#print axioms headLimit
#print axioms succStage_of
#print axioms walk_leaves2
#print axioms columnWalk_leaves2

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limitmove
