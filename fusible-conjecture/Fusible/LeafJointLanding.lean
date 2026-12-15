-- `LeafJointLanding`: the leaf `Leaf_jointmove.JointLanding`.
module

public import Fusible.LeafJointMove
public import Fusible.LeafSucc

@[expose] public section

/-! **The joint landing.** In the joint case both roofs drop a tick between columns k and k+1 and
both stages are limits (`j_A = j_B = 0`). This module proves the part of the move that
does not depend on the three-case trace argument:

* `limitLag` ("A limit stage goes to the translate on α − b_{m_A}"; "1 cannot move"):
  the lowered roof `A − b_{k+1}` has a strict lag to the translate of `α − b_{m_A}`, with clock
  `m_A + 1` on grid k+1. So the ceiling core of the lowered roof has stage `α − b_{m_A}`, index 0 and
  clock `m_A + 1` (the delayed increment), and `α > 1`.
* `jointLanding`: `Leaf_jointmove.JointLanding` from the narrowed input `JointTrace`. The new state
  at k+1 is built from the frame at k+1 (`CWStart.frame_exists`: both lowered ceiling cores and
  their projection (10)); `limitLag` identifies both new stages and clocks with the old ones, in
  either order of the new frame ("Order anew after changes"). What is left, `JointTrace`, is
  only the trace from the visited cell to the new projection with its precision and step count
  (the smaller reset first, the larger reset to the pair, or the three shifts with
  the rank-two landing).

Nothing is restated: `State`, `Frame`, `CeilingCore` and `JointLanding` are imported. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_jointlanding
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0)
open Leaf_limitmove (carry cell_zero cell_low cell_edge gap_bit bit_two)
noncomputable section

/-! ## A limit stage moves to the translate below it -/

/-- A point above 1 on grid m is at least `1 + b_m`. -/
theorem grid_above_one {a : ℚ} {m : ℕ} (g : EnxLimit.Grid a m) (h : 1 < a) : 1 + bit m ≤ a := by
  obtain ⟨U, hU⟩ := ColumnWalkCore.grid_int g
  have p : (0:ℚ) < 2 ^ m := by positivity
  have e2 : (((2:ℤ)^m : ℤ) : ℚ) = (2:ℚ)^m := by push_cast; ring
  have lt : (((2:ℤ)^m : ℤ) : ℚ) < U := by
    rw [e2, ← hU]; have := mul_lt_mul_of_pos_right h p; rwa [one_mul] at this
  have le' : (2:ℤ)^m + 1 ≤ U := by exact_mod_cast lt
  have le : (2:ℚ)^m + 1 ≤ U := by rw [← e2]; exact_mod_cast le'
  have h1 : (1 + 1/(2:ℚ)^m) * 2^m = 2^m + 1 := by field_simp
  rw [ColumnWalkCore.bit_eq]
  exact le_of_mul_le_mul_right (by rw [h1, hU]; exact le) p

/-- **The limit lag.** A ceiling core of the roof A on grid k whose stage `α` is a
limit (`j = 0`, so `α = a`), with clock `m = m_A`. If A drops by one tick `b_{k+1}`, then every
ceiling core of `A − b_{k+1}` on grid k+1 has stage `α − b_m`, index 0 and clock `m + 1`, and
`α > 1` ("Thus 1 cannot move, by infinitude of the new roof"). The half tick is carried through the
p strict steps (`carry`); at `i = 0` it lands at `α + 1 − b_m`, at `i > 0` one more
step through window `i−1` of α lands there. That point is the translate of `α − b_m`, which is
fusible by ENX Lemma 2.15 (`limit_sub_grid`) since α lies on grid m (`depth`). -/
theorem limitLag {P v v' A : ℚ} {k : ℕ} (gA : EnxLimit.Grid A k) (c : S3Core.CeilingCore P v A k)
    (hj : c.j = 0) (c' : S3Core.CeilingCore P v' (A - bit (k+1)) (k+1)) :
    1 < c.stage ∧ c'.stage = c.stage - bit (S3Core.clock k c.p c.i) ∧ c'.i = 0 ∧
      S3Core.clock (k+1) c'.p c'.i = S3Core.clock k c.p c.i + 1 := by
  have hst : c.stage = c.core := by rw [← c.run, hj]; simp [Splits.sj]
  have lim : Limit c.stage := hst ▸ c.limit
  have fz : IsFusible c.stage := c.lag.1
  have z1 : 1 ≤ c.stage := c.lag.2.1
  set m := S3Core.clock k c.p c.i with hm
  -- α lies on grid m (its least grid is below the clock)
  obtain ⟨e, le⟩ := StrictCharts.least_exists fz
  have gz : EnxLimit.Grid c.stage m := gUp le.1 (c.depth e le).le
  obtain ⟨hpk, gC, w'⟩ := carry c.lag.2.2 gA
  -- the lowered roof reaches `α + 1 − b_m` through `p''` interior steps, with new clock m+1
  obtain ⟨p'', w'', hc⟩ : ∃ p'' : ℕ, InteriorPrefix (A - bit (k+1)) p'' (c.stage + 1 - bit m) ∧
      S3Core.clock (k+1) p'' 0 = m + 1 := by
    rcases Nat.eq_zero_or_pos c.i with hi0 | hi0
    · have em : m = k + 1 - c.p := by
        rw [hm]; unfold S3Core.clock; rw [if_neg (by omega)]; omega
      refine ⟨c.p, ?_, ?_⟩
      · rw [hi0, cell_zero] at w'; rw [em]; exact w'
      · unfold S3Core.clock; rw [if_neg (by omega)]; omega
    · have em : m = k - c.p := by
        rw [hm]; unfold S3Core.clock; rw [if_pos hi0]; omega
      obtain ⟨i0, hi⟩ : ∃ i0, c.i = i0 + 1 := ⟨c.i - 1, by omega⟩
      -- the cell C(α,i) is on grid k−p, so its index is resolved there
      have hz1 : hmax c.stage + 1 + c.i ≤ k - c.p := by
        have d := StrictCharts.positive_depth fz i0
        rw [← hi] at d
        exact le_of_not_gt (fun lt => d.2 _ lt gC)
      have hb : bit (k+1-c.p) ≤ bit (hmax c.stage + 1 + c.i + 1) := Theorem6.bit_le (by omega)
      have w₂ := bit_two (hmax c.stage + 1 + c.i)
      have w₁ := bit_two (hmax c.stage + 1 + i0)
      have bp := bit_pos (hmax c.stage + 1 + c.i + 1)
      set q1 := cellR c.stage c.i - bit (k+1-c.p) with hq1
      have cz := cell_low c.stage c.i
      have cz0 := cell_low c.stage i0
      rw [hi] at cz w₂ hb bp
      have lo : Theorem6.edge c.stage i0 < q1 := by
        rw [← cell_edge, hq1, hi, ← cz, ← cz0]
        rw [show hmax c.stage + 1 + (i0+1) = hmax c.stage + 1 + i0 + 1 by ring] at w₂ hb ⊢
        linarith [bit_pos (hmax c.stage + 1 + i0 + 1 + 1)]
      have up : q1 < Theorem6.edge c.stage (i0+1) := by
        rw [← cell_edge, hq1, hi]; linarith [bit_pos (k+1-c.p)]
      have q2 : 2 ≤ q1 := by
        have := CWStart.cell_ge c.stage i0
        rw [cell_edge] at this
        linarith
      have nb : ¬ Bottom q1 := by
        intro bot
        obtain ⟨w, n', fw, e⟩ := bottom_iff.mp bot
        have l1 := window_labels fz lo.le up
        have l2 := window_labels fw e.ge (e ▸ Theorem6.edge_strict w (Nat.lt_succ_self n'))
        have hw : w = c.stage := l2.1.symm.trans l1.1
        have hn : n' = i0 := l2.2.symm.trans l1.2
        rw [e, hw, hn] at lo
        exact lt_irrefl _ lo
      have e3 : bit (k - c.p) = bit (k + 1 - c.p) * 2 := by
        rw [show k + 1 - c.p = (k - c.p) + 1 by omega, bit_two]
      have E1 : (2:ℚ) ^ (hmax c.stage + 1 + (i0 + 1)) =
          2 ^ (hmax c.stage + 1) * 2 ^ i0 * 2 := by
        rw [show hmax c.stage + 1 + (i0 + 1) = (hmax c.stage + 1 + i0) + 1 by ring,
          pow_succ (2:ℚ) (hmax c.stage + 1 + i0), pow_add (2:ℚ) (hmax c.stage + 1) i0]
      have Tq : T q1 = c.stage + 1 - bit (k - c.p) := by
        rw [T_eq (Theorem6.iv_of_edges fz lo.le up), e3, hq1, hi, ← cz]
        unfold partner
        simp only [ColumnWalkCore.bit_eq, Theorem6.S, gapOf]
        rw [E1]
        field_simp
        ring
      refine ⟨c.p + 1, ?_, ?_⟩
      · rw [em]
        exact StrictCharts.append w' (.step q2 nb (Tq ▸ .nil _))
      · unfold S3Core.clock; rw [if_neg (by omega)]; omega
  -- compare with the lag of the new ceiling core: the landing is a stop, so it is the same
  have fresh := c'.lag
  have ge2 : 2 ≤ cellR c'.stage c'.i := by
    have := CWStart.cell_ge c'.stage c'.i; linarith [fresh.2.1]
  have a1 : 1 < c.stage := by
    rcases z1.lt_or_eq with h | h
    · exact h
    · exfalso
      have stop : c.stage + 1 - bit m < 2 ∨ Bottom (c.stage + 1 - bit m) :=
        Or.inl (by rw [← h]; linarith [bit_pos m])
      obtain ⟨-, eq⟩ := stop_unique w'' fresh.2.2 stop (.inr (cell_bottom fresh.1 c'.i))
      have := bit_pos m
      linarith
  have one : 1 ≤ c.stage - bit m := by have := grid_above_one gz a1; linarith
  have fsub : IsFusible (c.stage - bit m) := EnxLimit.limit_sub_grid lim.1 lim.2.1 lim.2.2 gz
  have lag : StrictLag (A - bit (k+1)) p'' (c.stage - bit m) 0 := by
    refine ⟨fsub, one, ?_⟩
    rw [cell_zero, show c.stage - bit m + 1 = c.stage + 1 - bit m by ring]
    exact w''
  obtain ⟨hp, hs, hi⟩ := lag_unique fresh lag
  refine ⟨a1, hs, hi, ?_⟩
  rw [hp, hi]; exact hc

/-! ## The joint landing from the trace -/

/-- A new ceiling core `c'` (grid k+1) of a lowered limit roof, read against the old core `c`
(grid k): stage `α − b_{m}` at index 0 and clock `m + 1`, with `α > 1` (`limitLag`). -/
def Lowered {P v A A' : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k)
    (c' : S3Core.CeilingCore P v A' (k+1)) : Prop :=
  1 < c.stage ∧ c'.stage = c.stage - bit (S3Core.clock k c.p c.i) ∧ c'.i = 0 ∧
    S3Core.clock (k+1) c'.p c'.i = S3Core.clock k c.p c.i + 1

/-- **Named input: the joint trace.** The joint case seen from the visited
cell (as in `JointLanding`), and the frame `fr` at column k+1: the ceiling cores of both lowered
roofs, in the new order, and their projection `Y' = fr.Y` (10). Supplied as proved facts: each new
core is the old core of its arm lowered (`Lowered`, from `limitLag`), with the order kept or
reversed. Asked: a trace from the visited cell to the cell over `Y'` whose precision `K'` and step
count `d` give both margins (11) at least zero and τ larger by one, all on grid k+1. By the
`Lowered` clocks this is the form before the increment: both margins at least one and
τ larger by two. This is the content of the three cases: the
smaller reset first, the larger reset to the pair, or the three shifts with the rank-two landing. -/
def JointTrace : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < D →
  roof (V - bit H) (k+1) + bit (k+1) = roof (V - bit H) k →
  roof (X + bit H) (k+1) + bit (k+1) = roof (X + bit H) k →
  ∀ {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)), st.Y = Y →
    st.K = hmax Y + 1 + kk → st.d0 = 0 →
    st.Level 0 → st.cA.j = 0 → st.cB.j = 0 → st.A0 ≤ 0 → st.B0 ≤ 0 →
  ∀ fr : CWStart.Frame P v X V H (k+1),
    (Lowered st.cA fr.cA ∧ Lowered st.cB fr.cB) ∨ (Lowered st.cA fr.cB ∧ Lowered st.cB fr.cA) →
  ∃ (d kk' : ℕ), CellTrace 2 (cellR Y kk) d (cellR fr.Y kk') ∧
    (S3Core.clock (k+1) fr.cA.p fr.cA.i : ℤ) + fr.cB.j ≤ (hmax fr.Y + 1 + kk' : ℕ) ∧
    (fr.s : ℤ) + S3Core.clock (k+1) fr.cB.p fr.cB.i + fr.cA.j ≤ (hmax fr.Y + 1 + kk' : ℕ) ∧
    st.τ + 1 ≤ (d : ℤ) + (hmax fr.Y + 1 + kk' : ℕ) - (k+1 : ℕ) - fr.cA.j - fr.cB.j

/-- `Lowered` for a new core on the same arm as the old one. -/
theorem lowered_of {P v x A A' : ℚ} {k : ℕ} (dx : roof x (k+1) + bit (k+1) = roof x k)
    (hA : A = roof x k) (hA' : A' = roof x (k+1)) (c : S3Core.CeilingCore P v A k) (hj : c.j = 0)
    (c' : S3Core.CeilingCore P v A' (k+1)) : Lowered c c' := by
  have gA : EnxLimit.Grid A k := hA ▸ (CWStart.roof_spec x k).1
  have e : A' = A - bit (k+1) := by rw [hA', hA]; linarith
  subst e
  exact limitLag gA c hj c'

/-- **`Leaf_jointmove.JointLanding`, PROVED UNDER `JointTrace`.** The
frame at k+1 exists (`CWStart.frame_exists`, k+1 ≤ D ≤ l); its cores are the lowered old cores
(`lowered_of`), whichever side each arm is on; the trace gives the visit. -/
theorem jointLanding (tr : JointTrace) : Leaf_jointmove.JointLanding := by
  intro P v X V r n D l H k data k0k kD dV dX Y kk st hY hK d0 lv ja jb a0 b0
  obtain ⟨fr⟩ := CWStart.frame_exists data (k := k+1) (k0k.trans (Nat.le_succ k))
    (by have := data.start; omega)
  have low : (Lowered st.cA fr.cA ∧ Lowered st.cB fr.cB) ∨
      (Lowered st.cA fr.cB ∧ Lowered st.cB fr.cA) := by
    rcases st.sides with ⟨sA, sB⟩ | ⟨sA, sB⟩ <;> rcases fr.sides with ⟨fA, fB⟩ | ⟨fA, fB⟩
    · exact Or.inl ⟨lowered_of dV sA fA st.cA ja fr.cA, lowered_of dX sB fB st.cB jb fr.cB⟩
    · exact Or.inr ⟨lowered_of dV sA fB st.cA ja fr.cB, lowered_of dX sB fA st.cB jb fr.cA⟩
    · exact Or.inr ⟨lowered_of dX sA fB st.cA ja fr.cB, lowered_of dV sB fA st.cB jb fr.cA⟩
    · exact Or.inl ⟨lowered_of dX sA fA st.cA ja fr.cA, lowered_of dV sB fB st.cB jb fr.cB⟩
  obtain ⟨d, kk', t, hA', hB', ht⟩ := tr data k0k kD dV dX st hY hK d0 lv ja jb a0 b0 fr low
  let w : Visit v (cellR Y kk) fr.Y (hmax fr.Y + 1 + kk') d :=
    ⟨cellR Y kk, 0, d, 0, kk', .nil _, t, rfl, by simp, Or.inl rfl⟩
  refine ⟨fr.toState w, ?_, ?_, ?_, ?_⟩
  · show (0:ℤ) ≤ d; exact Int.natCast_nonneg d
  · show (0:ℤ) ≤ ((hmax fr.Y + 1 + kk' : ℕ) : ℤ) - S3Core.clock (k+1) fr.cA.p fr.cA.i - fr.cB.j
    omega
  · show (0:ℤ) ≤ ((hmax fr.Y + 1 + kk' : ℕ) : ℤ) - fr.s - S3Core.clock (k+1) fr.cB.p fr.cB.i -
      fr.cA.j
    omega
  · show st.τ + 1 ≤ (d : ℤ) + ((hmax fr.Y + 1 + kk' : ℕ) : ℤ) - ((k+1 : ℕ) : ℤ) - fr.cA.j - fr.cB.j
    exact ht

/-! ## The count of case 3 pays the margins -/

/-- **The count suffices.** In the joint case `τ = K − k` (`d₀ = 0`, `j_A = j_B = 0`).
With the new clocks `m_A + 1`, `m_B + 1` (`limitLag`), new run lengths I (side A) and J (side B),
the lag kept and the order kept, the bounds the argument states for case 3, namely
precision `K' ≥ K+2+max(I,J)` and `1+I+J` steps at double equality, and
`K' ≥ K+2+max(u₁−1,u₂)` and `u₁+u₂` steps with the short side's run `u₁ ≥ 1`, give both margins (11) at least zero after the increment and τ larger by one. -/
theorem count_pays {K k mA mB s s' I J K' d : ℕ} {τ : ℤ} (hτ : τ = (K : ℤ) - k)
    (lag : s' = s)
    (cnt : (mA = K ∧ s + mB = K ∧ K + 2 + max I J ≤ K' ∧ 1 + I + J ≤ d) ∨
      (mA = K + 1 ∧ s + mB = K ∧ 1 ≤ I ∧ K + 2 + max (I - 1) J ≤ K' ∧ I + J ≤ d) ∨
      (mA = K ∧ s + mB = K + 1 ∧ 1 ≤ J ∧ K + 2 + max (J - 1) I ≤ K' ∧ I + J ≤ d)) :
    (mA + 1 : ℤ) + J ≤ K' ∧ (s' : ℤ) + (mB + 1) + I ≤ K' ∧
      τ + 1 ≤ (d : ℤ) + K' - (k + 1 : ℕ) - I - J := by
  subst lag hτ
  rcases cnt with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h0, h3, h4⟩ | ⟨h1, h2, h0, h3, h4⟩ <;>
  · have := le_max_left (α := ℕ); have := le_max_right (α := ℕ)
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> omega

/-! ## Plugged into the `LeafJointMove` leaf and `ColumnWalk2` -/

/-- `CWDouble.JointMove` under `JointTrace`. -/
theorem jointMove (tr : JointTrace) : CWDouble.JointMove :=
  Leaf_jointmove.jointMove (jointLanding tr)

/-- **Walk** with the joint landing replaced by `JointTrace`. -/
theorem walk_trace (iw : CWStart.InitialWalk) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : Leaf_jointmove.OneMoveAt) (tr : JointTrace)
    (hl : ColumnWalk2.HeadLimit) (atL : ColumnWalk2.HeadAtL) : Integration.Walk :=
  Leaf_jointmove.walk_joint iw succ lim one (jointLanding tr) hl atL

#print axioms grid_above_one
#print axioms limitLag
#print axioms lowered_of
#print axioms jointLanding
#print axioms jointMove
#print axioms walk_trace
#print axioms count_pays

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_jointlanding
