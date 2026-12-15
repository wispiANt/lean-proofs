-- `HigherVisitProof`: the `Integration` slot HigherVisit (the case α > 1).
module

public import Fusible.Integration

@[expose] public section

/-! The higher-stage exit of the zero-tail row.

* `lowered_lag`: subtracting `b_H` through the strict charts of `V`,
  plus one extra strict step when `i_V > 0`, gives the strict lag of `F = V - b_H`.
  Its length is `p_V + [i_V > 0]`, its terminal point is `α + 1 - b_J` with
  `J = H - p_V - [i_V>0]`, a bottom over a base strictly below `α`.
* `higherVisit_proved`: the slot. For `1 ≤ a < 2` the visit is
   `exit_visit`; for `a ≥ 2` the visit is the one named
  hypothesis `AmplifyExit`. -/

namespace FusibleNumber.TheoremC.HeightBridge.EB.L_highervisit
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_lt)
noncomputable section

/-! ## Grid facts -/

theorem bit_not_grid {k m : ℕ} (lt : k < m) : ¬ EnxLimit.Grid (bit m) k := by
  intro g
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  exact Splits.not_grid_half q (gUp g (by omega))

theorem cell_eq (y : ℚ) (n : ℕ) :
    cellR y n = y + bit (hmax y + 1) + 1 - bit (hmax y + 1 + n) := by
  unfold cellR gapOf bit
  rw [show (2:ℚ) ^ (hmax y + 1 + n) = 2 ^ (hmax y + 1) * 2 ^ n from pow_add _ _ _]
  ring

theorem cell_grid {y : ℚ} (fy : IsFusible y) (n : ℕ) :
    EnxLimit.Grid (cellR y n) (hmax y + 1 + n) := by
  rw [cell_eq]
  exact gSub (gAdd (gAdd (Splits.gridF fy (by omega)) (gPow _ _ (by omega))) (gOne _))
    (gPow _ _ le_rfl)

/-- A positive-index cell is not on any grid coarser than its own unit. -/
theorem cell_grid_lower {y : ℚ} (fy : IsFusible y) {n g : ℕ} (pos : 0 < n)
    (gc : EnxLimit.Grid (cellR y n) g) : hmax y + 1 + n ≤ g := by
  by_contra! small
  have h1 : EnxLimit.Grid (y + bit (hmax y + 1) + 1) (hmax y + n) :=
    gAdd (gAdd (Splits.gridF fy (by omega)) (gPow _ _ (by omega))) (gOne _)
  have h2 := gSub h1 (gUp gc (show g ≤ hmax y + n by omega))
  rw [cell_eq, show y + bit (hmax y + 1) + 1 - (y + bit (hmax y + 1) + 1 - bit (hmax y + 1 + n))
    = bit (hmax y + 1 + n) by ring] at h2
  exact bit_not_grid (by omega) h2

/-- A successor is not on any grid coarser than its height. -/
theorem succ_grid_lower {b : ℚ} (fb : IsFusible b) {k : ℕ}
    (g : EnxLimit.Grid (b + gapOf b) k) : hmax b + 1 ≤ k := by
  by_contra! small
  have d := gSub (gUp g (show k ≤ hmax b by omega)) (Splits.gridF fb le_rfl)
  rw [show b + gapOf b - b = bit (hmax b + 1) by unfold gapOf bit; ring] at d
  exact bit_not_grid (by omega) d

theorem edge_cell (b : ℚ) (n : ℕ) : Theorem6.edge b n = cellR b n := by
  unfold Theorem6.edge Theorem6.S cellR
  ring

theorem cell_zero (y : ℚ) : cellR y 0 = y + 1 := by
  unfold cellR
  rw [pow_zero, div_one]
  ring

/-! ## Strict steps of a lowered point -/

theorem window_of {x : ℚ} (one : 1 ≤ x) :
    Theorem6.edge (base x) (idx x) ≤ x ∧ x < Theorem6.edge (base x) (idx x + 1) := by
  have iv := strip_spec one
  simpa [Theorem6.edge, Theorem6.S] using And.intro iv.2.2.2.2.1 iv.2.2.2.2.2

/-- A point strictly above the lower edge of its own window is not a bottom. -/
theorem not_bottom_above {q : ℚ} (lo : Theorem6.edge (base q) (idx q) < q) : ¬ Bottom q := by
  intro bot
  obtain ⟨v, n, fv, eq⟩ := bottom_iff.mp bot
  have h := window_labels fv eq.ge (eq.trans_lt (Theorem6.edge_strict v (Nat.lt_succ_self n)))
  rw [h.1, h.2] at lo
  exact lo.ne eq.symm

/-- One interior step commutes with subtracting a unit finer than the point's grid,
and the lowered point is still interior. -/
theorem shift_step {x : ℚ} {g m : ℕ} (above : 2 ≤ x) (inside : ¬ Bottom x)
    (gx : EnxLimit.Grid x g) (gm : g < m) :
    2 ≤ x - bit m ∧ ¬ Bottom (x - bit m) ∧ T (x - bit m) = T x - bit (m - 1) ∧
      EnxLimit.Grid (T x) (g - 1) := by
  obtain ⟨_, _, gT, _⟩ := StrictProof.stripTick above inside gx
  obtain ⟨_, two, _, eqT⟩ := StrictProof.stripTick above inside (gUp gx gm.le)
  have one : 1 ≤ x := by linarith
  have fb := (base_spec one).1
  obtain ⟨lo, hi⟩ := window_of one
  have lt : Theorem6.edge (base x) (idx x) < x :=
    lt_of_le_of_ne lo (fun e => inside (bottom_iff.mpr ⟨_, _, fb, e.symm⟩))
  have gL : EnxLimit.Grid (Theorem6.edge (base x) (idx x)) g := by
    have b1 := (StrictProof.stripTick above inside gx).1
    rw [edge_cell]; exact gUp (cell_grid fb _) (by omega)
  have step : Theorem6.edge (base x) (idx x) + bit g ≤ x := gStep gL gx lt
  have small : bit m < bit g := bit_lt gm
  have two' : 2 ≤ x - bit m := two
  have labels := window_labels fb (q := x - bit m) (i := idx x) (by linarith) (by linarith [bit_pos m])
  refine ⟨two', ?_, eqT, gT⟩
  apply not_bottom_above
  rw [labels.1, labels.2]
  linarith

/-- StrictCharts.shift with a coarser grid: the lowered prefix stays strict. -/
theorem shift_prefix {x z : ℚ} {d : ℕ} (w : InteriorPrefix x d z) :
    ∀ {g m : ℕ}, EnxLimit.Grid x g → g < m →
      InteriorPrefix (x - bit m) d (z - bit (m - d)) := by
  induction w with
  | nil x => intro g m _ _; simpa using InteriorPrefix.nil (x - bit m)
  | @step x d z above inside _ ih =>
    intro g m gx gm
    obtain ⟨two, nb, eqT, gT⟩ := shift_step above inside gx gm
    have b1 := (StrictProof.stripTick above inside gx).1
    have rest := ih gT (show g - 1 < m - 1 by omega)
    rw [show m - (d + 1) = m - 1 - d by omega]
    refine .step two nb ?_
    rw [eqT]
    exact rest

/-- The translate `α + 1 - b_J` is a bottom over a base strictly below α:
a lowered limit (translate of `α - b_J`) or a positive edge over the predecessor. -/
theorem translate_bottom {α : ℚ} {J : ℕ} (one : 1 < α)
    (kind : (Limit α ∧ EnxLimit.Grid α (J - 1)) ∨
      ∃ b, IsFusible b ∧ 1 ≤ b ∧ α = b + gapOf b ∧ hmax b + 1 ≤ J) :
    ∃ a' i', IsFusible a' ∧ 1 ≤ a' ∧ a' < α ∧ α + 1 - bit J = cellR a' i' := by
  rcases kind with ⟨la, g⟩ | ⟨b, fb, b1, eq, hb⟩
  · have fa := limit_sub_grid la.1 la.2.1 la.2.2 (gUp g (show J - 1 ≤ J by omega))
    have step := gStep (gOne (J - 1)) g one
    have le : bit J ≤ 1 / 2 ^ (J - 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    refine ⟨α - bit J, 0, fa, by linarith, by linarith [bit_pos J], ?_⟩
    rw [cell_zero]
    ring
  · obtain ⟨c, rfl⟩ : ∃ c, J = hmax b + 1 + c := ⟨J - (hmax b + 1), by omega⟩
    refine ⟨b, c, fb, b1, by rw [eq]; linarith [gapOf_pos b], ?_⟩
    rw [eq, cell_eq]
    unfold gapOf bit
    ring

/-- The strict lag of `F = V - b_H`: the strict charts of V lowered
by `b_H`, one extra strict step at a positive index, then a bottom over a base
strictly below α. -/
theorem lowered_lag {V α : ℚ} {p i e H : ℕ} (lag : StrictLag V p α i) (ge : LeastGrid V e)
    (eH : e < H) (one : 1 < α)
    (kind : Limit α ∨ ∃ b, IsFusible b ∧ 1 ≤ b ∧ α = b + gapOf b) :
    ∃ a' i', StrictLag (V - bit H) (p + (if i = 0 then 0 else 1)) a' i' ∧ a' < α := by
  obtain ⟨pe, gc⟩ := lag_grid lag ge
  have fα := lag.1
  have shifted := shift_prefix lag.2.2 ge.1 eH
  rcases Nat.eq_zero_or_pos i with rfl | ipos
  · rw [cell_zero] at shifted gc
    have gα : EnxLimit.Grid α (e - p) := by simpa using gSub gc.1 (gOne (e - p))
    obtain ⟨a', i', fa', one', lt', eq'⟩ := translate_bottom (J := H - p) one (by
      rcases kind with la | ⟨b, fb, b1, eqb⟩
      · exact .inl ⟨la, gUp gα (by omega)⟩
      · refine .inr ⟨b, fb, b1, eqb, ?_⟩
        have := succ_grid_lower fb (by rw [← eqb]; exact gα)
        omega)
    refine ⟨a', i', ⟨fa', one', ?_⟩, lt'⟩
    rw [if_pos rfl, Nat.add_zero, ← eq']
    exact shifted
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [if_neg (Nat.succ_ne_zero i')]
    have hc := cell_grid_lower fα (Nat.succ_pos i') gc.1
    have diff : Theorem6.edge α (i' + 1) - Theorem6.edge α i' = bit (hmax α + 1 + (i' + 1)) := by
      rw [edge_cell, edge_cell, cell_eq, cell_eq]
      unfold bit
      rw [show (2:ℚ) ^ (hmax α + 1 + (i' + 1)) = 2 ^ (hmax α + 1 + i') * 2 from pow_succ _ _]
      ring
    have small : bit (H - p) < bit (hmax α + 1 + (i' + 1)) := bit_lt (by omega)
    have lo : Theorem6.edge α i' < cellR α (i' + 1) - bit (H - p) := by
      rw [← edge_cell]; linarith
    have hi : cellR α (i' + 1) - bit (H - p) < Theorem6.edge α (i' + 1) := by
      rw [edge_cell]; linarith [bit_pos (H - p)]
    have labels := window_labels fα lo.le hi
    have nb : ¬ Bottom (cellR α (i' + 1) - bit (H - p)) :=
      not_bottom_above (by rw [labels.1, labels.2]; exact lo)
    have low := (ReferenceBit.cell_bounds α i').1
    rw [← edge_cell] at low
    have two : 2 ≤ cellR α (i' + 1) - bit (H - p) := by linarith
    have Tz : T (cellR α (i' + 1) - bit (H - p)) = α + 1 - bit (H - p - 1) := by
      rw [T_eq (strip_spec (show 1 ≤ cellR α (i' + 1) - bit (H - p) by linarith)),
        labels.1, labels.2]
      obtain ⟨c, hc'⟩ : ∃ c, H - p = c + 1 := ⟨H - p - 1, by omega⟩
      rw [hc', show c + 1 - 1 = c by omega]
      unfold partner cellR bit
      ring
    have extra : InteriorPrefix (cellR α (i' + 1) - bit (H - p)) 1 (α + 1 - bit (H - p - 1)) :=
      .step two nb (by rw [Tz]; exact .nil _)
    have whole := StrictCharts.append shifted extra
    obtain ⟨a', j', fa', one', lt', eq'⟩ := translate_bottom (J := H - p - 1) one (by
      rcases kind with la | ⟨b, fb, b1, eqb⟩
      · exact .inl ⟨la, Splits.gridF fα (by omega)⟩
      · refine .inr ⟨b, fb, b1, eqb, ?_⟩
        have hs : hmax α = hmax b + 1 := by rw [eqb]; exact hmax_succ fb
        omega)
    refine ⟨a', j', ⟨fa', one', ?_⟩, lt'⟩
    rw [← eq']
    exact whole

/-! ## The slot -/

/-- Amplification at the exit ("For a ≥ 2 amplification supplies at least
K−s+2 ≥ σ extra places before passing α, aligned at K. At least one step elapses";
the amplification itself is). The core `a ≥ 2` of V, the next infinite
point `N` above it (the projection for the stage-one core of U), the drop time `s`
below 2, and a run point `S^j a` on grid `K-1`. Conclusion: an actual trace from the
cell over `Y = (a+N)/2` at index `k` to a cell over `S^j a`, at least one step, with
precision at least `2K - s + 2`. This is the conclusion of `S3Amplify`'s
`S3Amplify.amplify` (there under `MarkLift` and `15/8 ≤ T^s a`), with the step count. -/
def AmplifyExit : Prop := ∀ {P a N : ℚ} {s j k : ℕ}, IH P → Limit a → 2 ≤ a → a < N → N < P →
  InfiniteLeftRank N → (∀ z, a < z → InfiniteLeftRank z → N ≤ z) →
  T^[s] a < 2 → (∀ t < s, 2 ≤ T^[t] a) →
  EnxLimit.Grid (S^[j] a) (hmax ((a+N)/2) + k) →
  ∃ t m, 1 ≤ t ∧ CellTrace 2 (cellR ((a+N)/2) k) t (cellR (S^[j] a) m) ∧
    2*(hmax ((a+N)/2) + 1 + k) + 2 ≤ hmax (S^[j] a) + 1 + m + s

/-- The `Integration` slot `HigherVisit`, exactly as stated there. -/
theorem higherVisit_proved (amp : AmplifyExit) : Integration.HigherVisit := by
  intro P v X V r n D l H data exit notExact
  obtain ⟨α, a, N, p, i, j, s, d, k, δA, δB, lag, la, lo, aα, αeq, aN, infN, firstN, drop,
    stay, trace, loss, lft, rgt, time⟩ := exit
  try dsimp only at lft rgt time
  obtain ⟨e, ge⟩ := least_exists (data.infiniteV 0)
  have el : e ≤ l := le_of_not_gt fun lt => ge.2 _ lt data.gridV
  have deep := data.deep
  obtain ⟨pe, gc⟩ := lag_grid lag ge
  have fα := lag.1
  -- α > 1: at α = 1, V would be exact omega (lag_stage).
  have one : 1 < α := by
    rcases lag.2.1.eq_or_lt with eq | gt
    · exfalso
      apply notExact
      have ex := (lag_stage lag data.ih data.belowV.le omegaBaseOne).mpr eq.symm
      refine ⟨(orderedOmegaDerivative_one_iff V).mp ex.1, fun acc => ex.2 ?_⟩
      refine (orderedOmegaDerivative_succ_iff _ _).mpr ⟨acc.1, fun t lt => ?_⟩
      obtain ⟨y, ty, yV, iy⟩ := acc.2 t lt
      exact ⟨y, ty, yV, (orderedOmegaDerivative_one_iff y).mpr iy⟩
    · exact gt
  -- α is the limit core itself (j = 0) or a successor in its run.
  have kind : Limit α ∨ ∃ b, IsFusible b ∧ 1 ≤ b ∧ α = b + gapOf b ∧ hmax α = hmax b + 1 ∧
      0 < j := by
    rcases j with _ | j'
    · left
      rw [αeq]
      exact la
    · right
      obtain ⟨fb, hb, ab, _⟩ := MarkGain.run_facts la.1 j'
      have hα := (MarkGain.run_facts la.1 (j' + 1)).2.1
      refine ⟨S^[j'] a, fb, lo.trans ab, ?_, ?_, Nat.succ_pos j'⟩
      · show α = S (S^[j'] a)
        rw [αeq, Function.iterate_succ_apply']
      · rw [αeq]; omega
  have hα : hmax α = hmax a + j := by rw [αeq]; exact (MarkGain.run_facts la.1 j).2.1
  have kind' : Limit α ∨ ∃ b, IsFusible b ∧ 1 ≤ b ∧ α = b + gapOf b := by
    rcases kind with la' | ⟨b, fb, b1, eqb, _⟩
    · exact .inl la'
    · exact .inr ⟨b, fb, b1, eqb⟩
  -- A limit α is the core itself (j = 0).
  have limj : Limit α → j = 0 := by
    intro la'
    rcases kind with _ | ⟨b, fb, _, eqb, _, _⟩
    · by_contra jpos
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      apply la'.2.2
      rw [αeq, Function.iterate_succ_apply']
      exact ⟨_, (MarkGain.run_facts la.1 j').1, rfl⟩
    · exact (la'.2.2 ⟨b, fb, eqb⟩).elim
  -- The index bit c = [i > 0], with the grid of α and the run clock.
  obtain ⟨c, hc, cs⟩ : ∃ c, (if i = 0 then 0 else 1) = c ∧
      ((i = 0 ∧ c = 0 ∧ EnxLimit.Grid α (e - p) ∧ (0 < j → hmax α ≤ e - p)) ∨
       (0 < i ∧ c = 1 ∧ hmax α + 1 + i ≤ e - p)) := by
    rcases Nat.eq_zero_or_pos i with rfl | ipos
    · rw [cell_zero] at gc
      have gα : EnxLimit.Grid α (e - p) := by simpa using gSub gc.1 (gOne (e - p))
      refine ⟨0, if_pos rfl, .inl ⟨rfl, rfl, gα, fun jpos => ?_⟩⟩
      rcases kind with la' | ⟨b, fb, _, eqb, hb, _⟩
      · have := limj la'; omega
      · have := succ_grid_lower fb (by rw [← eqb]; exact gα)
        omega
    · exact ⟨1, if_neg (by omega), .inr ⟨ipos, rfl, cell_grid_lower fα ipos gc.1⟩⟩
  rw [hc] at lft
  have gridM : EnxLimit.Grid α (l - p - c) := by
    rcases cs with ⟨_, rfl, gα, _⟩ | ⟨_, rfl, h⟩
    · exact gUp gα (by omega)
    · exact Splits.gridF fα (by omega)
  have clock : 0 < j → hmax a + j + 1 ≤ l + 1 - p - c := by
    intro jpos
    rcases cs with ⟨_, rfl, _, h⟩ | ⟨_, rfl, h⟩
    · have := h jpos; omega
    · omega
  have pc : p + c ≤ l := by rcases cs with ⟨_, rfl, _⟩ | ⟨_, rfl, h⟩ <;> omega
  -- The strict lag of F = V - b_H.
  obtain ⟨a', i', lagF, a'α⟩ := lowered_lag (H := H) lag ge (by omega) one kind'
  rw [hc] at lagF
  rcases lt_or_ge a 2 with hi | two
  · -- 1 ≤ a < 2: the projection is at N = 2 and exit_visit gives the visit.
    have two : InfiniteLeftRank 2 := by
      rw [← one_add_one_eq_two]
      exact add_one_every_left_rank R2.one_fus le_rfl
    have N2 : N = 2 := le_antisymm (firstN 2 hi two) (infinite_left_rank_ge_two infN)
    subst N2
    obtain ⟨d', m, _, path, _, prec, tot⟩ := MarkGain.exit_visit la lo hi k j
      (M := l + 1 - p - c) (σ := H - l) (l := l) (d₀ := d) (δA := δA) (δB := δB)
      trace.at_end rfl clock loss lft (by omega) time
    rw [← αeq] at path prec tot
    have whole : CellTrace 2 r (d + d') (cellR α m) :=
      trace.append (path.lower (by linarith))
    exact ⟨a', α, p + c, i', d + d', m, hmax α + 1 + m, lagF, fα, whole, .inl ⟨a'α, rfl⟩,
      by omega, by omega⟩
  · -- a ≥ 2: amplification (named hypothesis).
    have aV : a < V := by
      have le := prefix_le lag.2.2
      have lo' := (ReferenceBit.cell_bounds α i).1
      linarith
    have NP : N < P := lt_of_le_of_lt (firstN V aV data.infiniteV) data.belowV
    have gridK : EnxLimit.Grid (S^[j] a) (hmax ((a+N)/2) + k) := by
      rw [← αeq]; exact gUp gridM (by omega)
    obtain ⟨t, m, t1, path, gain⟩ := amp data.ih la two aN NP infN firstN drop stay gridK
    rw [← αeq] at path gain
    exact ⟨a', α, p + c, i', d + t, m, hmax α + 1 + m, lagF, fα, trace.append path,
      .inl ⟨a'α, rfl⟩, by omega, by omega⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB.L_highervisit

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_highervisit.shift_prefix
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_highervisit.translate_bottom
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_highervisit.lowered_lag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_highervisit.higherVisit_proved
