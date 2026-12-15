-- `Meeting`: the `Integration` slots Meet and PriorVisit.
module

public import Fusible.Integration

@[expose] public section

/-! `meet_proved`. The early meeting is taken at base `1`: the actual walks
of `x` and `y` both visit the cell over `1` (Distance `next_infinite_distance`), the visit indices
order as the precisions `J`, and `D = d + J` turns `D(y) < D(x)` into (20) at that base. The equal case
is not needed for this slot.

`priorVisit_proved`. Stage order gives ordered first bases `a ≤ b` (exact stage of a
cell edge is its base). The pure walk of `y` from `b` either visits `a` (an index at most `x`'s is
excluded by synchronization) or jumps over `a` by a limit step; the landing is on a grid coarser
than any limit step of the walk from `a`, so `x` reaches the same landing and synchronization again
contradicts `i < j`. -/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Meeting
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
noncomputable section

theorem gap_eq (v : ℚ) : gapOf v = bit (hmax v + 1) := rfl

theorem cell_ge (a : ℚ) (k : ℕ) : a + 1 ≤ cellR a k := by
  have := div_le_self (gapOf_pos a).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^k)
  unfold cellR
  linarith

theorem cell_lt_succ (a : ℚ) (k : ℕ) : cellR a k < a + gapOf a + 1 := by
  have := div_pos (gapOf_pos a) (by positivity : (0:ℚ) < 2 ^ k)
  unfold cellR
  linarith

/-- No fusible point lies strictly between `a` and its successor (ENX Lemma 2.12). -/
theorem le_of_lt_succ {a w : ℚ} (fa : IsFusible a) (fw : IsFusible w) (h : w < a + gapOf a) :
    w ≤ a := by
  by_contra! aw
  exact (succ_eq fa).2 w fw ⟨aw, h⟩

theorem succ_le {a w : ℚ} (fa : IsFusible a) (fw : IsFusible w) (h : a < w) : a + gapOf a ≤ w := by
  by_contra! hw
  exact (succ_eq fa).2 w fw ⟨h, hw⟩

/-- Cells over different occupied bases are ordered as their bases. -/
theorem base_le {a z : ℚ} {i k : ℕ} (fa : IsFusible a) (fz : IsFusible z)
    (h : cellR z i ≤ cellR a k) : z ≤ a :=
  le_of_lt_succ fa fz (by linarith [cell_ge z i, cell_lt_succ a k])

theorem one_le_cell {a : ℚ} (fa : IsFusible a) (k : ℕ) : (1:ℚ) ≤ cellR a k := by
  linarith [cell_ge a k, fa.nonneg]

/-- Pure successor step: the cell over `S b` goes to the next cell over `b`. -/
theorem succ_step {b : ℚ} (fb : IsFusible b) (k : ℕ) :
    T (cellR (b + gapOf b) k) = cellR b (k+1) := by
  have fs : IsFusible (b + gapOf b) := (succ_eq fb).1
  have hh : hmax (b + gapOf b) = hmax b + 1 := hmax_succ fb
  rw [T_cellR fs, SE1.gap_half hh]
  unfold cellR
  ring

/-- Pure limit step: the cell `k` over `a` lands at index zero over `a - b_{h(a)+k+1}`. -/
theorem lim_step {a : ℚ} (fa : IsFusible a) (k : ℕ) :
    T (cellR a k) = cellR (a - bit (hmax a + k + 1)) 0 := by
  rw [T_cellR fa]
  unfold cellR bit gapOf
  ring

theorem tail_of {f x z : ℚ} {d : ℕ} (w : CellTrace f x (d+1) z) : CellTrace f (T x) d z := by
  cases w with
  | step _ t => exact t

/-- A limit step from a base `a` strictly between a landing `c = w - b_{h(w)+m+1}` and `w`
cannot pass over `c` (the landing is on a coarser grid). -/
theorem no_jump {w a : ℚ} {m k : ℕ} (fw : IsFusible w) (fa : IsFusible a)
    (lo : w - bit (hmax w + m + 1) < a) (hi : a < w) :
    w - bit (hmax w + m + 1) ≤ a - bit (hmax a + k + 1) := by
  have sw : a + gapOf a ≤ w := succ_le fa fw hi
  rw [gap_eq] at sw
  have gM : hmax w + m + 1 ≤ hmax a + k + 1 := by
    by_contra! bad
    have : bit (hmax w + m + 1) ≤ bit (hmax a + 1) := bit_le (by omega)
    linarith
  have gw : EnxLimit.Grid w (hmax a + k + 1) := Splits.gridF fw (by omega)
  have gc : EnxLimit.Grid (w - bit (hmax w + m + 1)) (hmax a + k + 1) :=
    gSub gw (PullBack.grid_bit _ _ gM)
  have ga : EnxLimit.Grid a (hmax a + k + 1) := Splits.gridF fa (by omega)
  have := PullBack.bit_le_of_grid_lt gc ga lo
  linarith

/-- The walk from any cell over a base strictly between the landing `c` and `w` visits `c`,
provided it reaches some base `z ≤ c`. -/
theorem reach_landing {w z : ℚ} {m i : ℕ} (fw : IsFusible w) (fz : IsFusible z)
    (fc : IsFusible (w - bit (hmax w + m + 1))) (zc : z ≤ w - bit (hmax w + m + 1)) :
    ∀ {d : ℕ} {a : ℚ} {k : ℕ}, IsFusible a → w - bit (hmax w + m + 1) < a → a < w →
      CellTrace 1 (cellR a k) d (cellR z i) →
      ∃ e n, CellTrace 1 (cellR a k) e (cellR (w - bit (hmax w + m + 1)) n) := by
  intro d
  induction d with
  | zero =>
    intro a k fa lo _ tr
    have eq : cellR a k = cellR z i := by simpa using tr.at_end
    have := base_le fz fa eq.le
    linarith
  | succ d ih =>
    intro a k fa lo hi tr
    have tail := tail_of tr
    have h1 := one_le_cell fa k
    by_cases hs : IsSucc a
    · obtain ⟨a', fa', rfl⟩ := hs
      rw [succ_step fa'] at tail
      have ca : w - bit (hmax w + m + 1) ≤ a' := le_of_lt_succ fa' fc lo
      rcases ca.eq_or_lt with eq | lt
      · refine ⟨1, k+1, .step h1 ?_⟩
        rw [succ_step fa', ← eq]
        exact .nil _
      · obtain ⟨e, n, tr'⟩ := ih fa' lt (by linarith [gapOf_pos a']) tail
        refine ⟨e+1, n, .step h1 ?_⟩
        rw [succ_step fa']
        exact tr'
    · have pos : 0 < a := by linarith [fc.nonneg]
      have fa'' : IsFusible (a - bit (hmax a + k + 1)) :=
        limit_sub_grid (q := hmax a + k + 1) fa pos hs (Splits.gridF fa (by omega))
      rw [lim_step fa] at tail
      have jump := no_jump (k := k) fw fa lo hi
      rcases jump.eq_or_lt with eq | lt
      · refine ⟨1, 0, .step h1 ?_⟩
        rw [lim_step fa, ← eq]
        exact .nil _
      · obtain ⟨e, n, tr'⟩ := ih fa'' lt (by linarith [bit_pos (hmax a + k + 1)]) tail
        refine ⟨e+1, n, .step h1 ?_⟩
        rw [lim_step fa]
        exact tr'

/-- The pure walk from a cell over `b ≥ a` that reaches a base `z ≤ a` either visits `a`, or
jumps over `a` by a limit step from some `w > a` to index zero over `w - b_{h(w)+m+1} < a`. -/
theorem visit_or_skip {a z : ℚ} {j : ℕ} (fa : IsFusible a) (fz : IsFusible z) (za : z ≤ a) :
    ∀ {d : ℕ} {b : ℚ} {n : ℕ}, IsFusible b → a ≤ b → CellTrace 1 (cellR b n) d (cellR z j) →
      (∃ e n', e ≤ d ∧ CellTrace 1 (cellR b n) e (cellR a n') ∧
        CellTrace 1 (cellR a n') (d-e) (cellR z j)) ∨
      (∃ (w : ℚ) (m e : ℕ), IsFusible w ∧ ¬ IsSucc w ∧ w - bit (hmax w + m + 1) < a ∧ a < w ∧
        IsFusible (w - bit (hmax w + m + 1)) ∧ e ≤ d ∧
        CellTrace 1 (cellR (w - bit (hmax w + m + 1)) 0) (d-e) (cellR z j)) := by
  intro d
  induction d with
  | zero =>
    intro b n fb ab tr
    have eq : cellR b n = cellR z j := by simpa using tr.at_end
    have hb : a = b := le_antisymm ab ((base_le fz fb eq.le).trans za)
    subst hb
    exact .inl ⟨0, n, le_rfl, .nil _, by simpa using tr⟩
  | succ d ih =>
    intro b n fb ab tr
    rcases ab.eq_or_lt with hb | ab
    · subst hb
      exact .inl ⟨0, n, Nat.zero_le _, .nil _, by simpa using tr⟩
    have h1 := one_le_cell fb n
    have tail := tail_of tr
    by_cases hs : IsSucc b
    · obtain ⟨b', fb', rfl⟩ := hs
      rw [succ_step fb'] at tail
      have ab' : a ≤ b' := le_of_lt_succ fb' fa ab
      rcases ih fb' ab' tail with ⟨e, n', le, va, rest⟩ | ⟨w, m, e, fw, nw, lo, hi, fc, le, rest⟩
      · refine .inl ⟨e+1, n', by omega, .step h1 ?_, by rwa [Nat.add_sub_add_right]⟩
        rw [succ_step fb']
        exact va
      · exact .inr ⟨w, m, e+1, fw, nw, lo, hi, fc, by omega, by rwa [Nat.add_sub_add_right]⟩
    · have pos : 0 < b := by linarith [fa.nonneg]
      have fc : IsFusible (b - bit (hmax b + n + 1)) :=
        limit_sub_grid (q := hmax b + n + 1) fb pos hs (Splits.gridF fb (by omega))
      rw [lim_step fb] at tail
      by_cases ac : a ≤ b - bit (hmax b + n + 1)
      · rcases ih fc ac tail with ⟨e, n', le, va, rest⟩ | ⟨w, m, e, fw, nw, lo, hi, fc', le, rest⟩
        · refine .inl ⟨e+1, n', by omega, .step h1 ?_, by rwa [Nat.add_sub_add_right]⟩
          rw [lim_step fb]
          exact va
        · exact .inr ⟨w, m, e+1, fw, nw, lo, hi, fc', by omega, by rwa [Nat.add_sub_add_right]⟩
      · exact .inr ⟨b, n, 1, fb, hs, lt_of_not_ge ac, ab, fc, by omega, by rwa [Nat.add_sub_cancel]⟩

/-- **Meet.** The early meeting (20) at base `1`. -/
theorem meet_proved : Integration.Meet := by
  intro P x y Dx dx Jx Dy dy Jy ih ix iy xy yP _ drx px dry py lt J
  obtain ⟨_, _, _, dx', Jx', _, mx, ex, _, _, _, trx, dex, jx, _, drx', _, _⟩ :=
    Distance.next_infinite_distance ih ix (infinite_left_rank_ge_two ix) (xy.trans yP)
  obtain ⟨_, _, _, dy', Jy', _, my, ey, _, _, _, trY, dey, jy, _, dry', _, _⟩ :=
    Distance.next_infinite_distance ih iy (infinite_left_rank_ge_two iy) yP
  obtain ⟨h1, h2⟩ := Distance.distance_drop_agree drx drx'
  obtain ⟨h3, h4⟩ := Distance.distance_drop_agree dry dry'
  have := px.dist
  have := py.dist
  unfold Integration.Early
  exact ⟨1, mx, my, ex, ey, R2.one_fus, le_rfl, trx.lower (by norm_num), trY.lower (by norm_num),
    by omega, by omega⟩

/-- **PriorVisit.** Before a meeting with a larger index, the
second walk visits the first walk's first pure base with a positive lead. -/
theorem priorVisit_proved : Integration.PriorVisit := by
  intro P x y z i j s t ih ix xy yP order fz z1 wx wy ij
  have xP : x ≤ P := (xy.trans yP).le
  obtain ⟨p, a, k, lag⟩ := StrictCharts.lag_exists ih xP ix
  have iy : InfiniteLeftRank y :=
    (order omegaBaseOne ((orderedOmegaDerivative_one_iff x).mpr ix)).infinite
  obtain ⟨q, b, k', lagy⟩ := StrictCharts.lag_exists ih yP.le iy
  -- Ordered first bases (exact stage of a cell edge is its base).
  let A : OmegaBase := ⟨a, lag.1, lag.2.1⟩
  have sx : OrderedOmegaDerivative A x :=
    (StrictCharts.stage_iff lag.2.2 ih xP A).mpr (orderedOmegaDerivative_bottom A k lag.1 le_rfl)
  have sy : OrderedOmegaDerivative A (cellR b k') :=
    (StrictCharts.stage_iff lagy.2.2 ih yP.le A).mp (order A sx)
  have small : IH (cellR b k') := fun v fv lt =>
    ih v fv (lt.trans_le ((StrictCharts.prefix_le lagy.2.2).trans yP.le))
  have ab : a ≤ b := (orderedOmegaDerivative_bottom_iff A k' lagy.1 small).mp sy
  -- The strict lags end before the visits to z.
  have ps : p ≤ s := by
    by_contra! sp
    have h := (StrictCharts.first lag.2.2 sp).2
    rw [wx.at_end] at h
    exact h (StrictCharts.cell_bottom fz i)
  have qt : q ≤ t := by
    by_contra! tq
    have h := (StrictCharts.first lagy.2.2 tq).2
    rw [wy.at_end] at h
    exact h (StrictCharts.cell_bottom fz j)
  have sufx : CellTrace 1 (cellR a k) (s-p) (cellR z i) := by
    have h := PullBack.trace_suffix wx p ps
    rwa [lag.2.2.to_trace.at_end] at h
  have sufy : CellTrace 1 (cellR b k') (t-q) (cellR z j) := by
    have h := PullBack.trace_suffix wy q qt
    rwa [lagy.2.2.to_trace.at_end] at h
  have za : z ≤ a := base_le lag.1 fz (PullBack.trace_le sufx)
  rcases visit_or_skip lag.1 fz za lagy.1 ab sufy with
    ⟨e, n', _, va, rest⟩ | ⟨w, m, e, fw, _, lo, hi, fc, _, rest⟩
  · by_cases kn : k < n'
    · refine ⟨a, k, n' - k, p, q + e, lag, ?_, by omega, ps⟩
      rw [show k + (n' - k) = n' by omega]
      exact lagy.2.2.to_trace.append va
    · exfalso
      obtain ⟨D, j', tr, _, lead⟩ :=
        Integration.sync a z n' (k - n') j (t - q - e) lag.1 lag.2.1 fz z1 rest
      rw [show n' + (k - n') = k by omega] at tr
      have u := (PullBack.visit_unique fz wx (lag.2.2.to_trace.append tr)).2
      omega
  · exfalso
    have zc : z ≤ w - bit (hmax w + m + 1) := base_le fc fz (PullBack.trace_le rest)
    have c1 : (1:ℚ) ≤ w - bit (hmax w + m + 1) := z1.trans zc
    obtain ⟨e', n'', reach⟩ := reach_landing fw fz fc zc lag.1 lo hi sufx
    obtain ⟨D, j', tr, _, lead⟩ :=
      Integration.sync _ z 0 n'' j (t - q - e) fc c1 fz z1 rest
    rw [Nat.zero_add] at tr
    have u := (PullBack.visit_unique fz wx ((lag.2.2.to_trace.append reach).append tr)).2
    omega

end
end FusibleNumber.TheoremC.HeightBridge.EB.Meeting

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Meeting.meet_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Meeting.priorVisit_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Meeting.visit_or_skip
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Meeting.reach_landing
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Meeting.no_jump
