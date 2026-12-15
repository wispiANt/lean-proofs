-- `PureChart`: the leaf PureChartVisits of `ColumnCompare`,
-- proved from one named transport hypothesis.
module

public import Fusible.ColumnCompare

@[expose] public section

/-!
* `walk_exists`: the actual walk from a pure cell is pure. Its points are cells
  `cellR (w t) (m t)`, and each step is a reversed successor (`m` grows by one,
  precision kept) or a limit step `y ↦ y - b_K` at precision `K`.
* `charts_of_prefix`: a strict prefix gives chart bases, reverse inputs `1+x` and
  scales with `0 < z-x < b_{m'}`, `h(z) < m'`, `x < S z_next`, bases strictly
  decreasing and scales nondecreasing forward (reverse scale
  monotonicity via `StrictRankEdge.step`).
* `climb`, `matching`: reading the walk backwards from Z matches every chart base
  with a walk base, with scale strictly below the precision there.
* `pureChartVisits_proved`: the leaf, from `ChartTransport`.
* `chartTransport_of`: `ChartTransport` from the lag datum `LagAtZ` (the strict
  lag of `V - b_H` ends at `Z+1-b_{H-p}`) and the scale bound
  `InnerScale`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_purechart
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Theorem6.GridCredit
open Integration (Fixed Column)
noncomputable section

/-! ## The pure walk -/

theorem trace_floor {f x z : ℚ} {d : ℕ} (w : CellTrace f x d z) : ∀ t < d, f ≤ T^[t] x := by
  induction w with
  | nil => intro t h; omega
  | @step y d z hy _ ih =>
    intro t ht
    cases t with
    | zero => simpa using hy
    | succ t =>
      rw [Function.iterate_succ_apply]
      exact ih t (by omega)

theorem succ_cell {y : ℚ} (fy : IsFusible y) (n : ℕ) :
    T (cellR (y + gapOf y) n) = cellR y (n+1) := by
  have fs : IsFusible (y + gapOf y) := (succ_eq fy).1
  have hh : hmax (y + gapOf y) = hmax y + 1 := hmax_succ fy
  rw [T_cellR fs, SE1.gap_half hh]
  unfold cellR
  ring

theorem lim_cell {y : ℚ} (fy : IsFusible y) (n : ℕ) :
    T (cellR y n) = cellR (y - bit (hmax y + 1 + n)) 0 := by
  rw [T_cellR fy]
  unfold cellR bit gapOf
  ring

theorem adjS {a z : ℚ} (fa : IsFusible a) (fz : IsFusible z) (lt : a < z) : a + gapOf a ≤ z :=
  le_of_not_gt fun bad => (succ_eq fa).2 z fz ⟨lt, bad⟩

theorem lim_fus {y : ℚ} {n : ℕ} (fy : IsFusible y) (ns : ¬ IsSucc y) (two : 2 ≤ cellR y n) :
    IsFusible (y - bit (hmax y + 1 + n)) := by
  have hb : cellR y n < y + gapOf y + 1 := (ReferenceBit.cell_bounds y n).2
  have half : gapOf y ≤ 1/2 := bit_le (by omega : 1 ≤ hmax y+1)
  have pos : 0 < y := by linarith
  exact limit_sub_grid fy pos ns (Splits.gridF fy (by omega))

/-- Precision of the walk cell at step `t`. -/
def wprec (w : ℕ → ℚ) (m : ℕ → ℕ) (t : ℕ) : ℕ := hmax (w t) + 1 + m t

/-- A pure walk: fusible bases `w t` and indices `m t` for `t ≤ s`; each step is a
reversed successor or a limit step at the current precision. -/
structure PureWalk (w : ℕ → ℚ) (m : ℕ → ℕ) (s : ℕ) : Prop where
  fus : ∀ t ≤ s, IsFusible (w t)
  step : ∀ t < s, (w t = w (t+1) + gapOf (w (t+1)) ∧ m (t+1) = m t + 1) ∨
    (w (t+1) = w t - bit (wprec w m t) ∧ m (t+1) = 0)

theorem walk_cells {b x : ℚ} {k s : ℕ} (fb : IsFusible b) (tr : CellTrace 2 (cellR b k) s x) :
    ∀ t ≤ s, ∃ y n, IsFusible y ∧ T^[t] (cellR b k) = cellR y n := by
  have fl := trace_floor tr
  intro t
  induction t with
  | zero => intro _; exact ⟨b, k, fb, rfl⟩
  | succ t ih =>
    intro ht
    obtain ⟨y, n, fy, e⟩ := ih (by omega)
    have two := fl t (by omega)
    rw [e] at two
    rw [Function.iterate_succ_apply', e]
    by_cases hs : IsSucc y
    · obtain ⟨y', fy', rfl⟩ := hs
      exact ⟨y', n+1, fy', succ_cell fy' n⟩
    · exact ⟨_, 0, lim_fus fy hs two, lim_cell fy n⟩

/-- The actual walk from a pure cell is pure. -/
theorem walk_exists {b x : ℚ} {k s : ℕ} (fb : IsFusible b) (tr : CellTrace 2 (cellR b k) s x) :
    ∃ (w : ℕ → ℚ) (m : ℕ → ℕ), PureWalk w m s ∧
      ∀ t ≤ s, T^[t] (cellR b k) = cellR (w t) (m t) := by
  have cells := walk_cells fb tr
  have h : ∀ t, ∃ y n, t ≤ s → IsFusible y ∧ T^[t] (cellR b k) = cellR y n := by
    intro t
    by_cases ht : t ≤ s
    · obtain ⟨y, n, fy, e⟩ := cells t ht
      exact ⟨y, n, fun _ => ⟨fy, e⟩⟩
    · exact ⟨0, 0, fun h => (ht h).elim⟩
  choose w m hw using h
  have fl := trace_floor tr
  refine ⟨w, m, ⟨fun t ht => (hw t ht).1, ?_⟩, fun t ht => (hw t ht).2⟩
  intro t ht
  have e0 := (hw t ht.le).2
  have e1 := (hw (t+1) ht).2
  have fy := (hw t ht.le).1
  have fy1 := (hw (t+1) ht).1
  have two := fl t ht
  rw [e0] at two
  rw [Function.iterate_succ_apply', e0] at e1
  by_cases hs : IsSucc (w t)
  · obtain ⟨y', fy', ey⟩ := hs
    have e2 : T (cellR (w t) (m t)) = cellR y' (m t + 1) := by
      rw [ey]; exact succ_cell fy' (m t)
    obtain ⟨a, b'⟩ := ReferenceBit.cell_unique fy' fy1 (e2.symm.trans e1)
    left
    exact ⟨by rw [ey, ← a], by omega⟩
  · rw [lim_cell fy] at e1
    obtain ⟨a, b'⟩ := ReferenceBit.cell_unique (lim_fus fy hs two) fy1 e1
    right
    exact ⟨a.symm, b'.symm⟩

variable {w : ℕ → ℚ} {m : ℕ → ℕ} {s : ℕ}

theorem PureWalk.lt_succ (W : PureWalk w m s) {t : ℕ} (ht : t < s) : w (t+1) < w t := by
  rcases W.step t ht with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e]; linarith [gapOf_pos (w (t+1))]
  · rw [e]; linarith [bit_pos (wprec w m t)]

theorem PureWalk.anti (W : PureWalk w m s) {t t' : ℕ} (h : t < t') (h' : t' ≤ s) :
    w t' < w t := by
  induction t' with
  | zero => omega
  | succ t' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt | eq
    · exact (W.lt_succ (by omega)).trans (ih lt (by omega))
    · subst eq; exact W.lt_succ (by omega)

theorem PureWalk.anti_le (W : PureWalk w m s) {t t' : ℕ} (h : t ≤ t') (h' : t' ≤ s) :
    w t' ≤ w t := by
  rcases h.lt_or_eq with lt | eq
  · exact (W.anti lt h').le
  · rw [eq]

theorem PureWalk.prec_succ (W : PureWalk w m s) {t : ℕ} (ht : t < s)
    (e : w t = w (t+1) + gapOf (w (t+1))) (em : m (t+1) = m t + 1) :
    wprec w m t = wprec w m (t+1) := by
  have hh : hmax (w (t+1) + gapOf (w (t+1))) = hmax (w (t+1)) + 1 := hmax_succ (W.fus (t+1) ht)
  unfold wprec
  rw [e, hh, em]
  omega

/-! ## Charts read off a strict prefix -/

/-- Forward-indexed charts: base `c j`, reverse input `1 + x j`, scale `r j`. -/
structure Charts (c x : ℕ → ℚ) (r : ℕ → ℕ) (p : ℕ) : Prop where
  fus : ∀ j < p, IsFusible (c j)
  hgt : ∀ j < p, hmax (c j) < r j
  pos : ∀ j < p, x j < c j
  small : ∀ j < p, c j - x j < bit (r j)
  out : ∀ j, j+1 < p → x j < c (j+1) + gapOf (c (j+1))
  dec : ∀ j, j+1 < p → c (j+1) < c j
  mono : ∀ j, j+1 < p → r j ≤ r (j+1)

theorem Charts.lt_of_lt {c x : ℕ → ℚ} {r : ℕ → ℕ} {p : ℕ} (C : Charts c x r p) {a b : ℕ}
    (h : a < b) (hb : b < p) : c b < c a := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt | eq
    · exact (C.dec b hb).trans (ih lt (by omega))
    · subst eq; exact C.dec a hb

theorem Charts.le_zero {c x : ℕ → ℚ} {r : ℕ → ℕ} {p : ℕ} (C : Charts c x r p) {j : ℕ}
    (hj : j < p) : c j ≤ c 0 := by
  rcases Nat.eq_zero_or_pos j with h | h
  · rw [h]
  · exact (C.lt_of_lt h hj).le

/-- The edge of the `j`-th strict chart of a prefix. -/
def edgeAt {y e : ℚ} {p j : ℕ} (w : InteriorPrefix y p e) (hj : j < p) :
    StrictRankEdge (T (T^[j] y)) (T^[j] y) :=
  of_interior (first w hj).1 (first w hj).2

/-- The charts of a strict prefix: bases, inputs and scales. -/
theorem charts_of_prefix {y e : ℚ} {p : ℕ} (w : InteriorPrefix y p e) :
    Charts (fun j => base (T^[j] y)) (fun j => T^[j+1] y - 1)
      (fun j => hmax (base (T^[j] y)) + 1 + idx (T^[j] y)) p := by
  have succ_it : ∀ j, T^[j+1] y = T (T^[j] y) := fun j => Function.iterate_succ_apply' T j y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact (edgeAt w hj).occupied
  · intro j _
    show hmax (base (T^[j] y)) < hmax (base (T^[j] y)) + 1 + idx (T^[j] y)
    omega
  · intro j hj
    have d := (edgeAt w hj).deficit_bounds.1
    change 0 < base (T^[j] y) + 1 - T (T^[j] y) at d
    show T^[j+1] y - 1 < base (T^[j] y)
    rw [succ_it j]
    linarith
  · intro j hj
    have d := (edgeAt w hj).deficit_bounds.2.1
    change base (T^[j] y) + 1 - T (T^[j] y) <
      bit (hmax (base (T^[j] y)) + 1 + idx (T^[j] y)) at d
    show base (T^[j] y) - (T^[j+1] y - 1) < bit (hmax (base (T^[j] y)) + 1 + idx (T^[j] y))
    rw [succ_it j]
    linarith
  · intro j hj
    have u := (edgeAt w hj).upper
    change T^[j+1] y < Theorem6.edge (base (T^[j+1] y)) (idx (T^[j+1] y) + 1) at u
    have top : Theorem6.edge (base (T^[j+1] y)) (idx (T^[j+1] y) + 1) <
        base (T^[j+1] y) + gapOf (base (T^[j+1] y)) + 1 := by
      unfold Theorem6.edge Theorem6.S
      have := div_pos (gapOf_pos (base (T^[j+1] y)))
        (by positivity : (0:ℚ) < 2^(idx (T^[j+1] y) + 1))
      linarith
    show T^[j+1] y - 1 < base (T^[j+1] y) + gapOf (base (T^[j+1] y))
    linarith
  · intro j hj
    have f1 := first w hj
    rw [succ_it j] at f1
    have := consecutive_bases (edgeAt w (show j < p by omega)) (of_interior f1.1 f1.2)
    show base (T^[j+1] y) < base (T^[j] y)
    rw [succ_it j]
    exact this
  · intro j hj
    have f1 := first w hj
    rw [succ_it j] at f1
    have := (StrictRankEdge.step (of_interior f1.1 f1.2) (edgeAt w (show j < p by omega))).2.1
    change hmax (base (T^[j] y)) + 1 + idx (T^[j] y) ≤
      hmax (base (T (T^[j] y))) + 1 + idx (T (T^[j] y)) at this
    show hmax (base (T^[j] y)) + 1 + idx (T^[j] y) ≤
      hmax (base (T^[j+1] y)) + 1 + idx (T^[j+1] y)
    rw [succ_it j]
    exact this

/-! ## The matching -/

/-- Reading the walk backwards from `τ`: a chart base `c` that lies at or above
the walk base and below `w 0`, whose scale is below the precision, is a walk
base, with scale still below the precision there. -/
theorem climb (W : PureWalk w m s) {c x : ℚ} {r τ : ℕ} (fc : IsFusible c) (hgt : hmax c < r)
    (small : c - x < bit r) (hτ : τ ≤ s)
    (below : ∀ u < τ, w (u+1) = w u - bit (wprec w m u) → m (u+1) = 0 → x < w (u+1))
    (top : c ≤ w 0) :
    ∀ t ≤ τ, w t ≤ c → r < wprec w m t → ∃ t' ≤ t, w t' = c ∧ r < wprec w m t' := by
  intro t
  induction t with
  | zero => intro _ le lt; exact ⟨0, le_rfl, le_antisymm le top, lt⟩
  | succ t ih =>
    intro ht le lt
    rcases le.eq_or_lt with eq | lt'
    · exact ⟨t+1, le_rfl, eq, lt⟩
    have fw := W.fus (t+1) (by omega)
    have fwt := W.fus t (by omega)
    rcases W.step t (by omega) with ⟨e, em⟩ | ⟨e, em⟩
    · have hle : w t ≤ c := by
        rw [e]; exact adjS fw fc lt'
      have pe : wprec w m t = wprec w m (t+1) := W.prec_succ (by omega) e em
      obtain ⟨t', h1, h2⟩ := ih (by omega) hle (by rw [pe]; exact lt)
      exact ⟨t', by omega, h2⟩
    · have xa := below t (by omega) e em
      have ga : EnxLimit.Grid (w (t+1)) (wprec w m t) := by
        rw [e]
        exact gSub (Splits.gridF fwt (by unfold wprec; omega)) (grid_bit _)
      have rK : r < wprec w m t := by
        by_contra! bad
        have st := gStep (gUp ga bad) (Splits.gridF fc hgt.le) lt'
        change w (t+1) + bit r ≤ c at st
        linarith
      have hle : w t ≤ c := by
        by_contra! bad
        have st := gStep ga (Splits.gridF fc (by omega)) lt'
        change w (t+1) + bit (wprec w m t) ≤ c at st
        rw [e] at st
        linarith
      obtain ⟨t', h1, h2⟩ := ih (by omega) hle rK
      exact ⟨t', by omega, h2⟩

/-- **Matching.** Every chart base is a base of the pure walk. -/
theorem matching {c x : ℕ → ℚ} {r : ℕ → ℕ} {p : ℕ} (W : PureWalk w m s) (C : Charts c x r p)
    (last_x : 0 < p → x (p-1) < w s) (last_c : 0 < p → w s ≤ c (p-1))
    (last_r : 0 < p → r (p-1) < wprec w m s) (first : 0 < p → c 0 ≤ w 0) :
    ∀ j < p, ∃ t ≤ s, w t = c j ∧ r j < wprec w m t := by
  have key : ∀ d, d < p → ∃ t ≤ s, w t = c (p-1-d) ∧ r (p-1-d) < wprec w m t := by
    intro d
    induction d with
    | zero =>
      intro hp
      have p0 : 0 < p := hp
      simp only [Nat.sub_zero]
      refine climb W (C.fus (p-1) (by omega)) (C.hgt (p-1) (by omega))
        (C.small (p-1) (by omega)) le_rfl ?_ ((C.le_zero (j := p-1) (by omega)).trans (first p0)) s le_rfl
        (last_c p0) (last_r p0)
      intro u hu _ _
      exact (last_x p0).trans_le (W.anti_le (by omega) le_rfl)
    | succ d ih =>
      intro hp
      obtain ⟨τ, hτ, wτ, rτ⟩ := ih (by omega)
      have j1 : p-1-(d+1)+1 = p-1-d := by omega
      have jp : p-1-(d+1)+1 < p := by omega
      rw [← j1] at wτ rτ
      have below : ∀ u < τ, w (u+1) = w u - bit (wprec w m u) → m (u+1) = 0 →
          x (p-1-(d+1)) < w (u+1) := by
        intro u hu _ m0
        rcases (show u+1 = τ ∨ u+1 < τ by omega) with eq | lt
        · exfalso
          subst eq
          have h1 := C.hgt _ jp
          rw [← wτ] at h1
          unfold wprec at rτ
          omega
        · have wl := W.anti lt hτ
          rw [wτ] at wl
          have sa := adjS (C.fus _ jp) (W.fus (u+1) (by omega)) wl
          exact (C.out _ jp).trans_le sa
      obtain ⟨t, ht, h1, h2⟩ := climb W (C.fus (p-1-(d+1)) (by omega))
        (C.hgt (p-1-(d+1)) (by omega)) (C.small (p-1-(d+1)) (by omega)) hτ below
        ((C.le_zero (j := p-1-(d+1)) (by omega)).trans (first (by omega))) τ le_rfl
        (by rw [wτ]; exact (C.dec _ jp).le) ((C.mono _ jp).trans_lt rτ)
      exact ⟨t, by omega, h1, h2⟩
  intro j hj
  have := key (p-1-j) (by omega)
  rwa [show p-1-(p-1-j) = j by omega] at this

/-! ## The leaf -/

/-- **Hypothesis, chart transport.** With `q' = 0`,
some strict prefix of `p` steps through the strict charts of `V` (the argument's
`V - b_{𝓛+σ}`) starts below `Y`, ends below `Z+1` (at `Z+1-b_{t₀+σ}`), its
innermost chart base is at least `Z` (alignment) and its innermost scale is
at most `t₀ = 𝓛 - p` ("all scales are at most t₀"). -/
def ChartTransport : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i → q = 0 →
  ∃ y e : ℚ, InteriorPrefix y p e ∧ y < Y ∧ e < Z + 1 ∧
    (0 < p → Z ≤ base (T^[p-1] y) ∧
      hmax (base (T^[p-1] y)) + 1 + idx (T^[p-1] y) ≤ L - p)

/-- **PureChartVisits** from the chart transport. -/
theorem pureChartVisits_proved (h : ChartTransport) : L_columncompare.PureChartVisits := by
  intro P v X V R Z Y b n l H p L q k s i f u q0
  obtain ⟨y, e, pre, yY, eZ, inner⟩ := h f u q0
  have lag := u.lag
  rw [q0] at lag
  obtain ⟨fb, _, pY⟩ := lag
  have Yc : Y = cellR b k := by simpa using pY.to_trace.at_end
  have fZ : IsFusible Z := by
    obtain ⟨B, hB, _⟩ := f.stage
    exact hB ▸ B.property.1
  obtain ⟨w, m, W, hw⟩ := walk_exists fb u.walk
  obtain ⟨ws, ms⟩ := ReferenceBit.cell_unique (W.fus s le_rfl) fZ
    ((hw s le_rfl).symm.trans u.walk.at_end)
  obtain ⟨w₀, _⟩ := ReferenceBit.cell_unique fb (W.fus 0 (Nat.zero_le _))
    (by simpa using hw 0 (Nat.zero_le _))
  have C := charts_of_prefix pre
  have M := matching W C
    (fun hp => by
      show T^[p-1+1] y - 1 < w s
      rw [Nat.sub_add_cancel hp, pre.to_trace.at_end, ws]
      linarith)
    (fun hp => by rw [ws]; exact (inner hp).1)
    (fun hp => by
      have := (inner hp).2
      have pc := u.prec
      show hmax (base (T^[p-1] y)) + 1 + idx (T^[p-1] y) < hmax (w s) + 1 + m s
      rw [ws, ms]
      omega)
    (fun hp => by
      show base (T^[0] y) ≤ w 0
      rw [← w₀]
      have lo : Theorem6.edge (base y) (idx y) < y := (edgeAt pre hp).lower
      have occ : IsFusible (base y) := (edgeAt pre hp).occupied
      have cb : base y + 1 ≤ Theorem6.edge (base y) (idx y) := (ReferenceBit.cell_bounds _ _).1
      have hb : cellR b k < b + gapOf b + 1 := (ReferenceBit.cell_bounds b k).2
      rw [Yc] at yY
      show base y ≤ b
      by_contra! bad
      have := adjS fb occ bad
      linarith)
  refine ⟨fun j => base (T^[p-1-j] y), ?_, ?_, ?_⟩
  · intro j j' hjj
    have hj : (j:ℕ) < j' := hjj
    have := j'.isLt
    exact C.lt_of_lt (show p-1-(j':ℕ) < p-1-(j:ℕ) by omega) (by omega)
  · intro j
    have := j.isLt
    exact C.fus _ (by omega)
  · intro j
    have := j.isLt
    obtain ⟨t, ht, wt, _⟩ := M (p-1-j) (by omega)
    refine ⟨t, ht, m t, ?_⟩
    rw [hw t ht, wt]

/-! ## Reduction of the transport to the lag datum and the scale bound -/

/-- **Hypothesis, lag datum.** The strict lag of `V - b_H`
ends at the cell `Z+1-b_{H-p}` (base `Z - b_{H-p}`, index zero). `Fixed.lag`
keeps only `∃ a i`. -/
def LagAtZ : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i → q = 0 →
  StrictLag (V - bit H) p (Z - bit (H-p)) 0

/-- **Hypothesis, innermost scale.** With `q' = 0` the innermost
strict chart of `V - b_H` has scale at most `t₀ = 𝓛 - p`. -/
def InnerScale : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i → q = 0 → 0 < p →
  hmax (base (T^[p-1] (V - bit H))) + 1 + idx (T^[p-1] (V - bit H)) ≤ L - p

theorem least_below {V : ℚ} {L H : ℕ} (gv : EnxLimit.Grid V L) (lh : L < H) :
    LeastGrid (V - bit H) H := by
  refine ⟨gSub (gUp gv lh.le) (grid_bit H), ?_⟩
  intro j hj g
  have g1 := gSub (gUp gv (by omega : L ≤ H-1)) (gUp g (by omega : j ≤ H-1))
  have e : V - (V - bit H) = 1 / 2^((H-1)+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ H)]
    unfold bit
    ring
  rw [e] at g1
  exact Splits.not_grid_half (H-1) g1

theorem chartTransport_of (h1 : LagAtZ) (h2 : InnerScale) : ChartTransport := by
  intro P v X V R Z Y b n l H p L q k s i f u q0
  have lag := h1 f u q0
  have LH : L < H := by have := u.length; have := f.deep; omega
  have least := least_below u.gv LH
  refine ⟨V - bit H, cellR (Z - bit (H-p)) 0, lag.2.2, ?_, ?_, ?_⟩
  · linarith [bit_pos H, u.order]
  · have : cellR (Z - bit (H-p)) 0 = Z - bit (H-p) + 1 := Theorem6.edge_zero _
    rw [this]; linarith [bit_pos (H-p)]
  · intro hp
    have sc := h2 f u q0 hp
    refine ⟨?_, sc⟩
    have C := charts_of_prefix lag.2.2
    have xs := C.pos (p-1) (by omega)
    change T^[p-1+1] (V - bit H) - 1 < base (T^[p-1] (V - bit H)) at xs
    rw [Nat.sub_add_cancel hp, lag.2.2.to_trace.at_end] at xs
    have e0 : cellR (Z - bit (H-p)) 0 = Z - bit (H-p) + 1 := Theorem6.edge_zero _
    rw [e0] at xs
    have ga : EnxLimit.Grid (Z - bit (H-p)) (H-p) := by
      rcases lag_reduced_depth lag least with ⟨_, g⟩ | ⟨bad, _⟩
      · exact g.1
      · omega
    have fc : IsFusible (base (T^[p-1] (V - bit H))) := C.fus (p-1) (by omega)
    have gc : EnxLimit.Grid (base (T^[p-1] (V - bit H))) (H-p) :=
      Splits.gridF fc (by have := u.length; have := f.deep; omega)
    have st := gStep ga gc (by linarith)
    change Z - bit (H-p) + bit (H-p) ≤ _ at st
    linarith

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_purechart

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_purechart.walk_exists
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_purechart.charts_of_prefix
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_purechart.climb
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_purechart.matching
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_purechart.pureChartVisits_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_purechart.chartTransport_of
