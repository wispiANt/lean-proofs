-- `LeafHighCross`: the leaf HighCross of `LeafHighPrice`.
module

public import Fusible.LeafHighPrice

@[expose] public section

/-!
The leaf `Leaf_highprice.HighCross` is the walk geometry: either payment (9)
applies, or the y' walk stops at a base z ≥ 7/4 that x' reaches with an index lead d ≥ 1 and
precision at least j − 1.

Everything is proved here from `Integration.Comparison`, except one thing the argument takes from
its context: the pay branch must deliver `IsFusible r` (payment (9) prices r), and `Comparison`
has no such field. `cross` therefore takes `IsFusible r` as an argument, exactly as
`Integration.MiddleR` does; the caller `Integration.infinite_case` has it as
`h.ref_fusible`. `highR_proved` closes the High slot in that corrected form.

Proof outline:
* `lag_depth` ("e' ≥ 4"): the strict step into y has a base above 3/2, so its
  precision is at least 6 and the least grid of y is at least 6.
* `x_shift`, `y_shift`: x', y' are pure cells; x' has precision at least j − 1 and its
  base a' is at least 7/4 ("by alignment").
* `first_stop`: the pure walk from any cell to its first base z ≤ g. Either it did
  not move, or it reached g itself by a successor step (index ≥ 1), or it landed below g by a
  limit step from a point on a grid that g does not lie on (`no_cross`: a limit landing never
  passes a point of a coarser grid; this is also "it cannot skip 7/4").
* Equality z = a' with m ≥ i' pays: through `Integration.Lead` (stopped
  synchronization) y visits a at a higher index; for a translated x the y walk visits a itself.
* Otherwise x' reaches z with an index lead: z lies on a grid coarser than x''s
  precision, so the x' walk cannot skip z and cannot land on it by a limit step. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highcross
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_lt)
open Integration (Comparison)
open StoppedSync (Counted)
open L_middle (Paid fusible_of_hmax_pos)
noncomputable section

/-! ### Grids -/

theorem grid_74 {n : ℕ} (h : 2 ≤ n) : EnxLimit.Grid (7/4 : ℚ) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨7 * 2 ^ m, ?_⟩
  rw [div_eq_div_iff (by norm_num) (by positivity)]
  push_cast
  ring

/-- Removing the last binary digit of a point of least grid e leaves a point of grid e − 1. -/
theorem grid_sub_bit {x : ℚ} {e : ℕ} (g : LeastGrid x e) (e1 : 1 ≤ e) :
    EnxLimit.Grid (x - bit e) (e - 1) := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨X, hX⟩ := g.1
  rw [Nat.add_sub_cancel]
  rcases Int.even_or_odd X with ⟨Y, hY⟩ | ⟨Y, hY⟩
  · exfalso
    apply g.2 e (by omega)
    refine ⟨Y, ?_⟩
    rw [hX, hY, div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    ring
  · refine ⟨Y, ?_⟩
    rw [hX, hY]
    unfold bit
    rw [div_sub_div_same, div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    ring

/-- A limit landing z = c − b_P from c on grid P − 1: z lies on grid P. -/
theorem grid_land {z : ℚ} {P : ℕ} (gc : EnxLimit.Grid (z + bit P) (P-1)) : EnxLimit.Grid z P := by
  have h := gSub (gUp gc (Nat.sub_le P 1)) (gPow P P le_rfl)
  rwa [show z + bit P - 1 / 2 ^ P = z by unfold bit; ring] at h

/-- A limit landing never passes a point of grid P − 1 ("it cannot skip 7/4"). -/
theorem no_cross {w z : ℚ} {P : ℕ} (P1 : 1 ≤ P) (gw : EnxLimit.Grid w (P-1))
    (gc : EnxLimit.Grid (z + bit P) (P-1)) (lt : w < z + bit P) : w < z := by
  have st := gStep gw gc lt
  obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
  have e := Theorem6.bit_succ P'
  have pos := bit_pos (P' + 1)
  change w + bit (P' + 1 - 1) ≤ z + bit (P' + 1) at st
  rw [Nat.add_sub_cancel] at st
  linarith

/-- No fusible point lies strictly inside a successor gap. -/
theorem succ_le {u v : ℚ} (fu : IsFusible u) (fv : IsFusible v) (lt : u < v) : S u ≤ v := by
  by_contra! h
  exact (succ_eq fu).2 v fv ⟨lt, h⟩

/-! ### Walks -/

theorem counted_zero {z c : ℚ} {m n L : ℕ} (w : Counted z m c n 0 L) : z = c ∧ m = n := by
  cases w
  exact ⟨rfl, rfl⟩

/-- Two prefixes of one trace: the longer one ends strictly lower. -/
theorem trace_after {f x u : ℚ} {d : ℕ} (f1 : 1 ≤ f) (wu : CellTrace f x d u) :
    ∀ {e : ℕ} {v : ℚ}, CellTrace f x e v → d < e → v < u := by
  induction wu with
  | nil x =>
    intro e v wv de
    cases wv with
    | nil => omega
    | step h tail =>
      exact (Leaf_middlewalk.trace_le tail f1).trans_lt (TheoremC.T_lt (by linarith))
  | step h tail ih =>
    intro e v wv de
    cases wv with
    | nil => omega
    | step h' tail' => exact ih tail' (by omega)

/-- The pure walk from the cell (c, n) to its first base z ≤ g, after d steps.
It keeps every earlier cell above g + 1, and its precision never drops. Either it did not
move; or it reached g by a successor step (index ≥ 1); or it landed by a limit step from the
point z + b_P (on grid P − 1, above g) at index 0, where P is at least the start precision. -/
def FirstStop (g c : ℚ) (n : ℕ) : Prop :=
  ∃ z m d L, Counted z m c n d L ∧ z ≤ g ∧ hmax c + 1 + n ≤ hmax z + 1 + m ∧
    (∀ τ < d, g + 1 < T^[τ] (cellR c n)) ∧
    (d = 0 ∨ (z = g ∧ 1 ≤ m) ∨
      (m = 0 ∧ ∃ P, hmax c + 1 + n ≤ P ∧ 1 ≤ P ∧ EnxLimit.Grid (z + bit P) (P-1) ∧ g < z + bit P))

theorem first_stop_aux {g : ℚ} (fg : IsFusible g) (g1 : 1 ≤ g) (s : {y : ℚ // IsFusible y}) :
    1 ≤ s.val → ∀ n : ℕ, FirstStop g s.val n := by
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro c1 n
    by_cases cg : s.val ≤ g
    · exact ⟨s.val, n, 0, 0, .stop s.property c1, cg, le_rfl,
        fun τ h => absurd h (Nat.not_lt_zero _), Or.inl rfl⟩
    replace cg : g < s.val := not_le.mp cg
    by_cases hs : IsSucc s.val
    · obtain ⟨b, fb, e⟩ := hs
      have hS : s.val = S b := e
      have bg : g ≤ b := by
        by_contra! bad
        exact (succ_eq fb).2 _ fg ⟨bad, by change g < b + gapOf b; rw [← e]; exact cg⟩
      have b1 : 1 ≤ b := g1.trans bg
      have blt : b < s.val := by rw [hS]; unfold S; linarith [gapOf_pos b]
      have r : FirstStop g b (n+1) := rec ⟨b, fb⟩ blt b1 (n+1)
      obtain ⟨z, m, d, L, w, zg, pr, fst, cs⟩ := r
      have hh : hmax (S b) = hmax b + 1 := hmax_succ fb
      refine ⟨z, m, d+1, L, ?_, zg, ?_, ?_, ?_⟩
      · rw [hS]; exact .succ fb b1 w
      · rw [hS, hh]; omega
      · intro τ hτ
        rcases τ with _ | τ
        · exact lt_of_lt_of_le (by linarith) (ReferenceBit.cell_bounds s.val n).1
        · rw [Function.iterate_succ_apply, hS, ReferenceBit.successor_move fb]
          exact fst τ (by omega)
      · rcases cs with d0 | ⟨zg', m1⟩ | ⟨m0, P, hP, P1, gP, gl⟩
        · subst d0
          obtain ⟨e1, e2⟩ := counted_zero w
          exact Or.inr (Or.inl ⟨le_antisymm zg (by rw [e1]; exact bg), by omega⟩)
        · exact Or.inr (Or.inl ⟨zg', m1⟩)
        · refine Or.inr (Or.inr ⟨m0, P, ?_, P1, gP, gl⟩)
          rw [hS, hh]; omega
    · have gs : EnxLimit.Grid s.val (hmax s.val + n) := Splits.gridF s.property (by omega)
      have step1 : (1 : ℚ) + bit (hmax s.val + n) ≤ s.val := gStep (gOne _) gs (by linarith)
      have bs := Theorem6.bit_succ (hmax s.val + n)
      have bp := bit_pos (hmax s.val + n)
      have lo : 1 ≤ s.val - bit (hmax s.val + n + 1) := by linarith
      have fl : IsFusible (s.val - bit (hmax s.val + n + 1)) :=
        limit_sub_grid s.property (by linarith) hs (Splits.gridF s.property (by omega))
      have r : FirstStop g (s.val - bit (hmax s.val + n + 1)) 0 :=
        rec ⟨_, fl⟩ (sub_lt_self _ (bit_pos _)) lo 0
      obtain ⟨z, m, d, L, w, zg, pr, fst, cs⟩ := r
      have lh := Leaf_highprice.landing_height s.property n fl
      refine ⟨z, m, d+1, L+1, .lim s.property hs lo w, zg, by omega, ?_, ?_⟩
      · intro τ hτ
        rcases τ with _ | τ
        · exact lt_of_lt_of_le (by linarith) (ReferenceBit.cell_bounds s.val n).1
        · rw [Function.iterate_succ_apply, StoppedSync.landing s.property]
          exact fst τ (by omega)
      · rcases cs with d0 | ⟨zg', m1⟩ | ⟨m0, P, hP, P1, gP, gl⟩
        · subst d0
          obtain ⟨e1, e2⟩ := counted_zero w
          refine Or.inr (Or.inr ⟨e2, hmax s.val + n + 1, by omega, by omega, ?_, ?_⟩)
          · rw [e1, sub_add_cancel]; exact Splits.gridF s.property (by omega)
          · rw [e1, sub_add_cancel]; exact cg
        · exact Or.inr (Or.inl ⟨zg', m1⟩)
        · exact Or.inr (Or.inr ⟨m0, P, by omega, P1, gP, gl⟩)

theorem first_stop {g c : ℚ} (fg : IsFusible g) (g1 : 1 ≤ g) (fc : IsFusible c) (c1 : 1 ≤ c)
    (n : ℕ) : FirstStop g c n :=
  first_stop_aux fg g1 ⟨c, fc⟩ c1 n

/-! ### The shifted cells -/

/-- The point T-before y has a base above 3/2, so the least grid of y is at least 6
("a strict image above 2 is interior to a partner interval of scale at least 3"). -/
theorem below_base {x : ℚ} (one : 1 ≤ x) : T x < base x + 1 := by
  have upper := (strip_spec one).2.2.2.2.2
  change x < (base x+gapOf (base x))+1-((base x+gapOf (base x))-base x)/2^(idx x+1) at upper
  rw [add_sub_cancel_left,pow_succ,← div_div] at upper
  unfold T partner
  rw [add_sub_cancel_left]
  ring_nf at upper ⊢
  linarith

theorem lag_depth {r b : ℚ} {q k N : ℕ} (lr : StrictLag r q b k) (gr : LeastGrid r N)
    (q1 : 1 ≤ q) (hb : 3/2 ≤ b) : 6 ≤ N - q := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have pre := (StrictCharts.split (p := q') (d := 1) lr.2.2).1
  obtain ⟨-, gv⟩ := pre.grid gr
  obtain ⟨v2, nb⟩ := StrictCharts.first lr.2.2 (d := q') (by omega)
  have tick := (StrictProof.stripTick v2 nb gv.1).1
  have land : T (T^[q'] r) = cellR b k := by
    have h := lr.2.2.to_trace.at_end
    rwa [Function.iterate_succ_apply'] at h
  have below := below_base (show 1 ≤ T^[q'] r by linarith)
  rw [land] at below
  have fbase := (base_spec (show 1 ≤ T^[q'] r by linarith)).1
  have cb := (ReferenceBit.cell_bounds b k).1
  have h4 := Leaf_highprice.four_le_hmax fbase (by linarith)
  omega

/-- The last-tick shift of a pure cell: an index drop, or the erasure at a translate. -/
theorem shift_cases {a : ℚ} {i j : ℕ} (fa : IsFusible a) (a1 : 1 ≤ a)
    (g : LeastGrid (cellR a i) j) (jp : 0 < j) :
    (∃ i0, i = i0 + 1 ∧ j = hmax a + 1 + i ∧ cellR a i - bit j = cellR a i0) ∨
    (i = 0 ∧ LeastGrid a j ∧ j ≤ hmax a ∧ IsFusible (a - bit j) ∧ 1 ≤ a - bit j ∧
      cellR a i - bit j = cellR (a - bit j) 0) := by
  cases i with
  | succ i0 =>
    left
    have p := positive_depth fa i0
    have eq : j = hmax a+1+i0+1 :=
      le_antisymm (le_of_not_gt fun h => g.2 _ h p.1) (le_of_not_gt fun h => p.2 _ h g.1)
    refine ⟨i0, rfl, by omega, ?_⟩
    rw [eq, ReferenceBit.cell_width, add_sub_cancel_right]
  | zero =>
    right
    have gb := translate_depth.mp g
    have strict : 1 < a := lt_of_le_of_ne a1 fun eq => gb.2 0 jp (eq ▸ gOne 0)
    have lo : 1 ≤ a - bit j := by
      have cmp : 1 + bit j ≤ a := gStep (gOne _) gb.1 strict
      linarith
    have cap : j ≤ hmax a := le_of_not_gt fun lt => gb.2 _ lt (Splits.gridF fa le_rfl)
    obtain ⟨-, -, fa', -, -, -, -⟩ := counted_cell_erasure fa (by linarith) 0 j gb.1
      (by omega) (fun _ => gb.2)
    refine ⟨rfl, gb, cap, fa', lo, ?_⟩
    rw [show cellR a 0 = a+1 from Theorem6.edge_zero a,
      show cellR (a - bit j) 0 = a - bit j + 1 from Theorem6.edge_zero _]
    ring

/-- X': a pure cell (a', i') with a' ∈ [7/4, a] ("by alignment"), precision
h(a')+1+i' ≥ j − 1, and a' on the grid h(a')+i' one coarser than that precision. -/
theorem x_shift {a : ℚ} {i j : ℕ} (fa : IsFusible a) (ha : 7/4 ≤ a)
    (g : LeastGrid (cellR a i) j) (j5 : 5 ≤ j) :
    ∃ a' i', IsFusible a' ∧ 7/4 ≤ a' ∧ a' ≤ a ∧ cellR a i - bit j = cellR a' i' ∧
      j ≤ hmax a' + 1 + i' + 1 ∧ EnxLimit.Grid a' (hmax a' + i') ∧
      ((i = i' + 1 ∧ a' = a ∧ j = hmax a + 1 + i) ∨
       (i = 0 ∧ i' = 0 ∧ a' = a - bit j ∧ LeastGrid a j)) := by
  rcases shift_cases fa (by linarith) g (by omega) with ⟨i0, hi, hj, ex⟩ |
      ⟨hi, ga, -, fa', -, ex⟩
  · exact ⟨a, i0, fa, ha, le_rfl, ex, by omega, Splits.gridF fa (by omega), Or.inl ⟨hi, rfl, hj⟩⟩
  · have a74 : (7/4 : ℚ) < a := by
      rcases ha.eq_or_lt with e | lt
      · exfalso
        apply ga.2 2 (by omega)
        rw [← e]
        exact grid_74 le_rfl
      · exact lt
    have step : (7/4 : ℚ) + bit j ≤ a := gStep (grid_74 (by omega : 2 ≤ j)) ga.1 a74
    have lt' : a - bit j < a := sub_lt_self _ (bit_pos j)
    have jh : j ≤ hmax (a - bit j) + 1 := by
      by_contra! big
      have bl := bit_lt big
      exact (succ_eq fa').2 a fa ⟨lt', by
        change a < a - bit j + bit (hmax (a - bit j) + 1); linarith⟩
    exact ⟨a - bit j, 0, fa', by linarith, lt'.le, ex, by omega, Splits.gridF fa' (by omega),
      Or.inr ⟨hi, rfl, rfl, ga⟩⟩

/-- Y': a pure cell (b', n') with b' ≥ 7/4; at a translate y = b + 1 it is
b − b_{e'} at index 0, on grid e' − 1. -/
theorem y_shift {b : ℚ} {k e : ℕ} (fb : IsFusible b) (hb : 7/4 < b)
    (g : LeastGrid (cellR b k) e) (e2 : 2 ≤ e) :
    ∃ b' n', IsFusible b' ∧ 7/4 ≤ b' ∧ cellR b k - bit e = cellR b' n' ∧
      ((k = n' + 1 ∧ b' = b) ∨ (k = 0 ∧ n' = 0 ∧ b' = b - bit e ∧ EnxLimit.Grid b' (e - 1))) := by
  rcases shift_cases fb (by linarith) g (by omega) with ⟨i0, hk, -, ex⟩ |
      ⟨hk, gb, -, fb', -, ex⟩
  · exact ⟨b, i0, fb, hb.le, ex, Or.inl ⟨hk, rfl⟩⟩
  · have step : (7/4 : ℚ) + bit e ≤ b := gStep (grid_74 e2) gb.1 hb
    exact ⟨b - bit e, 0, fb', by linarith, ex, Or.inr ⟨hk, rfl, rfl, grid_sub_bit gb (by omega)⟩⟩

/-! ### The crossing -/

/-- The pay case at a visit of y to the base a itself. -/
theorem paid_at {r a : ℚ} {N p s m B : ℕ} (fa : IsFusible a) (tr : CellTrace 1 r s (cellR a m))
    (gB : LeastGrid (cellR a m) B) (jB : N - p ≤ B) (sB : N ≤ s + B) : Paid r a N p :=
  ⟨a, s, m, B, fa, tr, Or.inr ⟨rfl, gB⟩, jB, sB⟩

/-- **HighCross at one comparison**, given `IsFusible r` (which payment (9)
needs and `Comparison` does not carry). -/
theorem cross {P F r a b : ℚ} {N p q i k : ℕ} (c : Comparison P F r a b N p q i k)
    (fr : IsFusible r) (ab : a < b) (ha : 7/4 ≤ a) :
    (IsFusible r ∧ Paid r a N p) ∨
    ∃ (z b' : ℚ) (n' m d s t c : ℕ), 7/4 ≤ z ∧ 1 ≤ d ∧ 4 ≤ N - q ∧
      N - p ≤ hmax z + 1 + m + d + 1 ∧
      cellR b k - bit (N-q) = cellR b' n' ∧ Counted z m b' n' s c ∧
      CellTrace 1 (cellR a i - bit (N-p)) t (cellR z (m+d)) := by
  obtain ⟨fa, a1, -⟩ := c.lf
  obtain ⟨fb, b1, prefR⟩ := c.lr
  obtain ⟨pN, gx⟩ := lag_grid c.lf c.gf
  obtain ⟨qN, gy⟩ := lag_grid c.lr c.gr
  have pq := c.time
  have qN' := c.positive
  have e6 := lag_depth c.lr c.gr (by omega) (by linarith)
  have payN : ∀ s' B : ℕ, N - p ≤ B → N ≤ q + s' + B := fun s' B h => by omega
  obtain ⟨a', i', fa', a74, a'a, ex, jP, ga', xcase⟩ := x_shift fa ha gx (by omega)
  obtain ⟨b', n', fb', b74, ey, ycase⟩ := y_shift fb (by linarith) gy (by omega)
  obtain ⟨z, m, s, L, w, za, -, -, cs⟩ := first_stop fa' (by linarith) fb' (by linarith) n'
  by_cases hz : z = a'
  · -- y' reaches a' itself
    rw [hz] at w
    by_cases mi : m < i'
    · right
      refine ⟨a', b', n', m, i' - m, s, 0, L, a74, by omega, by omega, by omega, ey, w, ?_⟩
      rw [ex, show m + (i' - m) = i' by omega]
      exact .nil _
    · left
      refine ⟨fr, ?_⟩
      obtain ⟨t, J, yt, -, Jm⟩ := c.lead b' a' n' m s L fb' (by linarith) fa' (by linarith) ey w
      have ry : CellTrace 1 r (q + t) (cellR a' J) := prefR.to_trace.append (yt.lower (by norm_num))
      rcases xcase with ⟨hi, ha', hj⟩ | ⟨hi, hi', ha', ga⟩
      · -- positive i: y visits a at index J ≥ i
        obtain ⟨J0, rfl⟩ : ∃ J0, J = J0 + 1 := ⟨J - 1, by omega⟩
        rw [ha'] at ry
        have h1 : N - p ≤ hmax a + 1 + (J0 + 1) := by omega
        have h2 : N ≤ q + t + (hmax a + 1 + (J0 + 1)) := by omega
        exact paid_at fa ry (positive_depth fa J0) h1 h2
      · -- translated x: the y walk visits a itself, before it can reach a'
        obtain ⟨z2, m2, s2, L2, w₂, z2a, -, fst2, cs2⟩ := first_stop fa a1 fb b1 k
        have z2eq : z2 = a := by
          by_contra hne
          have lt : z2 < a := lt_of_le_of_ne z2a hne
          rcases cs2 with d0 | ⟨e, -⟩ | ⟨m0, P2, hP2, P21, gc, ac⟩
          · subst d0
            obtain ⟨e1, -⟩ := counted_zero w₂
            linarith
          · exact hne e
          · rw [m0] at w₂
            obtain ⟨fz2, -⟩ := Leaf_highprice.counted_fus w₂
            have Pj : P2 ≤ N - p := by
              by_contra! big
              have := no_cross P21 (gUp ga.1 (by omega)) gc ac
              linarith
            have gz2 : EnxLimit.Grid z2 (N - p) := gUp (grid_land gc) Pj
            have z2a' : z2 + bit (N - p) ≤ a := gStep gz2 ga.1 lt
            have wz := w₂.trace
            have Sa := succ_le fa' fa (by rw [ha']; exact sub_lt_self _ (bit_pos _))
            have cbJ := ReferenceBit.cell_bounds a' J
            rcases lt_trichotomy t s2 with h | h | h
            · have hf := fst2 t h
              rw [yt.at_end] at hf
              linarith
            · subst h
              have e := yt.at_end.symm.trans wz.at_end
              obtain ⟨-, hJ⟩ := ReferenceBit.cell_unique fa' fz2 e
              omega
            · have ta := trace_after (by norm_num) wz yt h
              have e0 : cellR z2 0 = z2 + 1 := Theorem6.edge_zero _
              linarith
        rw [z2eq] at w₂
        have ry2 : CellTrace 1 r (q + s2) (cellR a m2) :=
          prefR.to_trace.append ((w₂.trace).lower (by norm_num))
        have ja : N - p ≤ hmax a := by
          exact le_of_not_gt fun lt => ga.2 _ lt (Splits.gridF fa le_rfl)
        rcases m2 with _ | m2
        · exact paid_at fa ry2 (translate_depth.mpr ga) le_rfl (payN s2 _ le_rfl)
        · have h1 : N - p ≤ hmax a + 1 + (m2 + 1) :=
            (ja.trans (Nat.le_add_right _ 1)).trans (Nat.le_add_right _ _)
          exact paid_at fa ry2 (positive_depth fa m2) h1 (payN s2 _ h1)
  · -- y' lands strictly below a'
    have zlt : z < a' := lt_of_le_of_ne za hz
    obtain ⟨fz, z1⟩ := Leaf_highprice.counted_fus w
    have key : m = 0 ∧ EnxLimit.Grid z (hmax a' + i') ∧ 7/4 ≤ z := by
      rcases cs with d0 | ⟨e, -⟩ | ⟨m0, P, hP, P1, gc, ac⟩
      · subst d0
        obtain ⟨e1, e2⟩ := counted_zero w
        rcases ycase with ⟨-, hb'⟩ | ⟨-, hn', hb', gb'⟩
        · exfalso; rw [e1, hb'] at zlt; linarith
        · refine ⟨by omega, ?_, by rw [e1]; exact b74⟩
          rw [e1]
          exact gUp gb' (by omega)
      · exact absurd e hz
      · have h4 := Leaf_highprice.four_le_hmax fb' (by linarith)
        have Pa : P ≤ hmax a' + i' := by
          by_contra! big
          have := no_cross P1 (gUp ga' (by omega)) gc ac
          linarith
        refine ⟨m0, gUp (grid_land gc) Pa, ?_⟩
        exact (no_cross P1 (grid_74 (by omega)) gc (by linarith)).le
    obtain ⟨m0, gz, z74⟩ := key
    subst m0
    obtain ⟨z', m', s', L', w', z'z, pr', -, cs'⟩ := first_stop fz z1 fa' (by linarith) i'
    have reach : z' = z ∧ 1 ≤ m' := by
      rcases cs' with d0 | h | ⟨-, P', hP', P1', gc', ac'⟩
      · subst d0
        obtain ⟨e1, -⟩ := counted_zero w'
        exfalso; rw [e1] at z'z; linarith
      · exact h
      · exfalso
        have := no_cross P1' (gUp gz (by omega)) gc' ac'
        linarith
    obtain ⟨hz', m1⟩ := reach
    rw [hz'] at w' pr'
    right
    refine ⟨z, b', n', 0, m', s, s', L, z74, m1, by omega, by omega, ey, w, ?_⟩
    rw [ex, Nat.zero_add]
    exact (w'.trace).lower (by norm_num)

/-! ### The leaf and its consumer -/

/-- `Leaf_highprice.HighCross` with `IsFusible r` as a premise: the corrected type. -/
def HighCrossR : Prop := ∀ {P F r a b : ℚ} {N p q i k : ℕ},
  Comparison P F r a b N p q i k → IsFusible r → a < b → 7/4 ≤ a →
    (IsFusible r ∧ Paid r a N p) ∨
    ∃ (z b' : ℚ) (n' m d s t c : ℕ), 7/4 ≤ z ∧ 1 ≤ d ∧ 4 ≤ N - q ∧
      N - p ≤ hmax z + 1 + m + d + 1 ∧
      cellR b k - bit (N-q) = cellR b' n' ∧ Counted z m b' n' s c ∧
      CellTrace 1 (cellR a i - bit (N-p)) t (cellR z (m+d))

/-- The High slot with `IsFusible r` (as `Integration.MiddleR`); `infinite_case` has it
as `h.ref_fusible`. Weaker than `Integration.High`. -/
def HighR : Prop := ∀ {P F r a b : ℚ} {N p q i k : ℕ},
  Comparison P F r a b N p q i k → IsFusible r → a < b → 7/4 ≤ a → False

/-- The corrected leaf, with no open hypothesis. -/
theorem highCrossR_proved : HighCrossR := fun c fr ab ha => cross c fr ab ha

/-- The leaf as stated, for comparisons whose r is fusible. -/
theorem highCross_of_ref
    (ref : ∀ {P F r a b : ℚ} {N p q i k : ℕ}, Comparison P F r a b N p q i k → IsFusible r) :
    Leaf_highprice.HighCross :=
  fun c ab ha => cross c (ref c) ab ha

/-- The High slot as `Integration` states it, for comparisons whose r is fusible. -/
theorem high_of_ref
    (ref : ∀ {P F r a b : ℚ} {N p q i k : ℕ}, Comparison P F r a b N p q i k → IsFusible r) :
    Integration.High :=
  Leaf_highprice.high_of_cross (highCross_of_ref ref)

/-- The High slot in its corrected form, with no open hypothesis. The steps are
`Leaf_highprice.highStop_proved`, `Leaf_highwalk.highWalk_proved` and
`L_comparisonends.high_proved`, taken at one comparison. -/
theorem highR_proved : HighR := by
  intro P F r a b N p q i k c fr ab ha
  have pq := c.time
  have qN := c.positive
  have first := c.first
  rcases cross c fr ab ha with
      ⟨-, y, s, k', B, fy, visit, atVisit, enough, time⟩ |
      ⟨z, b', n', m, d, s, t, c', z74, d1, e4, jK, ey, w, wx⟩
  · have ff : IsFusible F := fusible_of_hmax_pos (by have := c.fail; omega)
    have pay := (StoppedSync.replacement c.ih ff c.fp c.f2 c.gf fr c.rp c.lf.1 c.lf.2.1 fy
      c.lf.2.2 visit atVisit enough time).1
    have := c.fail
    omega
  · obtain ⟨fz, z1⟩ := Leaf_highprice.counted_fus w
    obtain ⟨K5, hs⟩ := Leaf_highprice.approach w (by linarith)
    obtain ⟨D, J, l, it⟩ := counted_itinerary (C := 2) (by norm_num) fz (by push_cast; linarith) m
    have hl := Leaf_highprice.marked_count fz it z74
    obtain ⟨fx, xP⟩ := Leaf_highwalk.shifted_cell c.lf c.gf c.fp (by omega)
    obtain ⟨fy, yP⟩ := Leaf_highwalk.shifted_cell c.lr c.gr c.rp qN
    have wy : CellTrace 1 (cellR b k - bit (N-q)) s (cellR z m) := by
      rw [ey]; exact (w.trace).lower (by norm_num)
    have gain := Leaf_highwalk.stop_gain c.ih fx xP fy yP fz z1 wy wx it
    obtain ⟨K, hK⟩ : ∃ K, hmax z + 1 + m = K + 5 := ⟨hmax z + 1 + m - 5, by omega⟩
    rw [hK] at hs hl jK
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [show K+5-5 = K by omega, show K+5-2 = K+3 by omega] at hs
    rw [show K+5-2 = K+3 by omega, show K+5-3 = K+2 by omega] at hl
    have qp : q ≤ p + K + d + 3 := by omega
    nlinarith [Nat.zero_le (d*l)]

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highcross

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highcross.first_stop
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highcross.lag_depth
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highcross.x_shift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highcross.y_shift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highcross.cross
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highcross.highCrossR_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highcross.highCross_of_ref
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highcross.high_of_ref
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highcross.highR_proved
