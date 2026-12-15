-- `WalkApi`: the single-column pure-step walk API.
module

public import Fusible.LeafCutCells
public import Fusible.LeafLowerEdge
public import Fusible.CShape

@[expose] public section

/-! # pure-step walks over pure cells

A pure cell is `𝒞(a,i) = cellR a i` over an occupied base `a`; its precision is its grid
`h(a)+1+i` (`hmax a + 1 + i`). One canonical step from a pure cell is a pure step
(`pure_step`): over a successor base it is a column move `𝒞(S b,n) ↦ 𝒞(b,n+1)` that keeps
the precision (no carry, `column_move`, `column_run`); over a limit base `y` it is a skip
`𝒞(y,n) ↦ 𝒞(y-b_M,0)`, `M = hmax y + 1 + n`, which raises the precision (`limit_move`).

Run facts (cells, precision, step count):
* `first_cell`: a floor-1 trace to a pure cell starts with a strict prefix to its first pure cell.
* `visit_unique`: two traces from one start ending over the same base end at the same step and index.
* `run_prec`: a run to a base on a grid no finer than the start precision does not lower precision.
* `run_marks`: a run from `b ≥ a+b_{f+1}` down to `a ∈ G_f` visits each occupied mark `a+b_j`,
  `f < j ≤ min(prec, h(a)+1)`, at a distinct earlier step, so it takes at least `J-f` steps.

Consumers: `firstCells_proved: Leaf_cutcells.FirstCells` (no hypothesis), and
`caseCut_of_core : CaseCutCore → Leaf_cutcells.CaseCut`, which derives `Z+1 ≤ R+ξ`
 from CaseCut's own stage conjunct by `Leaf_loweredge.stage_floor`.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkapi
open FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
noncomputable section

/-! ## Cells and precision -/

theorem cell_zero (a : ℚ) : cellR a 0 = a + 1 := Theorem6.edge_zero a

theorem cell_index_lt (a : ℚ) {m n : ℕ} (h : m < n) : cellR a m < cellR a n := by
  rw [ReferenceBit.cell_value, ReferenceBit.cell_value]
  have := bit_lt (show hmax a + 1 + m < hmax a + 1 + n by omega)
  linarith

theorem cell_index_inj {a : ℚ} {m n : ℕ} (h : cellR a m = cellR a n) : m = n := by
  rcases lt_trichotomy m n with lt | eq | gt
  · exact absurd h (cell_index_lt a lt).ne
  · exact eq
  · exact absurd h (cell_index_lt a gt).ne'

theorem T_cell_lt {a : ℚ} (fa : IsFusible a) (n : ℕ) : T (cellR a n) < a + 1 := by
  rw [T_cellR fa]
  have : 0 < gapOf a / 2 ^ n := by have := gapOf_pos a; positivity
  linarith

/-- The pure cell lies on its precision grid. -/
theorem cell_prec_grid {a : ℚ} (fa : IsFusible a) (i : ℕ) : EnxLimit.Grid (cellR a i) (hmax a + 1 + i) :=
  ReferenceBit.cell_grid fa i

private theorem succ_le_of_lt {x z : ℚ} (fx : IsFusible x) (fz : IsFusible z) (lt : x < z) :
    S x ≤ z := by
  by_contra! h
  exact (succ_eq fx).2 _ fz ⟨lt, h⟩

/-! ## Pure steps -/

/-- **Column move (no carry).** Over a successor base the base drops to its predecessor,
the index rises by one and the precision is unchanged. -/
theorem column_move {b : ℚ} (fb : IsFusible b) (n : ℕ) :
    T (cellR (S b) n) = cellR b (n+1) ∧ hmax (S b) + 1 + n = hmax b + 1 + (n+1) := by
  refine ⟨Distance.cell_succ_step fb n, ?_⟩
  have hh : hmax (S b) = hmax b + 1 := hmax_succ fb
  omega

private theorem iter_fusible {b : ℚ} (fb : IsFusible b) : ∀ s : ℕ, IsFusible (S^[s] b)
  | 0 => fb
  | s+1 => by
    rw [Function.iterate_succ_apply']
    exact (succ_eq (iter_fusible fb s)).1

/-- **Column run.** `s` column moves from `𝒞(S^s b, n)` reach `𝒞(b, n+s)` at constant precision. -/
theorem column_run {b : ℚ} (fb : IsFusible b) (s : ℕ) :
    ∀ n, T^[s] (cellR (S^[s] b) n) = cellR b (n+s) ∧ hmax (S^[s] b) + 1 + n = hmax b + 1 + (n+s) := by
  induction s with
  | zero => intro n; simp
  | succ s ih =>
    intro n
    have fc := iter_fusible fb s
    obtain ⟨mv, pr⟩ := column_move fc n
    obtain ⟨run, pr'⟩ := ih (n+1)
    have e1 : S^[s+1] b = S (S^[s] b) := Function.iterate_succ_apply' S s b
    have e2 : ∀ x, T^[s+1] x = T^[s] (T x) := fun x => Function.iterate_succ_apply T s x
    refine ⟨?_, ?_⟩
    · rw [e1, e2, mv, run, show n+1+s = n+(s+1) by omega]
    · rw [e1]; omega

/-- **Skip.** Over a limit base `y` the step lands at index zero on `y - b_M`, `M = hmax y + 1 + n`,
and the precision strictly rises. -/
theorem limit_move {y : ℚ} (fy : IsFusible y) (y0 : 0 < y) (ns : ¬ IsSucc y) (n : ℕ) :
    IsFusible (y - bit (hmax y + 1 + n)) ∧ T (cellR y n) = cellR (y - bit (hmax y + 1 + n)) 0 ∧
      hmax y + 1 + n < hmax (y - bit (hmax y + 1 + n)) + 1 + 0 := by
  have gy : EnxLimit.Grid y (hmax y + 1 + n) := Splits.gridF fy (by omega)
  have fz : IsFusible (y - bit (hmax y + 1 + n)) := limit_sub_grid fy y0 ns gy
  refine ⟨fz, ?_, ?_⟩
  · rw [T_cellR fy, cell_zero]
    have : gapOf y / 2 ^ n = bit (hmax y + 1 + n) := by
      unfold gapOf bit
      rw [div_div, ← pow_add]
    rw [this]; ring
  · by_contra! le
    have hz : hmax (y - bit (hmax y + 1 + n)) ≤ hmax y + n := by omega
    have gz := Splits.gridF fz hz
    have gy' : EnxLimit.Grid y (hmax y + n) := Splits.gridF fy (by omega)
    have diff := gSub gy' gz
    rw [show y - (y - bit (hmax y + 1 + n)) = 1 / 2 ^ (hmax y + n + 1) by
      unfold bit; rw [show hmax y + 1 + n = hmax y + n + 1 by omega]; ring] at diff
    exact Splits.not_grid_half _ diff

/-- **Pure step.** One canonical step from a pure cell is a pure cell over a lower occupied
base: a column move (same precision) or a skip (index zero, higher precision). -/
theorem pure_step {y : ℚ} (fy : IsFusible y) (y0 : 0 < y) (n : ℕ) :
    ∃ z k, IsFusible z ∧ z < y ∧ T (cellR y n) = cellR z k ∧
      ((y = S z ∧ k = n+1 ∧ hmax z + 1 + k = hmax y + 1 + n) ∨
       (¬ IsSucc y ∧ k = 0 ∧ hmax y + 1 + n < hmax z + 1 + k)) := by
  by_cases hs : IsSucc y
  · obtain ⟨b, fb, e⟩ := hs
    have ey : y = S b := e
    obtain ⟨mv, pr⟩ := column_move fb n
    refine ⟨b, n+1, fb, ?_, by rw [ey]; exact mv, .inl ⟨ey, rfl, by rw [ey]; omega⟩⟩
    rw [ey]; show b < b + gapOf b; linarith [gapOf_pos b]
  · obtain ⟨fz, mv, pr⟩ := limit_move fy y0 hs n
    exact ⟨_, 0, fz, sub_lt_self _ (bit_pos _), mv, .inr ⟨hs, rfl, pr⟩⟩

/-! ## Runs: cells, precision, step count -/

/-- Values before the end of a trace stay at or above its floor. -/
theorem trace_floor_before {f x z : ℚ} {d : ℕ} (w : CellTrace f x d z) :
    ∀ τ < d, f ≤ T^[τ] x := by
  induction w with
  | nil => intro τ h; omega
  | @step x d z h _ ih =>
    intro τ hτ
    cases τ with
    | zero => simpa using h
    | succ τ =>
      rw [Function.iterate_succ_apply]
      exact ih τ (by omega)

/-- A value below the floor of a trace that ends at or above its floor comes strictly later. -/
theorem after_trace {f x z : ℚ} {d e : ℕ} (w : CellTrace f x d z) (fz : f ≤ z)
    (below : T^[e] x < f) : d < e := by
  by_contra! le
  rcases le.lt_or_eq with lt | eq
  · exact absurd (trace_floor_before w e lt) (not_le.mpr below)
  · rw [eq, w.at_end] at below
    linarith

/-- The prefix of a trace is a trace. -/
theorem trace_prefix {f x z : ℚ} {t : ℕ} (w : CellTrace f x t z) :
    ∀ τ ≤ t, CellTrace f x τ (T^[τ] x) := by
  induction w with
  | nil x => intro τ h; rw [Nat.le_zero.mp h]; exact .nil _
  | @step x d z h _ ih =>
    intro τ hτ
    cases τ with
    | zero => exact .nil _
    | succ τ =>
      rw [Function.iterate_succ_apply]
      exact .step h (ih τ (by omega))

/-- **Visit uniqueness.** Two floor-1 traces from one start that end over the same occupied
base end at the same step and the same index. -/
theorem visit_unique {c a : ℚ} {s d m n : ℕ} (fa : IsFusible a)
    (w : CellTrace 1 c s (cellR a m)) (w' : CellTrace 1 c d (cellR a n)) : s = d ∧ m = n := by
  have key : ∀ {s d m n : ℕ}, CellTrace 1 c s (cellR a m) → CellTrace 1 c d (cellR a n) →
      ¬ d < s := by
    intro s d m n w w' lt
    have suf := PullBack.trace_suffix w d lt.le
    rw [w'.at_end] at suf
    have le := PullBack.trace_le_T suf (by omega)
    have := T_cell_lt fa n
    linarith [(ReferenceBit.cell_bounds a m).1]
  have sd : s = d := le_antisymm (not_lt.mp (key w w')) (not_lt.mp (key w' w))
  subst sd
  exact ⟨rfl, cell_index_inj (w.at_end.symm.trans w'.at_end)⟩

/-- **First pure cell.** A floor-1 trace to a pure cell over a base at least one starts with a
strict (interior) prefix to its first pure cell `𝒞(b,K)`, with `a ≤ b`. -/
theorem first_cell {y a : ℚ} {t m : ℕ} (fa : IsFusible a) (a1 : 1 ≤ a)
    (w : CellTrace 1 y t (cellR a m)) :
    ∃ q b K, q ≤ t ∧ IsFusible b ∧ a ≤ b ∧ InteriorPrefix y q (cellR b K) ∧
      CellTrace 1 (cellR b K) (t-q) (cellR a m) := by
  classical
  have ex : ∃ τ, τ ≤ t ∧ Bottom (T^[τ] y) := ⟨t, le_rfl, by rw [w.at_end]; exact cell_bottom fa m⟩
  obtain ⟨qt, bq⟩ := Nat.find_spec ex
  have qmin : ∀ s < Nat.find ex, ¬ (s ≤ t ∧ Bottom (T^[s] y)) := fun s hs => Nat.find_min ex hs
  set q := Nat.find ex with hq
  have two : (2:ℚ) ≤ cellR a m := by linarith [(ReferenceBit.cell_bounds a m).1]
  have w₂ := PullBack.trace_floor w two
  have pre := trace_prefix w₂ q qt
  have strict : InteriorPrefix y q (T^[q] y) :=
    Leaf_loweredge.trace_interior pre (fun s hs hb => qmin s hs ⟨by omega, hb⟩)
  obtain ⟨b, K, fb, eq⟩ := bottom_iff.mp bq
  have eq' : T^[q] y = cellR b K := eq
  have suf := PullBack.trace_suffix w q qt
  rw [eq'] at suf strict
  have ab : a ≤ b := ReferenceBit.cell_base_le fb fa
    (by linarith [PullBack.trace_le suf, (ReferenceBit.cell_bounds a m).1])
  exact ⟨q, b, K, qt, fb, ab, strict, suf⟩

/-- **Precision along a run.** If the target base lies on a grid no finer than the start
precision, a pure run does not lower precision. -/
theorem run_prec {b a : ℚ} {K s m k : ℕ} (fb : IsFusible b) (fa : IsFusible a)
    (ab : a ≤ b) (ga : EnxLimit.Grid a k) (cap : k ≤ hmax b + 1 + K)
    (run : CellTrace 1 (cellR b K) s (cellR a m)) : hmax b + 1 + K ≤ hmax a + 1 + m := by
  obtain ⟨d, m', path, pr, _⟩ := grid_visit_trace fa fb (nonneg fa) ab K k ga
    (by omega)
  obtain ⟨-, mm⟩ := visit_unique fa run (path.lower (by linarith [nonneg fa]))
  subst mm
  omega

/-- The occupied marks `a+b_j` above `a ∈ G_f`, `f < j ≤ h(a)+1`: rounding `S a` to grid `j`. -/
theorem mark_fusible {a : ℚ} (fa : IsFusible a) {f j : ℕ} (ga : EnxLimit.Grid a f)
    (fj : f < j) (jh : j ≤ hmax a + 1) : IsFusible (a + bit j) := by
  have gap : gapOf a = bit (hmax a + 1) := rfl
  have le := bit_le jh
  refine Shape.rounded (g := S a) (B := a + bit j) (succ_eq fa).1
    (gAdd (gUp ga fj.le) (gPow j j le_rfl)) (by linarith [nonneg fa, bit_pos j]) ?_ ?_
  · show a + bit j - bit j < a + gapOf a
    linarith [gapOf_pos a]
  · show a + gapOf a < a + bit j + bit j
    linarith [bit_pos j]

/-- **Marks count.** A run from `𝒞(b,K)` with `b ≥ a+b_{f+1}` down to `𝒞(a,m)`, `a ∈ G_f`, visits
the marks `a+b_j` for `f < j ≤ J` (`J ≤ h(a)+1`, `J ≤ hmax b + 1 + K`) at strictly increasing
earlier steps, so it takes at least `J-f` steps. -/
theorem run_marks {b a : ℚ} {K s m f J : ℕ} (fb : IsFusible b) (fa : IsFusible a)
    (ga : EnxLimit.Grid a f) (top : a + bit (f+1) ≤ b) (Ja : J ≤ hmax a + 1)
    (JK : J ≤ hmax b + 1 + K) (run : T^[s] (cellR b K) = cellR a m) : J - f ≤ s := by
  rcases Nat.lt_or_ge f J with fJ | Jf
  swap
  · omega
  have markLe : ∀ j, f < j → a + bit j ≤ b := fun j fj => by
    have := bit_le (show f+1 ≤ j by omega); linarith
  have visit : ∀ j, f < j → j ≤ J → ∃ d n', CellTrace (a + bit j + 1) (cellR b K) d
      (cellR (a + bit j) n') := fun j fj jJ => by
    obtain ⟨d, n', w, _, _⟩ := grid_visit_trace (mark_fusible fa ga fj (by omega)) fb
      (by linarith [nonneg fa, bit_pos j]) (markLe j fj) K j (gAdd (gUp ga fj.le) (gPow j j le_rfl))
      (by omega)
    exact ⟨d, n', w⟩
  -- Each later mark is visited strictly later.
  have order : ∀ i, f+1+i ≤ J → ∀ d n', CellTrace (a + bit (f+1+i) + 1) (cellR b K) d
      (cellR (a + bit (f+1+i)) n') → i ≤ d := by
    intro i
    induction i with
    | zero => intro _ _ _ _; omega
    | succ i ih =>
      intro hJ d n' w
      obtain ⟨d0, n0, w₀⟩ := visit (f+1+i) (by omega) (by omega)
      have i0 := ih (by omega) d0 n0 w₀
      have fm := mark_fusible fa ga (show f < f+1+i by omega) (by omega)
      have fm' := mark_fusible fa ga (show f < f+1+(i+1) by omega) (by omega)
      have lt : a + bit (f+1+(i+1)) < a + bit (f+1+i) := by
        have := bit_lt (show f+1+i < f+1+(i+1) by omega); linarith
      have sl := succ_le_of_lt fm' fm lt
      have at_d := w.at_end
      have below : T^[d] (cellR b K) < a + bit (f+1+i) + 1 := by
        rw [at_d]; linarith [(ReferenceBit.cell_bounds (a + bit (f+1+(i+1))) n').2]
      have := after_trace w₀ (ReferenceBit.cell_bounds _ n0).1 below
      omega
  obtain ⟨dJ, nJ, wJ⟩ := visit J fJ le_rfl
  have iJ := order (J - (f+1)) (by omega) dJ nJ (by
    rw [show f+1+(J-(f+1)) = J by omega]; exact wJ)
  have fmJ := mark_fusible fa ga fJ Ja
  have sa := succ_le_of_lt fa fmJ (by linarith [bit_pos J])
  have below : T^[s] (cellR b K) < a + bit J + 1 := by
    rw [run]; linarith [(ReferenceBit.cell_bounds a m).2]
  have := after_trace wJ (ReferenceBit.cell_bounds _ nJ).1 below
  omega

/-! ## Grids of the two prefix inputs -/

theorem least_of_grid {x : ℚ} {k : ℕ} (g : EnxLimit.Grid x k) : ∃ d, d ≤ k ∧ LeastGrid x d := by
  classical
  have ex : ∃ j, EnxLimit.Grid x j := ⟨k, g⟩
  exact ⟨Nat.find ex, Nat.find_min' ex g, Nat.find_spec ex, fun _ lt => Nat.find_min ex lt⟩

/-- `R = ref - θ` lies on the H-grid when θ is the tail. -/
theorem R_grid {C n K : ℕ} {P v F g θ X V : ℚ} (h : Tail C P v F g n θ X V K)
    (hθ : θ = Integration.tail P v g n) : EnxLimit.Grid (ref P v n - θ) (hmax g) := by
  subst hθ
  have fv : IsFusible v := h.failed.row.iv.1
  have wide := h.wide
  have base : EnxLimit.Grid (v+1-Integration.width v n) (hmax g) := by
    rw [Integration.width_eq]
    exact gSub (gAdd (Splits.gridF fv (by omega)) (gOne _)) (PullBack.grid_bit _ _ (by omega))
  have mult : EnxLimit.Grid (bit (hmax g) * ⌊Integration.offset P v n / bit (hmax g)⌋)
      (hmax g) := ⟨⌊Integration.offset P v n / bit (hmax g)⌋, by unfold bit; ring⟩
  have eq : ref P v n - Integration.tail P v g n = (v+1-Integration.width v n) +
      bit (hmax g) * ⌊Integration.offset P v n / bit (hmax g)⌋ := by
    unfold Integration.tail Integration.offset; ring
  rw [eq]
  exact gAdd base mult

/-! ## FirstCells -/

/-- **FirstCells, proved.** From the early meeting `VisitA` at the first pure source
base `a`: the first source cell is a translate `𝒞(a,0)` (else `p*+K₁ = d₁ ≤ q*+K_b ≤ q*+s+K₂`),
`f₁ = ν(a) = d₁-p*`, `q* < p*`, the second initial cell is `a+1+ρ` with `ρ > 0`, and `ρ < b_{f₁+1}`
(else the run from `b ≥ a+b_{f₁+1}` visits the marks `a+b_j` and breaks `s+K₂-K_b ≤ h(a)-f₁`). -/
theorem firstCells_proved : Leaf_cutcells.FirstCells := by
  intro C n K k l D P v F g θ X V ξ _ h hθ proper ξpos _ visit
  obtain ⟨Hk, gξ, _, ξθ, _⟩ := proper
  obtain ⟨a, i, m, p, t, lag, tr, m0, budget⟩ := visit
  have small := h.small
  have gVu : EnxLimit.Grid (V - bit (hmax g)) (hmax g) :=
    gSub h.Vgrid (PullBack.grid_bit _ _ le_rfl)
  have gR := R_grid h hθ
  have offξ : ¬ EnxLimit.Grid ξ (hmax g) := fun gx => by
    have := PositiveCommon.bit_le_of_grid gx ξpos
    linarith
  have gx : EnxLimit.Grid (V - bit (hmax g) + ξ) k := gAdd (gUp gVu Hk) gξ
  have gy : EnxLimit.Grid (ref P v n - θ + ξ) k := gAdd (gUp gR Hk) gξ
  obtain ⟨dx, dxk, lx⟩ := least_of_grid gx
  obtain ⟨dy, -, ly⟩ := least_of_grid gy
  -- the common depth d₁ = ν(ξ): ν(x) ≤ ν(y)
  have dxy : dx ≤ dy := by
    by_contra! lt
    have g1 : EnxLimit.Grid ξ (max dy (hmax g)) := by
      have := gSub (gUp ly.1 (le_max_left dy (hmax g))) (gUp gR (le_max_right dy (hmax g)))
      simpa using this
    have g2 : EnxLimit.Grid (V - bit (hmax g) + ξ) (max dy (hmax g)) :=
      gAdd (gUp gVu (le_max_right _ _)) g1
    have le := le_of_not_gt fun l2 => lx.2 _ l2 g2
    have dxH : dx ≤ hmax g := by omega
    have g3 := gSub (gUp lx.1 dxH) gVu
    exact offξ (by simpa using g3)
  obtain ⟨px, _⟩ := lag.2.2.grid lx
  have fa := lag.1
  have a1 := lag.2.1
  obtain ⟨q, b, Kb, qt, fb, ab, pre, suf⟩ := first_cell fa a1 tr
  obtain ⟨qy, lcy⟩ := pre.grid ly
  have cy : dy - q ≤ hmax b + 1 + Kb := le_of_not_gt fun lt => lcy.2 _ lt (cell_prec_grid fb Kb)
  have tp : t < p := by omega
  have ga : EnxLimit.Grid a (dx - p) := by
    rcases lag_reduced_depth lag lx with ⟨_, la⟩ | ⟨_, eq⟩
    · exact la.1
    · exact Splits.gridF fa (by omega)
  have runPrec := run_prec fb fa ab ga (by omega) suf
  rcases lag_reduced_depth lag lx with ⟨i0, la⟩ | ⟨_, eq⟩
  swap
  · exfalso
    omega
  subst i0
  have suf' : CellTrace 1 (cellR b Kb) (t-q) (cellR a m) := by simpa using suf
  have fh : dx - p ≤ hmax a := le_of_not_gt fun lt => la.2 _ lt (Splits.gridF fa le_rfl)
  refine ⟨a, cellR b Kb - a - 1, dx - p, p, q, lag, by convert pre using 1; ring, by omega,
    la.1, by omega, ?_, ?_⟩
  · have := PullBack.trace_le suf'
    have := cell_index_lt a m0
    rw [cell_zero] at this
    linarith
  · by_contra! hge
    have fM := mark_fusible fa la.1 (Nat.lt_succ_self (dx - p)) (by omega)
    have top : a + bit (dx - p + 1) ≤ b := ReferenceBit.cell_base_le fb fM (by linarith)
    have count := run_marks (J := min (hmax b + 1 + Kb) (hmax a + 1)) fb fa la.1 top
      (min_le_right _ _) (min_le_left _ _) suf'.at_end
    omega

/-! ## CaseCut: the stage floor conjunct -/

/-- CaseCut without its conjunct `Z+1 ≤ R+ξ`. Everything else is CaseCut verbatim:
the cut `C' = p*+j*`, the occupied `Z`, the stage of the lowered second input, and cases 1/2. -/
def CaseCutCore : Prop := ∀ {C n K k l D : ℕ} {P v F g θ X V ξ a ρ : ℚ} {f p q : ℕ},
  Integration.Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = Integration.tail P v g n →
  Integration.Proper θ ξ (hmax g) k → 0 < ξ → InfiniteLeftRank (V-bit (hmax g)+ξ) →
  Integration.VisitA (V-bit (hmax g)+ξ) (ref P v n-θ+ξ) →
  StrictLag (V-bit (hmax g)+ξ) p a 0 → InteriorPrefix (ref P v n-θ+ξ) q (a+1+ρ) → q < p →
  EnxLimit.Grid a f → p+f ≤ k → 0 < ρ → ρ < bit (f+1) →
  ∃ (Z : ℚ) (j : ℕ), IsFusible Z ∧ a < Z ∧ EnxLimit.Grid Z j ∧ j < f ∧ Z-a < bit j ∧
    (∃ b : OmegaBase, b.val = Z ∧
      OrderedOmegaDerivative b (ref P v n-θ+(ξ-bit p*(bit j-(Z-a))))) ∧
    ((hmax g ≤ p+j ∧ 0 ≤ ξ-bit p*(bit j-(Z-a)) ∧
        EnxLimit.Grid (ξ-bit p*(bit j-(Z-a))) (p+j) ∧
        InfiniteLeftRank (V-bit (hmax g)+(ξ-bit p*(bit j-(Z-a)))) ∧
        ∃ i, j = hmax Z+1+i ∧
          CellTrace 1 (V-bit (hmax g)+(ξ-bit p*(bit j-(Z-a)))) (p-1) (cellR Z i)) ∨
      (p+j = hmax g ∧ ξ = bit p*(bit j-(Z-a)) ∧ (∃ A i, StrictLag (V-bit (hmax g)) p A i) ∧
        ∃ b : OmegaBase, b.val = Z ∧ OrderedOmegaDerivative b V))

/-- **CaseCut from its core.** The lowered second input has stage at least `Z`,
so by the stage floor it is at least `Z+1`; the original second input is larger by `δ > 0`. -/
theorem caseCut_of_core (core : CaseCutCore) : Leaf_cutcells.CaseCut := by
  intro C n K k l D P v F g θ X V ξ a ρ f p q N h hθ pr ξp inf vis lag pre qp ga pf ρ0 ρb
  obtain ⟨Z, j, fZ, aZ, gZ, jf, sm, stage, cases⟩ :=
    core N h hθ pr ξp inf vis lag pre qp ga pf ρ0 ρb
  refine ⟨Z, j, fZ, aZ, gZ, jf, sm, ?_, stage, cases⟩
  obtain ⟨b, bZ, ord⟩ := stage
  obtain ⟨_, _, _, ξθ, _⟩ := pr
  have δpos : 0 < bit p * (bit j - (Z - a)) := mul_pos (bit_pos p) (by linarith)
  have below : ref P v n - θ + (ξ - bit p * (bit j - (Z - a))) ≤ P := by
    linarith [h.ref_lt]
  have fl := Leaf_loweredge.stage_floor h.failed.ih below ord
  rw [bZ] at fl
  linarith

/-- The `CutPull` leaf with FirstCells discharged: only `CaseCutCore` remains. -/
theorem cutCells_of_core (core : CaseCutCore) : L_cutpull.CutCells :=
  Leaf_cutcells.cutCells_proved firstCells_proved (caseCut_of_core core)

theorem makeCut_of_core (core : CaseCutCore) : Integration.MakeCut :=
  Leaf_cutcells.makeCut_proved firstCells_proved (caseCut_of_core core)

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkapi

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkapi.pure_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkapi.column_run
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkapi.visit_unique
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkapi.first_cell
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkapi.run_prec
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkapi.run_marks
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkapi.firstCells_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkapi.caseCut_of_core
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkapi.cutCells_of_core
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkapi.makeCut_of_core
