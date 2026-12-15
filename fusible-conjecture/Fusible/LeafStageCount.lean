-- `LeafStageCount`: the hypothesis StageCount of `LeafStageColumns`
-- The marking and erasure counts are proved; the legal splits, the
-- U-roof hold and two sibling facts remain as named hypotheses.
module

public import Fusible.LeafStageColumns
public import Fusible.CShape
public import Fusible.WalkApi

@[expose] public section

/-!
`Leaf_stagecolumns.StageCount` asks, outside the final configuration, for a stage `z e`
with only limit moves before it, visited by the actual `Y` walk at a step `t ≤ s'` with
`K' ≤ t + C₀`, `K' = h(b')+1+k'`. Write `A₀ = z D'`, `h₀ = h(A₀)`, `C₀ = C D'`.

Proved here (no hypothesis):
* `marks_le`: a walk from `𝒞(b,K)` that reaches `𝒞(a,m)` takes at least as many steps as
  there are strictly decreasing occupied marks in `(a, b]` on grids at most its precision
  (each mark is visited at a distinct earlier step).
* the marks: `S^i A₀`, `1 ≤ i ≤ K'−h₀` ("visited on grid K'"), and
  `A₀+b_i`, `C₀ < i ≤ min(h₀,K')` (above every finite successor), giving `K'−C₀` steps.
* adjacency: `b'` either lies above every finite successor of `A₀` or on its run.
* the V move: when the U roof holds at `D'`, the roof excess forces V to
  drop by `b_{D'+1}`; a limit `A₀` then takes the limit branch, landing at `A₀ − b_{C₀+1}`.
* the erasure count: from `b' = S^j A₀` the walk keeps precision `K'` down to
  `A₀`, and erasure on grid `C₀+1` (`counted_cell_erasure`) takes `≥ K'−C₀` more steps.
* the final configuration: with no transition, `𝓛 = D'` and `A₀ = Z`.

Named hypotheses (each a `def … : Prop`, never an axiom):
* `SuccAbove` (legal split): infinite U floor or successor `A₀` puts
  `b'` above every finite successor of `A₀`.
* `LimitSplit` (legal split with ENX Lemma 2.15 on the U floor): a limit
  `A₀` with `C₀ < h₀`, `b'` above its successors, has `b' ≥ A₀ + b_{C₀+1}`.
* `UHold`: a finite U floor keeps the U roof at stage 1, so it
  does not move at `D'`.
* `StageGrid` (`LeafColumnResolves`'s piece): the effective column `C₀` resolves `A₀`.
* `StageVisits` (`LeafStageVisits`'s piece, from `LeafStageColumns`).
-/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagecount
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Integration (Fixed Column up)
open L_columncompare (up_bounds sum_grid)
open Leaf_stagecolumns (IsStages StageCount StageVisits visit_Z)
noncomputable section

/-! ## Walk helpers -/

/-! `LeafStageCount`: the local copies of WalkApi's `T_cell_lt`, `trace_floor_before`,
`after_trace`, `trace_prefix` and `mark_fusible` are removed (same statements; WalkApi imports into this
closure now). `succ_le_of_lt` and `iter_fusible` stay: WalkApi's copies are `private`. -/
open Leaf_walkapi (T_cell_lt trace_floor_before after_trace trace_prefix mark_fusible)

theorem succ_le_of_lt {x z : ℚ} (fx : IsFusible x) (fz : IsFusible z) (lt : x < z) :
    S x ≤ z := by
  by_contra! h
  exact (succ_eq fx).2 _ fz ⟨lt, h⟩

theorem iter_fusible {b : ℚ} (fb : IsFusible b) : ∀ s : ℕ, IsFusible (S^[s] b)
  | 0 => fb
  | s+1 => by
    rw [Function.iterate_succ_apply']
    exact (succ_eq (iter_fusible fb s)).1

theorem hmax_iter {a : ℚ} (fa : IsFusible a) : ∀ m : ℕ, hmax (S^[m] a) = hmax a + m
  | 0 => rfl
  | m+1 => by
    rw [Function.iterate_succ_apply']
    have h : hmax (S (S^[m] a)) = hmax (S^[m] a) + 1 := hmax_succ (iter_fusible fa m)
    rw [h, hmax_iter fa m]
    omega

/-- The finite successors of `a`: `S^m a = a + b_{h(a)} − b_{h(a)+m}`. -/
theorem iter_value {a : ℚ} (fa : IsFusible a) : ∀ m : ℕ, S^[m] a = a + bit (hmax a) - bit (hmax a + m)
  | 0 => by simp
  | m+1 => by
    rw [Function.iterate_succ_apply']
    have g : S (S^[m] a) = S^[m] a + bit (hmax (S^[m] a) + 1) := rfl
    rw [g, hmax_iter fa m, iter_value fa m, show hmax a + (m+1) = hmax a + m + 1 by omega]
    have := bit_succ (hmax a + m)
    linarith

theorem iter_lt_top {a : ℚ} (fa : IsFusible a) (m : ℕ) : S^[m] a < a + bit (hmax a) := by
  rw [iter_value fa m]; linarith [bit_pos (hmax a + m)]

theorem iter_strict {a : ℚ} (fa : IsFusible a) {m m' : ℕ} (h : m < m') : S^[m] a < S^[m'] a := by
  rw [iter_value fa m, iter_value fa m']
  have := bit_lt (show hmax a + m < hmax a + m' by omega)
  linarith

theorem iter_ge {a : ℚ} (fa : IsFusible a) (m : ℕ) : a ≤ S^[m] a := by
  rw [iter_value fa m]; linarith [bit_le (show hmax a ≤ hmax a + m by omega)]

theorem succ_grid {p : ℚ} (fp : IsFusible p) {j : ℕ} (g : EnxLimit.Grid (S p) j) :
    hmax p + 1 ≤ j := by
  by_contra! small
  have g' := gSub (gUp g (by omega : j ≤ hmax p)) (Splits.gridF fp le_rfl)
  rw [show S p - p = 1/2^(hmax p+1) by unfold S gapOf; ring] at g'
  exact Splits.not_grid_half _ g'

/-- A walk that visits `𝒞(a,m)` at step `t` has already finished any floor-`(a+1)` trace to a
cell over `a`: the next step drops below `a+1`. -/
theorem trace_le_visit {x a : ℚ} {d t m m' : ℕ} (fa : IsFusible a)
    (w : CellTrace (a+1) x d (cellR a m')) (h : T^[t] x = cellR a m) : d ≤ t := by
  have hb : T^[t+1] x < a + 1 := by
    rw [Function.iterate_succ_apply', h]; exact T_cell_lt fa m
  have := after_trace w (ReferenceBit.cell_bounds a m').1 hb
  omega

/-- A column run `𝒞(S^j a, n) ↦ … ↦ 𝒞(a, n+j)` as a trace above any floor `≤ a+1`. -/
theorem column_trace {a f : ℚ} (fa : IsFusible a) (fl : f ≤ a + 1) :
    ∀ j n, CellTrace f (cellR (S^[j] a) n) j (cellR a (n+j))
  | 0, n => by simp only [Function.iterate_zero, id, Nat.add_zero]; exact .nil _
  | j+1, n => by
    have fc := iter_fusible fa j
    refine .step ?_ ?_
    · linarith [(ReferenceBit.cell_bounds (S^[j+1] a) n).1, iter_ge fa (j+1)]
    · rw [Function.iterate_succ_apply', Distance.cell_succ_step fc n]
      have := column_trace fa fl j (n+1)
      rwa [show n+1+j = n+(j+1) by omega] at this

/-! ## The marking count -/

/-- **Marks count.** A walk from `𝒞(b,K)` reaching `𝒞(a,m)` at step `t` visits
each of `N` strictly decreasing occupied marks in `(a,b]`, each on a grid no finer than the
start precision `h(b)+1+K`, at a distinct earlier step; so `N ≤ t`. -/
theorem marks_le {b a : ℚ} {K t m N : ℕ} (fb : IsFusible b) (fa : IsFusible a) (c : ℕ → ℚ)
    (fc : ∀ i < N, IsFusible (c i)) (cb : ∀ i < N, c i ≤ b) (ac : ∀ i < N, a < c i)
    (dec : ∀ i, i + 1 < N → c (i+1) < c i)
    (gc : ∀ i < N, ∃ j, EnxLimit.Grid (c i) j ∧ j ≤ hmax b + 1 + K)
    (run : T^[t] (cellR b K) = cellR a m) : N ≤ t := by
  have visit : ∀ i < N, ∃ d n', CellTrace (c i + 1) (cellR b K) d (cellR (c i) n') := by
    intro i hi
    obtain ⟨j, gj, jK⟩ := gc i hi
    obtain ⟨d, n', w, _, _⟩ := grid_visit_trace (fc i hi) fb
      (by linarith [nonneg fa, ac i hi]) (cb i hi) K j gj (by omega)
    exact ⟨d, n', w⟩
  have order : ∀ i < N, ∀ d n', CellTrace (c i + 1) (cellR b K) d (cellR (c i) n') → i ≤ d := by
    intro i
    induction i with
    | zero => intros; omega
    | succ i ih =>
      intro hi d n' w
      obtain ⟨d0, n0, w₀⟩ := visit i (by omega)
      have i0 := ih (by omega) d0 n0 w₀
      have sl := succ_le_of_lt (fc (i+1) hi) (fc i (by omega)) (dec i hi)
      have below : T^[d] (cellR b K) < c i + 1 := by
        rw [w.at_end]; linarith [(ReferenceBit.cell_bounds (c (i+1)) n').2]
      have := after_trace w₀ (ReferenceBit.cell_bounds _ n0).1 below
      omega
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · omega
  obtain ⟨dN, nN, wN⟩ := visit (N-1) (by omega)
  have iN := order (N-1) (by omega) dN nN wN
  have sa := succ_le_of_lt fa (fc (N-1) (by omega)) (ac (N-1) (by omega))
  have below : T^[t] (cellR b K) < c (N-1) + 1 := by
    rw [run]; linarith [(ReferenceBit.cell_bounds a m).2]
  have := after_trace wN (ReferenceBit.cell_bounds _ nN).1 below
  omega

/-- **Count above the successor run.** If `b'` lies above every finite successor
of `A₀ ∈ G_{C₀}` (and above `A₀ + b_{C₀+1}` when `C₀ < h₀`), a walk from `𝒞(b',k')` reaching
`A₀` at step `t` has `K' ≤ t + C₀`: it visits `A₀ + b_i`, `C₀ < i ≤ min(h₀,K')`, then
`S^i A₀`, `K'−h₀ ≥ i ≥ 1`. -/
theorem count_above {b A : ℚ} {k t m C₀ : ℕ} (fb : IsFusible b) (fA : IsFusible A)
    (succ : ∀ j, S^[j] A ≤ b)
    (split : C₀ < hmax A → C₀ < hmax b + 1 + k → EnxLimit.Grid A C₀ ∧ A + bit (C₀+1) ≤ b)
    (run : T^[t] (cellR b k) = cellR A m) : hmax b + 1 + k ≤ t + C₀ := by
  set K := hmax b + 1 + k with hK
  set h₀ := hmax A with hh
  set N₂ := min h₀ K - C₀ with hN₂
  set N₁ := K - h₀ with hN₁
  let c : ℕ → ℚ := fun i => if i < N₂ then A + bit (C₀+1+i) else S^[N₂ + N₁ - i] A
  have top : ∀ i, i < N₂ → EnxLimit.Grid A C₀ ∧ A + bit (C₀+1) ≤ b := fun i hi =>
    split (by omega) (by omega)
  have key : N₂ + N₁ ≤ t := by
    refine marks_le fb fA c (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
      (fun i hi => ?_) (fun i hi => ?_) run
    · by_cases h : i < N₂
      · simp only [c, if_pos h]
        exact mark_fusible fA (top i h).1 (show C₀ < C₀+1+i by omega) (by omega)
      · simp only [c, if_neg h]; exact iter_fusible fA _
    · by_cases h : i < N₂
      · simp only [c, if_pos h]
        have := bit_le (show C₀+1 ≤ C₀+1+i by omega)
        linarith [(top i h).2]
      · simp only [c, if_neg h]; exact succ _
    · by_cases h : i < N₂
      · simp only [c, if_pos h]; linarith [bit_pos (C₀+1+i)]
      · simp only [c, if_neg h]
        have := iter_strict fA (show 0 < N₂ + N₁ - i by omega)
        simpa using this
    · by_cases h1 : i + 1 < N₂
      · simp only [c, if_pos h1, if_pos (show i < N₂ by omega)]
        have := bit_lt (show C₀+1+i < C₀+1+(i+1) by omega)
        linarith
      · by_cases h : i < N₂
        · simp only [c, if_neg h1, if_pos h]
          have := iter_lt_top fA (N₂ + N₁ - (i+1))
          have := bit_le (show C₀+1+i ≤ h₀ by omega)
          linarith
        · simp only [c, if_neg h1, if_neg h]
          exact iter_strict fA (by omega)
    · by_cases h : i < N₂
      · simp only [c, if_pos h]
        exact ⟨C₀+1+i, gAdd (gUp (top i h).1 (by omega)) (gPow _ _ le_rfl), by omega⟩
      · simp only [c, if_neg h]
        refine ⟨hmax (S^[N₂ + N₁ - i] A), Splits.gridF (iter_fusible fA _) le_rfl, ?_⟩
        rw [hmax_iter fA]
        omega
  omega

/-- **Erasure count.** From `b' = S^j A₀` over a limit `A₀ ∈ G_{C₀+1}`, a walk
reaching `A₀ − b_{C₀+1}` at step `t` has `K' ≤ t + C₀`: the column run keeps precision `K'`
down to `A₀`, and erasure on grid `C₀+1` takes at least `K'−C₀` further steps. -/
theorem count_erasure {A : ℚ} {j k t m C₀ : ℕ} (fA : IsFusible A) (A0 : 0 < A)
    (ns : ¬ IsSucc A) (gA : EnxLimit.Grid A (C₀+1))
    (run : T^[t] (cellR (S^[j] A) k) = cellR (A - bit (C₀+1)) m) :
    hmax (S^[j] A) + 1 + k ≤ t + C₀ := by
  rw [hmax_iter fA j]
  by_cases cap : C₀ + 1 ≤ hmax A + (k+j) + 1
  swap
  · omega
  obtain ⟨d, m', fA', w, -, -, cnt⟩ := counted_cell_erasure fA A0 (k+j) (C₀+1) gA cap
    (fun h => absurd h ns)
  have pre := column_trace fA (f := A - bit (C₀+1) + 1) (by linarith [bit_pos (C₀+1)]) j k
  have le := trace_le_visit fA' (pre.append w) run
  have := cnt ns
  omega

/-- Adjacency: above `a`, a fusible `b` lies above every finite successor of `a` or
on its successor run. -/
theorem on_run {a b : ℚ} (fa : IsFusible a) (fb : IsFusible b) (ab : a ≤ b)
    (h : ¬ ∀ j, S^[j] a ≤ b) : ∃ j, b = S^[j] a := by
  classical
  push Not at h
  obtain ⟨J, hJ, hmin⟩ : ∃ J, b < S^[J] a ∧ ∀ i < J, ¬ b < S^[i] a :=
    ⟨Nat.find h, Nat.find_spec h, fun i hi => Nat.find_min h hi⟩
  cases J with
  | zero => simp at hJ; linarith
  | succ J =>
    have le : S^[J] a ≤ b := not_lt.1 (hmin J (by omega))
    refine ⟨J, ?_⟩
    rcases le.lt_or_eq with lt | eq
    · exfalso
      rw [Function.iterate_succ_apply'] at hJ
      exact (succ_eq (iter_fusible fa J)).2 b fb ⟨lt, hJ⟩
    · exact eq.symm

/-! ## Roofs -/

variable {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ}

/-- **Exactly one roof moves.** If the U roof holds at `D'`, the
roof excess `U_j + V_j = c + Y + b_j` makes V drop by `b_{D'+1}`. -/
theorem v_moves (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d) (dL : d < L)
    (hold : up (X+bit l) (bit (d+1)) = up (X+bit l) (bit d)) :
    up V (bit d) = up V (bit (d+1)) + bit (d+1) := by
  obtain ⟨gU0, U0lo, U0hi⟩ := up_bounds (X+bit l) d
  obtain ⟨gV0, V0lo, V0hi⟩ := up_bounds V d
  obtain ⟨gU1, U1lo, U1hi⟩ := up_bounds (X+bit l) (d+1)
  obtain ⟨gV1, V1lo, V1hi⟩ := up_bounds V (d+1)
  have e0 := PullBack.roof_excess dL.le u.gu u.gv u.sum (sum_grid f u pos g le_rfl)
    gU0 U0lo U0hi gV0 V0lo V0hi
  have e1 := PullBack.roof_excess dL u.gu u.gv u.sum (sum_grid f u pos g (by omega))
    gU1 U1lo U1hi gV1 V1lo V1hi
  have b1 : bit d.succ = bit (d+1) := rfl
  have b2 := bit_succ d
  rw [b1] at e1
  linarith

/-- The top stage is `Z`: `V` lies on grid `𝓛`, so `V_𝓛 = V`, whose exact stage is `Z`. -/
theorem stage_top (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    {z : ℕ → ℚ} (hz : IsStages V d L z) (dL : d ≤ L) : z L = Z := by
  obtain ⟨B, hB, eB⟩ := hz L dL le_rfl
  obtain ⟨B', hB', eB'⟩ := f.stage
  rw [Leaf_roofstages.up_of_grid u.gv] at eB
  rw [← hB, ← hB']
  exact Leaf_roofstages.exact_stage_unique eB eB'

/-! ## Open hypotheses (named, never axioms)

The U floor at `D'` is the one-tick floor `U_{D'} − b_{D'}` of the rounded U roof
`U_{D'} = up (X+b_l) (b_{D'})`. -/

/-- **Hypothesis, legal split.** If the U floor at `D'` is infinite
(paired with `V_{D'}`), or `A₀` is a successor (the V floor at its predecessor stage paired
with the infinite U roof), `b'` lies above every finite successor of `A₀`. -/
def SuccAbove : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → ∀ z : ℕ → ℚ, IsStages V d L z →
  (InfiniteLeftRank (up (X+bit l) (bit d) - bit d) ∨ IsSucc (z d)) →
  ∀ j, S^[j] (z d) ≤ b

/-- **Hypothesis, legal split at `D'+1`.** For a limit `A₀` with
`C₀ < h₀`, when `b'` lies above its finite successors, the split
`Q = (V_{D'} + δ) + ((U_{D'} − b_{D'}) − δ)`, `δ = b_{D'+1}` (ENX Lemma 2.15 on the limit U
floor; the first arm ends on the translate of `A₀ + b_{C₀+1}`) gives `b' ≥ A₀ + b_{C₀+1}`. -/
def LimitSplit : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → ∀ (z : ℕ → ℚ) (C : ℕ → ℕ), IsStages V d L z →
  C L + p = L →
  (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → C (j+1) = C j + 1) →
  (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
    (z j = S (z (j+1)) ∧ C (j+1) = C j) ∨
    (Limit (z j) ∧ z (j+1) = z j - bit (C j + 1) ∧ C (j+1) = C j + 1)) →
  Limit (z d) → C d < hmax (z d) → (∀ j, S^[j] (z d) ≤ b) →
  z d + bit (C d + 1) ≤ b

/-- **Hypothesis, the U roof holds.** A finite U floor forces stage 1
of the U roof, which never moves: with a limit `A₀`, the U roof does not move at `D'`. -/
def UHold : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d < L → ∀ z : ℕ → ℚ, IsStages V d L z →
  ¬ InfiniteLeftRank (up (X+bit l) (bit d) - bit d) → Limit (z d) →
  up (X+bit l) (bit (d+1)) = up (X+bit l) (bit d)

/-- **Hypothesis, `LeafColumnResolves`'s piece.** The effective column `C₀` resolves the
initial stage: `A₀ ∈ G_{C₀}`. Stated for every column obeying the move rules, like
`StageCount` (those rules fix `C` on `[D',𝓛]`). -/
def StageGrid : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → ∀ (z : ℕ → ℚ) (C : ℕ → ℕ), IsStages V d L z →
  C L + p = L →
  (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → C (j+1) = C j + 1) →
  (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
    (z j = S (z (j+1)) ∧ C (j+1) = C j) ∨
    (Limit (z j) ∧ z (j+1) = z j - bit (C j + 1) ∧ C (j+1) = C j + 1)) →
  EnxLimit.Grid (z d) (C d)

/-! ## StageCount -/

/-- **StageCount** from the two legal splits, the U-roof hold, and the
sibling facts `StageGrid` (`LeafColumnResolves`) and `StageVisits` (`LeafStageVisits`). -/
theorem stageCount_of (above : SuccAbove) (split : LimitSplit) (uhold : UHold)
    (grid : StageGrid) (vis : StageVisits) : StageCount := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dL z C hz cL hold move fin
  have fb : IsFusible b := u.lag.1
  -- the stages are occupied and at least 1
  have occ : ∀ j, d ≤ j → j ≤ L → IsFusible (z j) ∧ 1 ≤ z j := fun j h1 h2 => by
    obtain ⟨B, hB, -⟩ := hz j h1 h2
    exact hB ▸ B.2
  -- every stage is visited within s' steps
  have visit : ∀ j, d ≤ j → j ≤ L → ∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR (z j) m := by
    intro j h1 h2
    by_cases e : z j = Z
    · rw [e]; exact visit_Z u
    · exact vis f u pos g dL z hz j h1 h2 e
  obtain ⟨fA, A1⟩ := occ d le_rfl dL
  have gA := grid f u pos g dL z C hz cL hold move
  -- b' ≥ A₀: the walk does not rise
  have Ab : z d ≤ b := by
    obtain ⟨t, ts, m, vt⟩ := visit d le_rfl dL
    have tr := ((trace_prefix u.walk t ts).lower (by norm_num : (1:ℚ) ≤ 2))
    have le := PullBack.trace_le tr
    rw [vt] at le
    exact ReferenceBit.cell_base_le fb fA
      (by linarith [(ReferenceBit.cell_bounds (z d) m).1])
  by_cases succ : ∀ j, S^[j] (z d) ≤ b
  · -- count the marks before A₀
    obtain ⟨t, ts, m, vt⟩ := visit d le_rfl dL
    refine ⟨d, le_rfl, dL, fun j h1 h2 => absurd h2 (by omega), t, ts, m, vt, ?_⟩
    refine count_above fb fA succ (fun lt _ => ⟨gA, ?_⟩) vt
    have ns : ¬ IsSucc (z d) := by
      rintro ⟨p0, fp0, e⟩
      rw [e] at gA lt
      have := succ_grid fp0 gA
      have hh : hmax (p0 + gapOf p0) = hmax p0 + 1 := hmax_succ fp0
      omega
    exact split f u pos g dL z C hz cL hold move ⟨fA, by linarith, ns⟩ lt succ
  · -- b' on the finite successor run of a limit A₀ with finite U floor
    obtain ⟨jr, hb⟩ := on_run fA fb Ab succ
    have nab : ¬ (InfiniteLeftRank (up (X+bit l) (bit d) - bit d) ∨ IsSucc (z d)) :=
      fun h => succ (above f u pos g dL z hz h)
    push Not at nab
    obtain ⟨nInf, ns⟩ := nab
    have lim : Limit (z d) := ⟨fA, by linarith, ns⟩
    rcases dL.lt_or_eq with dlt | deq
    swap
    · -- no transition: 𝓛 = D', A₀ = Z, the final configuration
      exfalso
      subst deq
      have zZ := stage_top f u hz le_rfl
      rw [zZ] at lim hb
      rcases fin with h | h
      · omega
      · exact h ⟨lim, jr, hb⟩
    have vm := v_moves f u pos g dlt (uhold f u pos g dlt z hz nInf lim)
    rcases move d le_rfl dlt vm with ⟨e, -⟩ | ⟨-, e, -⟩
    · exact absurd ⟨z (d+1), (occ (d+1) (by omega) dlt).1, e⟩ ns
    obtain ⟨t, ts, m, vt⟩ := visit (d+1) (by omega) dlt
    refine ⟨d+1, by omega, dlt, fun j h1 h2 => ?_, t, ts, m, vt, ?_⟩
    · rw [show j = d by omega]; exact ns
    rw [e] at vt
    subst hb
    exact count_erasure fA (by linarith) ns (gUp gA (by omega)) vt

#print axioms marks_le
#print axioms count_above
#print axioms count_erasure
#print axioms on_run
#print axioms v_moves
#print axioms stage_top
#print axioms stageCount_of
