-- `ColumnCompare`: the slots PureMatch and RoofSteps
-- of `Integration`, each proved from one named walk hypothesis.
module

public import Fusible.Integration

@[expose] public section

/-!
* `visits_le`: distinct fusible bases, each reached by the actual walk at a step of
  a finite set `F`, number at most `#F` (the count behind "matching" and
  "at least n_s steps").
* `coarse_lt`: `M < D'` from the sum and alignment, using `0 < q'`.
* `roof_transition`: exactly one actual rounded roof moves, by `b_{j+1}`, at each
  transition `D' ≤ j < 𝓛`, from `PullBack.one_roof_moves`.
* `moveList`: the move list read off the actual V roundings; holds are proved,
  the successor/limit kind of each V move is supplied by the hypothesis.
* `pureMatch_proved`, `roofSteps_proved`: the two slots.

Open hypotheses (never axioms): `PureChartVisits` and
`RoofStages`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.L_columncompare
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Theorem6.GridCredit
open Integration (Fixed Column PureMatch RoofSteps up)
noncomputable section

variable {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ}

/-! ## Counting visits -/

/-- Distinct fusible bases, each the base of the cell the actual walk from `x`
reaches at some step in `F`, number at most `#F`. -/
theorem visits_le {x : ℚ} {ι : Type*} [Fintype ι] (F : Finset ℕ) (z : ι → ℚ)
    (inj : Function.Injective z) (fz : ∀ j, IsFusible (z j))
    (visit : ∀ j, ∃ t ∈ F, ∃ m, T^[t] x = cellR (z j) m) : Fintype.card ι ≤ F.card := by
  choose t ht m hm using visit
  have tinj : Function.Injective t := by
    intro j j' e
    have h : cellR (z j) (m j) = cellR (z j') (m j') := by rw [← hm, ← hm, e]
    exact inj (ReferenceBit.cell_unique (fz j) (fz j') h).1
  have h := Fintype.card_le_of_injective (fun j => (⟨t j, ht j⟩ : F))
    (fun j j' e => tinj (congrArg Subtype.val e))
  simpa using h

/-! ## Pure start -/

/-- **Hypothesis, pure-start chart matching.** If `q' = 0`, the
`p` strict charts of `V` carrying `b_{𝓛+σ}` have strictly
increasing fusible bases, and reading the pure walk of `Y = cellR b k`
backwards from `Z` matches each of them with a base that walk reaches within
its `s` steps. Only the conclusion of the matching is assumed;
the bounds `Z ≤ z₁`, `z_p ≤ b'` and the scale bookkeeping stay inside it. -/
def PureChartVisits : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i → q = 0 →
  ∃ z : Fin p → ℚ, StrictMono z ∧ (∀ j, IsFusible (z j)) ∧
    ∀ j, ∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR (z j) m

/-- **PureMatch** from the chart matching: `p ≤ s' + 1`. -/
theorem pureMatch_proved (h : PureChartVisits) : PureMatch := by
  intro P v X V R Z Y b n l H p L q k s i f u q0
  obtain ⟨z, mono, fz, visit⟩ := h f u q0
  have c := visits_le (x := cellR b k) (Finset.range (s+1)) z mono.injective fz
    (fun j => by
      obtain ⟨t, ts, m, e⟩ := visit j
      exact ⟨t, Finset.mem_range.2 (by omega), m, e⟩)
  simpa using c

/-! ## Rounded roofs -/

/-- Upward rounding on grid `j`: a grid-`j` point in `[x, x+b_j)`. -/
theorem up_bounds (x : ℚ) (j : ℕ) :
    EnxLimit.Grid (up x (bit j)) j ∧ x ≤ up x (bit j) ∧ up x (bit j) < x + bit j := by
  have w : (0:ℚ) < bit j := bit_pos j
  have w₀ : bit j ≠ 0 := w.ne'
  have e : bit j * (x / bit j) = x := by field_simp
  refine ⟨⟨⌈x / bit j⌉, ?_⟩, ?_, ?_⟩
  · unfold up Theorem6.bit
    ring
  · unfold up
    calc x = bit j * (x / bit j) := e.symm
      _ ≤ bit j * ⌈x / bit j⌉ := mul_le_mul_of_nonneg_left (Int.le_ceil _) w.le
  · unfold up
    calc bit j * ⌈x / bit j⌉ < bit j * (x / bit j + 1) :=
          mul_lt_mul_of_pos_left (Int.ceil_lt_add_one _) w
      _ = x + bit j := by rw [mul_add, e, mul_one]

/-- `M < D'`: with `0 < q'`, `Y` is not on grid `M = h(v)+1+n`.
Same alignment argument as `Integration.compare_column`. -/
theorem coarse_lt (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d) : hmax v+1+n < d := by
  apply lt_of_not_ge
  intro dm
  let M := hmax v+1+n
  have gy : EnxLimit.Grid Y M := gUp g.1 dm
  have gv : EnxLimit.Grid v M := Splits.gridF f.fv (by unfold M; omega)
  have top : Y < v+1 := u.upper.trans_lt f.top
  have step : Y+bit M ≤ v+1 := gStep gy (gAdd gv (gOne _)) top
  have wb : Integration.width v n = bit (hmax v+n+1) := by
    rw [Integration.width_eq, show hmax v+1+n = hmax v+n+1 by omega]
  have bot : Y = v+1-bit (hmax v+n+1) := by
    change Y+bit (hmax v+1+n) ≤ v+1 at step
    rw [← Integration.width_eq] at step
    linarith [u.lower]
  have occ : IsFusible (base Y) :=
    (base_spec (by linarith [infinite_left_rank_ge_two u.inf] : 1 ≤ Y)).1
  have head : Y = cellR (base Y) (idx Y) := by
    rw [bot]; exact (StageTransfer.bottom_reference_pure f.fv (by linarith [f.band]) n).1
  have one : 1 ≤ base Y := by
    rw [bot]; exact le_trans (by norm_num) (StageTransfer.bottom_reference_base_ge_two f.fv f.band n)
  have start : StrictLag Y 0 (base Y) (idx Y) :=
    ⟨occ,one,by rw [← head]; exact .nil _⟩
  exact pos.ne' (lag_unique u.lag start).1

/-- `c + Y` is on every grid `j ≥ D'`, `c = v+2g(v)-w`. -/
theorem sum_grid (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d) {j : ℕ} (dj : d ≤ j) :
    EnxLimit.Grid ((v+2*gapOf v-Integration.width v n)+Y) j := by
  let M := hmax v+1+n
  have lt := coarse_lt f u pos g
  have gv : EnxLimit.Grid v M := Splits.gridF f.fv (by unfold M; omega)
  have gm : EnxLimit.Grid (2*gapOf v) M := by
    rw [two_gapOf]; exact gUp (grid_bit _) (by unfold M; omega)
  have gw : EnxLimit.Grid (Integration.width v n) M := by
    rw [Integration.width_eq]; exact grid_bit _
  have c := gSub (gAdd gv gm) gw
  exact gAdd (gUp c (by unfold M; omega)) (gUp g.1 dj)

/-- **Exactly one roof moves** at the actual roundings:
for `D' ≤ j < 𝓛`, `U_j, V_j` (`U = X + b_l`) differ from `U_{j+1}, V_{j+1}`
in exactly one roof, by `b_{j+1}`. -/
theorem roof_transition (f : Fixed P v X V R Z n l H p)
    (u : Column X V R Z Y v b n l H p L q k s i) (pos : 0 < q) (g : LeastGrid Y d)
    {j : ℕ} (dj : d ≤ j) (jL : j + 1 ≤ L) :
    (up (X+bit l) (bit j) = up (X+bit l) (bit (j+1)) + bit (j+1) ∧
        up V (bit j) = up V (bit (j+1))) ∨
      (up (X+bit l) (bit j) = up (X+bit l) (bit (j+1)) ∧
        up V (bit j) = up V (bit (j+1)) + bit (j+1)) := by
  obtain ⟨gUj, Ujlo, Ujhi⟩ := up_bounds (X+bit l) j
  obtain ⟨gVj, Vjlo, Vjhi⟩ := up_bounds V j
  obtain ⟨gUk, Uklo, Ukhi⟩ := up_bounds (X+bit l) (j+1)
  obtain ⟨gVk, Vklo, Vkhi⟩ := up_bounds V (j+1)
  exact PullBack.one_roof_moves jL u.gu u.gv u.sum (sum_grid f u pos g dj)
    gUj Ujlo Ujhi gVj Vjlo Vjhi gUk Uklo Ukhi gVk Vklo Vkhi

/-- When the V roof changes between grids `j` and `j+1`, it drops by exactly `b_{j+1}`. -/
theorem v_moves (f : Fixed P v X V R Z n l H p)
    (u : Column X V R Z Y v b n l H p L q k s i) (pos : 0 < q) (g : LeastGrid Y d)
    {j : ℕ} (dj : d ≤ j) (jL : j + 1 ≤ L) (ne : up V (bit j) ≠ up V (bit (j+1))) :
    up V (bit j) = up V (bit (j+1)) + bit (j+1) := by
  rcases roof_transition f u pos g dj jL with ⟨_, same⟩ | ⟨_, move⟩
  · exact (ne same).elim
  · exact move

/-! ## The move list -/

open PullBack (RoofMove colAfter)

/-- The V-roof transition from grid `j` to `j+1`: a hold if the rounding is
unchanged, otherwise a successor or limit move as `succ j` says. -/
def moveAt (V : ℚ) (succ : ℕ → Bool) (j : ℕ) : RoofMove :=
  if up V (bit j) = up V (bit (j+1)) then .hold else if succ j then .succMove else .limMove

/-- The transitions `d, d+1, …, d+r-1`. -/
def moveList (V : ℚ) (succ : ℕ → Bool) (d r : ℕ) : List RoofMove :=
  (List.range' d r).map (moveAt V succ)

theorem colAfter_cons (c : ℕ) (m : RoofMove) (ms : List RoofMove) :
    colAfter c (m :: ms) = colAfter (if m = .succMove then c else c+1) ms := by
  cases m <;> rfl

/-- **Hypothesis, roof stages and walk visits.** For the
transitions `D' ≤ j < 𝓛` (rounding `V_j` on grid `j`):
* the effective column `C` ends at `t₀ = 𝓛 - p`, grows by one
  at a hold, and at a V move stays (successor stage) or grows by
  one (limit stage) as `succ j` says;
* the successor-move targets `st j` (predecessor stages) strictly decrease and the
  `Y` walk reaches each strictly after step `t₀ ≤ s'` (in the last case, after the landing at `A₀ - b_{C₀+1}`);
* unless the comparison is in its final configuration (`D' = 𝓛`, `Z` a limit and `b'`
  on its finite successor run), at least `K' - C₀` steps come before step `t₀`, `K' = h(b')+1+k'`.
The one-roof rule, the hold columns' existence and the list are proved here, not assumed. -/
def RoofStages : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L →
  ∃ (C : ℕ → ℕ) (succ : ℕ → Bool) (st : ℕ → ℚ) (t₀ : ℕ),
    C L + p = L ∧
    (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → C (j+1) = C j + 1) ∧
    (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
      C (j+1) = if succ j then C j else C j + 1) ∧
    t₀ ≤ s ∧
    (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) → succ j →
      IsFusible (st j) ∧ ∃ t, t₀ < t ∧ t ≤ s ∧ ∃ m, T^[t] (cellR b k) = cellR (st j) m) ∧
    (∀ j j', d ≤ j → j < j' → j' < L →
      up V (bit j) = up V (bit (j+1)) + bit (j+1) → succ j →
      up V (bit j') = up V (bit (j'+1)) + bit (j'+1) → succ j' → st j' < st j) ∧
    (d < L ∨ ¬ (Limit Z ∧ ∃ j, b = S^[j] Z) → hmax b+1+k ≤ t₀ + C d)

/-- The column after the actual transitions. -/
theorem colAfter_moveList {V : ℚ} {succ : ℕ → Bool} {C : ℕ → ℕ} {d L : ℕ}
    (step : ∀ j, d ≤ j → j < L →
      C (j+1) = if moveAt V succ j = .succMove then C j else C j + 1) :
    ∀ r e, d ≤ e → e + r ≤ L → colAfter (C e) (moveList V succ e r) = C (e + r) := by
  intro r
  induction r with
  | zero => intro e _ _; rfl
  | succ r ih =>
    intro e de er
    have cons : moveList V succ e (r+1) = moveAt V succ e :: moveList V succ (e+1) r := rfl
    rw [cons, colAfter_cons, ← step e de (by omega), ih (e+1) (by omega) (by omega)]
    congr 1
    omega

theorem count_moveList (V : ℚ) (succ : ℕ → Bool) (d r : ℕ) :
    (moveList V succ d r).count .succMove =
      ((List.range' d r).filter (fun j => moveAt V succ j == .succMove)).length := by
  unfold moveList
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  rfl

/-- **RoofSteps** from the roof stages and visits. -/
theorem roofSteps_proved (h : RoofStages) : RoofSteps := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dl
  obtain ⟨C, succ, st, t₀, cL, hold, move, t0s, vis, anti, before⟩ := h f u pos g dl
  have step : ∀ j, d ≤ j → j < L →
      C (j+1) = if moveAt V succ j = .succMove then C j else C j + 1 := by
    intro j dj jL
    unfold moveAt
    by_cases same : up V (bit j) = up V (bit (j+1))
    · rw [if_pos same, hold j dj jL same]
      rfl
    · rw [if_neg same, move j dj jL (v_moves f u pos g dj jL same)]
      cases succ j <;> rfl
  let ms := moveList V succ d (L-d)
  have len : d + ms.length = L := by
    simp only [ms, moveList, List.length_map, List.length_range']
    omega
  have last : colAfter (C d) ms + p = L := by
    rw [colAfter_moveList step (L-d) d le_rfl (by omega), show d + (L-d) = L by omega]
    exact cL
  -- the successor moves reach distinct targets after step t₀
  let l' := (List.range' d (L-d)).filter (fun j => moveAt V succ j == .succMove)
  have mem : ∀ j ∈ l', d ≤ j ∧ j < L ∧
      up V (bit j) = up V (bit (j+1)) + bit (j+1) ∧ succ j = true := by
    intro j hj
    rw [List.mem_filter, List.mem_range'_1, beq_iff_eq] at hj
    obtain ⟨⟨dj, jL⟩, sm⟩ := hj
    have jL' : j < L := by omega
    unfold moveAt at sm
    by_cases same : up V (bit j) = up V (bit (j+1))
    · rw [if_pos same] at sm; cases sm
    · rw [if_neg same] at sm
      refine ⟨dj, jL', v_moves f u pos g dj jL' same, ?_⟩
      cases e : succ j
      · rw [e] at sm; cases sm
      · rfl
  have cnt : l'.toFinset.card ≤ (Finset.Ioc t₀ s).card := by
    have hv : ∀ x : l'.toFinset, ∃ t ∈ Finset.Ioc t₀ s, ∃ m,
        T^[t] (cellR b k) = cellR (st x.1) m := by
      intro x
      obtain ⟨dj, jL, mv, sc⟩ := mem x.1 (List.mem_toFinset.1 x.2)
      obtain ⟨_, t, lo, hi, m, e⟩ := vis x.1 dj jL mv sc
      exact ⟨t, Finset.mem_Ioc.2 ⟨lo, hi⟩, m, e⟩
    have inj : Function.Injective (fun x : l'.toFinset => st x.1) := by
      intro x y e
      obtain ⟨dx, xL, mx, sx⟩ := mem x.1 (List.mem_toFinset.1 x.2)
      obtain ⟨dy, yL, my, sy⟩ := mem y.1 (List.mem_toFinset.1 y.2)
      apply Subtype.ext
      rcases lt_trichotomy x.1 y.1 with lt | eq | gt
      · exact ((anti _ _ dx lt yL mx sx my sy).ne e.symm).elim
      · exact eq
      · exact ((anti _ _ dy gt xL my sy mx sx).ne e).elim
    have fus : ∀ x : l'.toFinset, IsFusible (st x.1) := by
      intro x
      obtain ⟨dj, jL, mv, sc⟩ := mem x.1 (List.mem_toFinset.1 x.2)
      exact (vis x.1 dj jL mv sc).1
    have c := visits_le (x := cellR b k) (Finset.Ioc t₀ s) _ inj fus hv
    rwa [Fintype.card_coe] at c
  have nodup : l'.Nodup := List.Nodup.filter _ List.nodup_range'
  have count : ms.count .succMove ≤ s - t₀ := by
    have e1 : ms.count .succMove = l'.length := count_moveList V succ d (L-d)
    rw [e1, ← List.toFinset_card_of_nodup nodup]
    rwa [Nat.card_Ioc] at cnt
  refine ⟨ms, C d, len, last, fun cond => ?_⟩
  have b0 := before cond
  omega

end
end FusibleNumber.TheoremC.HeightBridge.EB.L_columncompare

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_columncompare.visits_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_columncompare.pureMatch_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_columncompare.up_bounds
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_columncompare.coarse_lt
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_columncompare.sum_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_columncompare.roof_transition
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_columncompare.v_moves
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_columncompare.colAfter_moveList
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_columncompare.count_moveList
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_columncompare.roofSteps_proved
