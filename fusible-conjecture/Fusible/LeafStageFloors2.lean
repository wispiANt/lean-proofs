-- `LeafStageFloors2`: the three named hypotheses VFloorPred, UFloorLimit and
-- TranslateArm of `LeafLegalSplits`, proved outright.
module

public import Fusible.LeafLegalSplits
public import Fusible.LeafColumnResolves

@[expose] public section

/-!
Notation: `U = X + b_l`, `V_j = up V b_j`, `D' = d`, `α = z d` the exact stage of `V_{D'}`,
read through a ceiling core `c` of `V_{D'}` (lag `p`, terminal index `i`, effective column
`C₀ = clock − 1 = d − p − [i>0]`, `Leaf_stagemoves.col`).

* `vFloorPred_proved`: a successor stage `α = S y` leaves the floor
  `V_{D'} − b_{D'}` at stage at least `y`. The full tick is carried down the strict charts of
  `V_{D'}` (`carry_full`). Either it stops early on the bottom `C(β,m)` of a window, and then
  `α ≤ β` by adjacency (`α + 1 ≤ r < Sβ + 1` for the interior point `r` of that window); or it
  reaches `C(α,i) − b_{d−p}`, which is a cell of `y` (`i = 0`), a cell of `y` after one more
  strict step (`lowered`, `i > 0`), or the lower edge `C(α,i−1)` (`i > 0`, `d − p` exactly the
  index grid). In each case `lag_stage` reads the stage.
* `uFloorLimit_proved`: a finite U floor is not a successor. If U is not on grid
  `d`, U lies inside the floor's cell, so `U_{D'}` accumulates, its previous half tick is
  infinite, and so (previous tick, U > 2) is the floor: contradiction. If U is on grid `d`
  with least grid `E`: `E = d` makes the floor infinite (previous tick); `E < d` gives
  `h(U − b_d) = h(U) + 2(d−E) − 2 ≥ 2d − E > d` (one-tick height and closest-tick rank of the
  exact-Ω point U), so the floor, on grid `d`, is below its height grid and is not a successor.
* `translateArm_proved`: `C₀ < h(α)` forces `i = 0` (at positive index
  `C₀ ≥ h(α)+1`). The half tick `b_{d+1}` carried through the `p` strict charts (`carry_plus`)
  ends on `C(α,0) + b_{C₀+1} = (α + b_{C₀+1}) + 1`, the translate of `α + b_{C₀+1}`, occupied by
  rounding `Sα` (`α` on grid `C₀`, `C₀ + 1 ≤ h(α)`). `lag_stage` gives that exact stage.

No new objects are defined; the three statements are the `def`s of `Leaf_legalsplits`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagefloors2
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Integration (Fixed Column up)
open L_columncompare (up_bounds coarse_lt)
open Leaf_stagecolumns (IsStages roof_lt)
-- `Leaves9`: cell_low, cell_zero, cell_edge, gap_bit, bit_two from their owner
-- (LeafSucc, namespace Leaf_limitmove; LeafStageMoves de-duplicated).
open Leaf_limitmove (cell_low cell_zero cell_edge gap_bit bit_two)
open Leaf_stagemoves (bit_eq ind lowered clock_pos clock_eq col_eq core_at stage_eq)
open S3Core (CeilingCore clock)
noncomputable section

/-! ## Small grid facts -/

/-- Rounding `Sx` up one coarser grid step (verbatim from S3Transport's private
`grid_step_occupied'`): `x + b_k` is occupied for `x` on grid `k ≤ h(x)`. -/
theorem grid_step_fus {x : ℚ} {k : ℕ} (fx : IsFusible x)
    (g : EnxLimit.Grid x k) (cap : k ≤ hmax x) : IsFusible (x + bit k) := by
  have gg := gAdd g (gPow k k le_rfl)
  have b : gapOf x ≤ bit k := bit_le (by omega : k ≤ hmax x + 1)
  exact Shape.rounded (succ_eq fx).1 gg (by linarith [fx.nonneg, bit_pos k])
    (by change x + bit k - bit k < x + gapOf x; linarith [gapOf_pos x])
    (by change x + gapOf x < x + bit k + bit k; linarith [bit_pos k])

/-- `y − b_{m+1}` with `y` on grid `m` has least grid exactly `m+1`. -/
theorem least_sub_bit {y : ℚ} {m : ℕ} (gy : EnxLimit.Grid y m) :
    LeastGrid (y - bit (m+1)) (m+1) := by
  refine ⟨gSub (gUp gy (by omega)) (gPow _ _ le_rfl), fun j lt gj => ?_⟩
  have g' : EnxLimit.Grid (y - bit (m+1)) m := gUp gj (by omega)
  have h : EnxLimit.Grid (bit (m+1)) m := by
    have := gSub gy g'
    rwa [sub_sub_cancel] at this
  exact Splits.not_grid_half m h

/-- A cell `C(α,i0+1)` at positive index on grid `m` resolves its index: `h(α)+1+(i0+1) ≤ m`
(the argument of `Leaf_stagemoves.lowered`, with the grid named). -/
theorem cell_res {α : ℚ} {i0 m : ℕ} (fα : IsFusible α) (gC : EnxLimit.Grid (cellR α (i0+1)) m) :
    hmax α + 1 + (i0+1) ≤ m := by
  by_contra hlt
  obtain ⟨M, hM1, hM2, hM3⟩ : ∃ M, hmax α + 1 ≤ M ∧ m ≤ M ∧ M < hmax α + 1 + (i0+1) :=
    ⟨max (hmax α + 1) m, le_max_left _ _, le_max_right _ _, max_lt (by omega) (by omega)⟩
  have g1 : EnxLimit.Grid (α + gapOf α + 1) M := by
    rw [gap_bit]
    exact gAdd (gAdd (gUp (Splits.gridF fα le_rfl) (by omega)) (gPow _ _ (by omega))) (gOne _)
  have g2 : EnxLimit.Grid (bit (hmax α + 1 + (i0+1))) M := by
    have := gSub g1 (gUp gC hM2)
    rwa [← cell_low, sub_sub_cancel] at this
  rw [bit_eq, show hmax α + 1 + (i0+1) = (hmax α + (i0+1)) + 1 by ring] at g2
  exact Splits.not_grid_half _ (gUp g2 (by omega))

/-! ## One strict chart: a full tick down, a half tick up -/

/-- **A full tick inside one strict chart.** An interior point `q` on grid `g`, lowered by
`b_g`, either lands on the bottom `C(base q, idx q)` of its window, or stays interior in the
same window, where `T` doubles the displacement. -/
theorem full_inside {q : ℚ} {g : ℕ} (q2 : 2 ≤ q) (nb : ¬ Bottom q) (gq : EnxLimit.Grid q g) :
    EnxLimit.Grid (T q) (g-1) ∧ 2 ≤ g ∧
      (q - bit g = cellR (base q) (idx q) ∨
        (2 ≤ q - bit g ∧ ¬ Bottom (q - bit g) ∧ T (q - bit g) = T q - bit (g-1))) := by
  obtain ⟨hb, -, gT, -⟩ := StrictProof.stripTick q2 nb gq
  refine ⟨gT, by omega, ?_⟩
  obtain ⟨fx, x1, lo, hi⟩ := strict_canonical_edges q2 (fun bt => nb (bottom_iff.mpr bt))
  have gL : EnxLimit.Grid (Theorem6.edge (base q) (idx q)) g := by
    rw [← cell_edge, ← cell_low, gap_bit]
    exact gSub (gAdd (gAdd (gUp (Splits.gridF fx le_rfl) (by omega)) (gPow _ _ (by omega)))
      (gOne g)) (gPow _ _ (by omega))
  have st := gStep gL gq lo
  rw [← bit_eq] at st
  rcases st.lt_or_eq with lt | eq
  · right
    have lt' : Theorem6.edge (base q) (idx q) < q - bit g := by linarith
    have hi' : q - bit g < Theorem6.edge (base q) (idx q + 1) := by linarith [bit_pos g]
    have e1 : 2 ≤ Theorem6.edge (base q) (idx q) := by
      have := (ReferenceBit.cell_bounds (base q) (idx q)).1
      rw [cell_edge] at this
      linarith
    refine ⟨by linarith, ?_, ?_⟩
    · intro bot
      obtain ⟨w, n', fw, e⟩ := bottom_iff.mp bot
      have l1 := window_labels fx lt'.le hi'
      have l2 := window_labels fw e.ge (e ▸ Theorem6.edge_strict w (Nat.lt_succ_self n'))
      have hw : w = base q := l2.1.symm.trans l1.1
      have hn : n' = idx q := l2.2.symm.trans l1.2
      rw [e, hw, hn] at lt'
      exact lt_irrefl _ lt'
    · have e2 : bit (g-1) = bit g * 2 := by
        rw [← bit_two (g-1), show g - 1 + 1 = g by omega]
      rw [e2, T_eq (Theorem6.iv_of_edges fx lt'.le hi'), T_eq (Theorem6.iv_of_edges fx lo.le hi)]
      unfold partner
      ring
  · left
    rw [cell_edge]
    linarith

/-- **Carry a full tick down a strict prefix.** Lowering by `b_g` either follows the whole
prefix, ending `b_{g−p}` below its end, or stops after `k < p` steps on the bottom of the
window of an interior point `r` of the prefix. -/
theorem carry_full {q z : ℚ} {p : ℕ} (w : InteriorPrefix q p z) :
    ∀ {g : ℕ}, EnxLimit.Grid q g → p ≤ g ∧ EnxLimit.Grid z (g - p) ∧
      (InteriorPrefix (q - bit g) p (z - bit (g - p)) ∨
        ∃ k r, k < p ∧ InteriorPrefix q k r ∧ InteriorPrefix r (p - k) z ∧ 2 ≤ r ∧
          ¬ Bottom r ∧ InteriorPrefix (q - bit g) k (cellR (base r) (idx r))) := by
  induction w with
  | nil x =>
    intro g gq
    exact ⟨Nat.zero_le _, by simpa using gq, .inl (by simpa using InteriorPrefix.nil (x - bit g))⟩
  | @step q d z above inside tail ih =>
    intro g gq
    obtain ⟨gT, g2, cases⟩ := full_inside above inside gq
    obtain ⟨hd, gz, rest⟩ := ih gT
    refine ⟨by omega, by rwa [show g - (d+1) = g - 1 - d by omega], ?_⟩
    rcases cases with e | ⟨lo2, nb2, eqT⟩
    · refine .inr ⟨0, q, by omega, .nil q, ?_, above, inside, ?_⟩
      · simpa using InteriorPrefix.step above inside tail
      · rw [e]; exact .nil _
    · rcases rest with pre | ⟨k, r, kd, w₀, w₁, r2, rb, w₃⟩
      · refine .inl (.step lo2 nb2 ?_)
        rw [eqT, show g - (d+1) = g - 1 - d by omega]
        exact pre
      · refine .inr ⟨k+1, r, by omega, .step above inside w₀, ?_, r2, rb, ?_⟩
        · rwa [show d + 1 - (k+1) = d - k by omega]
        · refine .step lo2 nb2 ?_
          rw [eqT]
          exact w₃

/-- **A half tick up inside one strict chart.** -/
theorem plus_inside {q : ℚ} {g : ℕ} (q2 : 2 ≤ q) (nb : ¬ Bottom q) (gq : EnxLimit.Grid q g) :
    2 ≤ q + bit (g+1) ∧ ¬ Bottom (q + bit (g+1)) ∧ EnxLimit.Grid (T q) (g-1) ∧
      T (q + bit (g+1)) = T q + bit g ∧ 2 ≤ g := by
  obtain ⟨hb, -, gT, -⟩ := StrictProof.stripTick q2 nb gq
  obtain ⟨fx, -, lo, hi⟩ := strict_canonical_edges q2 (fun bt => nb (bottom_iff.mpr bt))
  have gE : EnxLimit.Grid (Theorem6.edge (base q) (idx q + 1)) g := by
    rw [← cell_edge, ← cell_low, gap_bit]
    exact gSub (gAdd (gAdd (gUp (Splits.gridF fx le_rfl) (by omega)) (gPow _ _ (by omega)))
      (gOne g)) (gPow _ _ (by omega))
  have st := gStep gq gE hi
  rw [← bit_eq] at st
  have b2 := bit_two g
  have bp := bit_pos (g+1)
  have lo' : Theorem6.edge (base q) (idx q) < q + bit (g+1) := by linarith
  have hi' : q + bit (g+1) < Theorem6.edge (base q) (idx q + 1) := by linarith
  refine ⟨by linarith, ?_, gT, ?_, by omega⟩
  · intro bot
    obtain ⟨w, n', fw, e⟩ := bottom_iff.mp bot
    have l1 := window_labels fx lo'.le hi'
    have l2 := window_labels fw e.ge (e ▸ Theorem6.edge_strict w (Nat.lt_succ_self n'))
    have hw : w = base q := l2.1.symm.trans l1.1
    have hn : n' = idx q := l2.2.symm.trans l1.2
    rw [e, hw, hn] at lo'
    exact lt_irrefl _ lo'
  · rw [← b2, T_eq (Theorem6.iv_of_edges fx lo'.le hi'), T_eq (Theorem6.iv_of_edges fx lo.le hi)]
    unfold partner
    ring

/-- **Carry a half tick up a strict prefix** ("a half tick on an aligned grid"). -/
theorem carry_plus {q z : ℚ} {p : ℕ} (w : InteriorPrefix q p z) :
    ∀ {g : ℕ}, EnxLimit.Grid q g → p ≤ g ∧ EnxLimit.Grid z (g - p) ∧
      InteriorPrefix (q + bit (g+1)) p (z + bit (g+1-p)) := by
  induction w with
  | nil x =>
    intro g gq
    exact ⟨Nat.zero_le _, by simpa using gq, by simpa using InteriorPrefix.nil (x + bit (g+1))⟩
  | @step q d z above inside tail ih =>
    intro g gq
    obtain ⟨lo2, nb2, gT, eqT, g2⟩ := plus_inside above inside gq
    obtain ⟨hd, gz, tail'⟩ := ih gT
    refine ⟨by omega, by rwa [show g - (d+1) = g - 1 - d by omega], ?_⟩
    refine .step lo2 nb2 ?_
    have e1 : bit g = bit (g - 1 + 1) := by congr 1; omega
    have e2 : g + 1 - (d+1) = g - 1 + 1 - d := by omega
    rw [eqT, e1, e2]
    exact tail'

/-! ## VFloorPred -/

/-- **VFloorPred, proved.** For a successor initial stage `A₀ = S a`, the V floor
`V_{D'} − b_{D'}` has stage at least `a`. -/
theorem vFloorPred_proved : Leaf_legalsplits.VFloorPred := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dL z hz hS
  obtain ⟨c⟩ := core_at f u pos g le_rfl dL
  have zd := stage_eq hz le_rfl dL c
  have fa := c.limit.1
  have fα : IsFusible c.stage := c.lag.1
  have α1 : 1 ≤ c.stage := c.lag.2.1
  -- the core run is proper: a successor stage is not its (limit) core
  have hj : 0 < c.j := by
    by_contra h0
    have hc : c.stage = c.core := by
      rw [← c.run, show c.j = 0 by omega, Leaf_stagemoves.sj_zero]
    exact c.limit.2.2 (by rw [← hc, ← zd]; exact hS)
  obtain ⟨j0, hj0⟩ : ∃ j0, c.j = j0 + 1 := ⟨c.j - 1, by omega⟩
  obtain ⟨fy, hy⟩ := Splits.sj_fus fa j0
  set y := Splits.sj c.core j0 with hydef
  have zS : c.stage = y + gapOf y := by
    rw [← c.run, hj0, Leaf_limitmove.sj_succ fa]
  have hα : hmax c.stage = hmax y + 1 := by
    rw [zS]; unfold gapOf; exact hmax_succ fy
  have y1 : 1 ≤ y := by
    by_contra small
    push_neg at small
    have hs : y + gapOf y ≤ 1 := by
      by_contra bad
      push_neg at bad
      exact (succ_eq fy).2 1 R2.one_fus ⟨small, bad⟩
    have e1 : c.stage = 1 := le_antisymm (by rw [zS]; exact hs) α1
    exact S3Core.one_not_succ ⟨y, fy, by rw [← zS]; exact e1.symm⟩
  have ylt : y < c.stage := by rw [zS]; linarith [gapOf_pos y]
  let A : OmegaBase := ⟨y, fy, y1⟩
  have gA : EnxLimit.Grid (up V (bit d)) d := (up_bounds V d).1
  have xv := roof_lt f u pos g le_rfl dL
  have xP : up V (bit d) ≤ P := by linarith [f.cap]
  have fP : up V (bit d) - bit d ≤ P := by linarith [bit_pos d]
  have ih := f.ih
  have rc := c.run_clock hj
  have ce := clock_eq c
  have plag := c.lag_le
  -- a strict lag from the floor to a cell of base `β ≥ y` reads stage at least `y`
  have fin : ∀ {t : ℕ} {β : ℚ} {e : ℕ}, StrictLag (up V (bit d) - bit d) t β e → y ≤ β →
      OrderedOmegaDerivative A (up V (bit d) - bit d) := by
    intro t β e lag yb
    have st := ((lag_stage lag ih fP ⟨β, lag.1, lag.2.1⟩).mpr rfl).1
    exact st.mono yb
  refine ⟨A, by rw [zd, zS], ?_⟩
  obtain ⟨hpd, gC, rest⟩ := carry_full c.lag.2.2 gA
  rcases rest with pre | ⟨k', r, kp, w₀, w₁, r2, rb, w₃⟩
  · -- the full tick follows the whole lag, ending at `C(α,i) − b_{d−p}`
    rcases Nat.eq_zero_or_pos c.i with i0 | ipos
    · -- `i = 0`: `α + 1 − b_{d−p}` is a cell of `y`
      have hind : ind c.i = 0 := by simp [ind, i0]
      have hpy : hmax y + 1 ≤ d - c.p := by omega
      have c1 := cell_low y (d - c.p - (hmax y + 1))
      rw [show hmax y + 1 + (d - c.p - (hmax y + 1)) = d - c.p by omega] at c1
      have ecell : cellR c.stage c.i - bit (d - c.p) = cellR y (d - c.p - (hmax y + 1)) := by
        rw [i0, cell_zero, zS]; linarith
      rw [ecell] at pre
      exact fin ⟨fy, y1, pre⟩ le_rfl
    · obtain ⟨i0, hi0⟩ : ∃ i0, c.i = i0 + 1 := ⟨c.i - 1, by omega⟩
      have hind : ind c.i = 1 := by simp [ind, ipos]
      have hres := cell_res (i0 := i0) fα (by rw [← hi0]; exact gC)
      rcases Nat.lt_or_ge (hmax c.stage + 1 + (i0+1)) (d - c.p) with lt | ge
      · -- one more strict step through window `i−1` reaches a cell of `y`
        obtain ⟨m, hm⟩ : ∃ m, d - c.p = m + 1 := ⟨d - c.p - 1, by omega⟩
        have gc1 : EnxLimit.Grid (cellR c.stage c.i) m := by
          rw [hi0, ← cell_low, gap_bit]
          exact gSub (gAdd (gAdd (gUp (Splits.gridF fα le_rfl) (by omega)) (gPow _ _ (by omega)))
            (gOne _)) (gPow _ _ (by omega))
        obtain ⟨-, w₂⟩ := lowered fα α1 (InteriorPrefix.nil (cellR c.stage c.i)) gc1
        rw [hind] at w₂
        simp only [Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel] at w₂
        have c1 := cell_low y (m - (hmax y + 1))
        rw [show hmax y + 1 + (m - (hmax y + 1)) = m by omega] at c1
        have e4 : c.stage + 1 - bit m = cellR y (m - (hmax y + 1)) := by
          rw [zS]; linarith
        rw [e4] at w₂
        rw [hm] at pre
        exact fin ⟨fy, y1, StrictCharts.append pre w₂⟩ le_rfl
      · -- `d − p` is the index grid: the floor is the lower edge `C(α,i−1)`
        have eqd : d - c.p = hmax c.stage + 1 + i0 + 1 := by omega
        have c1 := cell_low c.stage (i0+1)
        have c2 := cell_low c.stage i0
        have b2 := bit_two (hmax c.stage + 1 + i0)
        rw [show hmax c.stage + 1 + (i0+1) = hmax c.stage + 1 + i0 + 1 by omega] at c1
        have e5 : cellR c.stage c.i - bit (d - c.p) = cellR c.stage i0 := by
          rw [hi0, eqd]; linarith
        rw [e5] at pre
        exact fin ⟨fα, α1, pre⟩ ylt.le
  · -- the full tick stops on the bottom `C(β,m)` of the window of an interior point `r`
    have rP : r ≤ P := (prefix_le w₀).trans xP
    have lagr : StrictLag r (c.p - k') c.stage c.i := ⟨fα, α1, w₁⟩
    let B : OmegaBase := ⟨c.stage, fα, α1⟩
    have sr := ((lag_stage lagr ih rP B).mpr rfl).1
    have first : c.stage + 1 ≤ r :=
      orderedOmegaDerivative_first B (fun t ft lt => ih t ft (lt.trans_le rP)) sr
    obtain ⟨fβ, β1, -, hi⟩ := strict_canonical_edges r2 (fun bt => rb (bottom_iff.mpr bt))
    have up' : r < base r + gapOf (base r) + 1 := by
      have h1 := (ReferenceBit.cell_bounds (base r) (idx r + 1)).2
      rw [cell_edge] at h1
      change Theorem6.edge (base r) (idx r + 1) < base r + gapOf (base r) + 1 at h1
      linarith
    have αβ : c.stage ≤ base r := by
      by_contra hlt
      push_neg at hlt
      exact (succ_eq fβ).2 c.stage fα
        ⟨hlt, by change c.stage < base r + gapOf (base r); linarith⟩
    exact fin ⟨fβ, β1, w₃⟩ (by linarith)

/-! ## UFloorLimit -/

/-- **UFloorLimit, proved.** A finite U floor `U_{D'} − b_{D'}` is not a
successor. Only `Fixed`/`Column` facts are used; the V-side premises are not needed. -/
theorem uFloorLimit_proved : Leaf_legalsplits.UFloorLimit := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dL z C hz cL hold move lz hC hb ninf
  have M := coarse_lt f u pos g
  have bd : bit (d+1) < gapOf v := by rw [gap_bit]; exact bit_lt (by omega)
  have U2 : 2 < X + bit l := by linarith [f.high, f.band, gapOf_pos v, bit_pos l]
  have rU : InfiniteLeftRank (X + bit l) := f.exactU.1
  obtain ⟨gUd, lo, hi⟩ := up_bounds (X + bit l) d
  have bsucc := bit_succ d
  have bp := bit_pos (d+1)
  rcases lo.lt_or_eq with off | on
  · -- U strictly inside the floor's cell: the floor is infinite
    exfalso
    have fUd : IsFusible (up (X+bit l) (bit d)) :=
      (infinite_rank_round_up_unconditional rU gUd lo hi) 0
    have acc := infinite_rank_left_cell_accumulates gUd fUd (by linarith) off rU
    have h1 := (infinite_accumulation_iff_previous_half_tick (by linarith) fUd gUd).mp acc
    have h2 := infinite_rank_previous_tick h1 (least_sub_bit gUd)
      (by linarith [f.high, f.band, gapOf_pos v, bit_pos l])
    apply ninf
    have e : up (X+bit l) (bit d) - bit (d+1) - bit (d+1) = up (X+bit l) (bit d) - bit d := by
      rw [bsucc]; ring
    rwa [e] at h2
  · -- U on grid `d` ("it never moves and equals U")
    rw [← on] at ninf ⊢
    have gU : EnxLimit.Grid (X + bit l) d := on ▸ gUd
    obtain ⟨E, gE⟩ := least_exists (rU 0)
    have Ed : E ≤ d := le_of_not_gt fun lt => gE.2 d lt gU
    rcases Ed.lt_or_eq with Ed | Ed
    · -- `E < D'`: the finer tick is too tall to be a successor
      intro hS
      obtain ⟨fy, hy⟩ := earlier_exact_omega_one_tick_height f.ih U2 f.upper f.exactU gE Ed
      obtain ⟨p', -, hp'⟩ := earlier_exact_omega_closest_tick_rank f.ih U2 f.upper f.exactU gE
      have gy : EnxLimit.Grid (X + bit l - bit d) d := gSub gU (gPow _ _ le_rfl)
      have hh : hmax (X + bit l - bit d) = (hmax (X + bit l - bit d) - 1) + 1 := by omega
      exact RunLow32.not_succ_of_grid hh (gUp gy (by omega)) hS
    · -- `E = D'` would give an infinite previous tick
      exfalso
      subst Ed
      exact ninf (infinite_rank_previous_tick rU gE U2)

/-! ## TranslateArm -/

/-- **TranslateArm, proved.** `V_{D'} + b_{D'+1}` has stage at least
`A₀ + b_{C₀+1}`: it lags to the translate of `A₀ + b_{C₀+1}`, occupied by rounding `SA₀`. -/
theorem translateArm_proved : Leaf_legalsplits.TranslateArm := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dL z C hz cL hold move lz hC hb
  obtain ⟨c⟩ := core_at f u pos g le_rfl dL
  have zd := stage_eq hz le_rfl dL c
  have Cd := Leaf_columnresolves.col_unique f u pos g dL hz cL hold move d le_rfl dL
  rw [col_eq c] at Cd
  have ce := clock_eq c
  have cp := clock_pos c
  have plag := c.lag_le
  have fα : IsFusible c.stage := c.lag.1
  have α1 : 1 ≤ c.stage := c.lag.2.1
  have gA : EnxLimit.Grid (up V (bit d)) d := (up_bounds V d).1
  have hCh : C d < hmax c.stage := by rw [← zd]; exact hC
  -- `C₀ < h(α)` forces terminal index 0 (at positive index `C₀ ≥ h(α)+1`)
  have i0 : c.i = 0 := by
    by_contra hne
    obtain ⟨i1, hi1⟩ : ∃ i1, c.i = i1 + 1 := ⟨c.i - 1, by omega⟩
    obtain ⟨-, gC, -⟩ := Leaf_limitmove.carry c.lag.2.2 gA
    have hres := cell_res (i0 := i1) fα (by rw [← hi1]; exact gC)
    have hind : ind c.i = 1 := by simp [ind, hi1]
    omega
  have hind : ind c.i = 0 := by simp [ind, i0]
  have Ceq : C d = d - c.p := by omega
  obtain ⟨-, -, w⟩ := carry_plus c.lag.2.2 gA
  have gα : EnxLimit.Grid c.stage (d + 1 - c.p) :=
    gUp (Leaf_columnresolves.core_resolves c) (by omega)
  have fβ := grid_step_fus fα gα (by omega)
  have β1 : 1 ≤ c.stage + bit (d + 1 - c.p) := by linarith [bit_pos (d + 1 - c.p)]
  have ecell : cellR c.stage c.i + bit (d + 1 - c.p) = cellR (c.stage + bit (d + 1 - c.p)) 0 := by
    rw [i0, cell_zero, cell_zero]; ring
  rw [ecell] at w
  have xP : up V (bit d) + bit (d+1) ≤ P := by
    have xv := roof_lt f u pos g le_rfl dL
    have st := gStep gA (Leaf_legalsplits.grid_v1 f u pos g le_rfl) xv
    rw [← bit_eq] at st
    have := bit_succ d
    linarith [bit_pos d, f.cap]
  refine ⟨⟨c.stage + bit (d + 1 - c.p), fβ, β1⟩, ?_, ?_⟩
  · show c.stage + bit (d + 1 - c.p) = z d + bit (C d + 1)
    rw [zd, Ceq, show d - c.p + 1 = d + 1 - c.p by omega]
  · exact ((lag_stage ⟨fβ, β1, w⟩ f.ih xP _).mpr rfl).1

/-! ## Consumers -/

/-- `SuccAbove` of `LeafStageCount` with VFloorPred discharged. -/
theorem succAbove_of (w : Leaf_legalsplits.SplitWindow) : Leaf_stagecount.SuccAbove :=
  Leaf_legalsplits.succAbove_proved w vFloorPred_proved

/-- `LimitSplit` of `LeafStageCount` with UFloorLimit and TranslateArm discharged. -/
theorem limitSplit_of (w : Leaf_legalsplits.SplitWindow) : Leaf_stagecount.LimitSplit :=
  Leaf_legalsplits.limitSplit_proved w uFloorLimit_proved translateArm_proved

/-- `Integration.RoofSteps` from the legal splits with all three slots discharged, and with
StageGrid, StageMoves and ColumnResolves proved by `LeafColumnResolves` and `LeafStageMoves`. -/
theorem roofSteps_of (w : Leaf_legalsplits.SplitWindow) (uhold : Leaf_stagecount.UHold) :
    Integration.RoofSteps :=
  Leaf_legalsplits.roofSteps_of w vFloorPred_proved uFloorLimit_proved translateArm_proved uhold
    Leaf_columnresolves.stageGrid_proved Leaf_stagemoves.stageMoves_proved
    Leaf_columnresolves.columnResolves_proved

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagefloors2

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagefloors2.carry_full
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagefloors2.carry_plus
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagefloors2.vFloorPred_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagefloors2.uFloorLimit_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagefloors2.translateArm_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagefloors2.succAbove_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagefloors2.limitSplit_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagefloors2.roofSteps_of
