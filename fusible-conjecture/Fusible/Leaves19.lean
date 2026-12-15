-- CarryAboveTwo on the actual orbit from v.
-- Downstream of Leaves18 (unchanged).
module

public import Fusible.Leaves18

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaves19
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
open Leaf_unit1t Leaf_resetreach Leaves15 Leaves16 Leaves17 Leaves18
open Leaf_legcross (pairY pairY_fus pairY_stepL xsj_lt proj_low frame_cross_low)
noncomputable section

/-! ## 1. The extra departure on one trace

`gain_seg_p` is `LeafResetReach`'s `gain_seg` at the **actual** precision: from the cell over a non-successor y
at any index whose precision is at least p, the limit move lands at `y − b_{h(y)+1+n}` with precision
`h(y)+2+n ≥ p+1`, and every target `z < y` on a grid at most p is then visited at precision at least p+1
("departure from a limit gains at least one"; `grid_visit_trace` from the landing cell). The target
grid is bounded by the precision carried, not by `h(y)+1`. -/

theorem gain_seg_p {y z : ℚ} {p G : ℕ} (fy : IsFusible y) (y0 : 0 < y) (ns : ¬ IsSucc y)
    (fz : IsFusible z) (z1 : 1 ≤ z) (zy : z < y) (gz : EnxLimit.Grid z G) (hG : G ≤ p) :
    Seg y p z (p + 1) 0 := by
  intro n hn
  obtain ⟨fw, hT, hlt⟩ := Leaf_walkapi.limit_move fy y0 ns n
  have gy : EnxLimit.Grid y (hmax y + 1 + n) := Splits.gridF fy (by omega)
  have gap : z + bit (hmax y + 1 + n) ≤ y := gStep (gUp gz (by omega)) gy zy
  obtain ⟨d, m, tr, prec, -⟩ :=
    grid_visit_trace fz fw (by linarith) (by linarith) 0 G gz (by omega)
  have start : (2 : ℚ) ≤ cellR y n := by
    have h := div_le_self (gapOf_pos y).le
      (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^n)
    unfold cellR
    linarith
  refine ⟨d + 1, m, .step start ?_, Nat.zero_le _, by omega⟩
  rw [hT]
  exact tr.lower (by linarith)

/-- Adjacency (`MonP.no_between`): nothing occupied lies strictly between v and `Sv = v + g_v`. -/
theorem le_v_of_lt_Sv {v y : ℚ} (fv : IsFusible v) (fy : IsFusible y) (h : y < v + gapOf v) :
    y ≤ v :=
  not_lt.mp fun h' => MonP.no_between fv fy h' h

/-- Halving a run's increments keeps a grid (`(S^i a + N)/2`: the A drop to U). -/
theorem half_grid {a N : ℚ} {j g : ℕ} (hg : hmax a + j + 1 ≤ g)
    (top : EnxLimit.Grid ((Splits.sj a j + N) / 2) g) :
    ∀ i ≤ j, EnxLimit.Grid ((Splits.sj a i + N) / 2) g := by
  have key : ∀ d i, j - i = d → i ≤ j → EnxLimit.Grid ((Splits.sj a i + N) / 2) g := by
    intro d
    induction d with
    | zero =>
      intro i e hi
      obtain rfl : i = j := by omega
      exact top
    | succ d ih =>
      intro i e hi
      have g1 := ih (i + 1) (by omega) (by omega)
      have s := Leaf_runarith.sj_succ_sub a i
      have b2 : bit (hmax a + i + 2) = bit (hmax a + i + 1) / 2 := by
        rw [show hmax a + i + 2 = (hmax a + i + 1) + 1 by omega, Theorem6.bit_succ]
      have eq : (Splits.sj a i + N) / 2 =
          (Splits.sj a (i + 1) + N) / 2 - bit (hmax a + i + 2) := by
        rw [b2]; linarith
      rw [eq]
      exact gSub g1 (gUp (plan_bit_grid _) (by omega))
  exact fun i hi => key _ i rfl hi

section Corner
variable {P v X V : ℚ} {H k : ℕ}
open Leaf_lowering Leaf_entry Leaf_toplag Leaf_abovev Leaf_abovev2

/-- **A positive smaller run fits its clock** (as `runA_height`): `h(b) + j_B + 1 ≤ m_B`. -/
theorem runB_height (fr : Frame P v X V H k) (jb : 0 < fr.cB.j) :
    hmax fr.cB.core + fr.cB.j + 1 ≤ S3Core.clock k fr.cB.p fr.cB.i := by
  have fb : IsFusible fr.cB.core := fr.cB.limit.1
  obtain ⟨gβ, cpos⟩ := stage_grid fr.cB
  have sβ : IsSucc (Splits.sj fr.cB.core (fr.cB.j - 1 + 1)) := Theorem6.run_point_succ' fb _
  rw [show fr.cB.j - 1 + 1 = fr.cB.j by omega, fr.cB.run] at sβ
  have hβ : hmax fr.cB.stage ≤ S3Core.clock k fr.cB.p fr.cB.i - 1 := by
    obtain ⟨p, fp, ep⟩ := sβ
    by_contra h
    have c := succ_choice fp (S3Core.clock k fr.cB.p fr.cB.i - 1) (by rw [← ep]; omega)
    rw [← ep] at c
    exact c gβ
  have e := hmax_sj fb fr.cB.j
  rw [fr.cB.run] at e
  omega

/-- **At carry one off the bottom a top above v is exactly `Sv`** (`top_le_Sv` and adjacency). -/
theorem top_eq_Sv {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (e1 : e = 1) (hb : D + 2 ≠ M v n) (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hR : v < R0.Y) : R0.Y = v + gapOf v := by
  have h := top_le_Sv data hk fr he e1 hb R0 R0a R0b
  rcases h.lt_or_eq with h | h
  · exact (MonP.no_between data.fv R0.fusY hR h).elim
  · exact h

/-- The lag only rises down order 2's first run: `(G i').s ≤ (G i).s` for `i ≤ i' ≤ j`. -/
theorem lag_anti (fr : Frame P v X V H k) {G : ℕ → VFrame} {A : ℚ} {j : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = A) (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i) :
    ∀ d i, i + d ≤ j → (G (i + d)).s ≤ (G i).s := by
  intro d
  induction d with
  | zero => intro i _; exact le_rfl
  | succ d ih =>
    intro i hi
    have h1 := ih (i + 1) (by omega)
    have h2 := run_mono fr hGa hGb (i := i) (by omega)
    rw [show i + 1 + d = i + (d + 1) by omega] at h1
    omega

/-- **Order 2's first run at a fixed lag stays on a grid** ("with no change of lag the drop to
V′ is `2^{−s₀}(g_b − g_β)`"): each one-place step subtracts `b_{cutS}`. -/
theorem fixed_grid (fr : Frame P v X V H k) {G : ℕ → VFrame} {A : ℚ} {j g : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = A) (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i)
    (hs : ∀ i < j, (G (i + 1)).s = (G i).s) (hc : ∀ i < j, cutS fr G i ≤ g)
    (top : EnxLimit.Grid (G j).Y g) : ∀ i ≤ j, EnxLimit.Grid (G i).Y g := by
  have key : ∀ d i, j - i = d → i ≤ j → EnxLimit.Grid (G i).Y g := by
    intro d
    induction d with
    | zero =>
      intro i e hi
      obtain rfl : i = j := by omega
      exact top
    | succ d ih =>
      intro i e hi
      have hij : i < j := by omega
      have g1 := ih (i + 1) (by omega) (by omega)
      have eY := yS_step fr (G := G) (i := i)
        ((hGa (i + 1) hij).trans (hGa i hij.le).symm)
        (fun m hm => by rcases hm with rfl | rfl <;> exact hGb _ (by omega)) (hs i hij)
      have eq : (G i).Y = (G (i + 1)).Y - bit (cutS fr G i) := by rw [eY]; ring
      rw [eq]
      exact gSub g1 (gUp (plan_bit_grid _) (hc i hij))
  exact fun i hi => key _ i rfl hi

/-- **`K − s_current` never falls, and rises by one after a lag increase** (`srun_lag` with the rise
bonus: "A rise earns at least three"). -/
theorem srun_lag_rise (fr : Frame P v X V H k) {G : ℕ → VFrame} {A : ℚ} {j mB q : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = A) (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i)
    (top : (G j).s + mB ≤ q) :
    ∀ i ≤ j, (G i).s + mB ≤ posPrec j q (updS fr G 0) i ∧
      ((G j).s < (G i).s → (G i).s + mB + 1 ≤ posPrec j q (updS fr G 0) i) := by
  refine posPrec_inv (fun i p => (G i).s + mB ≤ p ∧ ((G j).s < (G i).s → (G i).s + mB + 1 ≤ p))
    ⟨top, fun h => absurd h (lt_irrefl _)⟩ (fun i hi p hp => ?_)
  obtain ⟨hp1, hp2⟩ := hp
  have mono := run_mono fr hGa hGb hi
  have cl := cutS_le fr hGb hi.le
  show (G i).s + mB ≤ updS fr G 0 i p ∧ ((G j).s < (G i).s → (G i).s + mB + 1 ≤ updS fr G 0 i p)
  unfold updS
  by_cases h : OneS fr G i
  · rw [if_pos h]
    have h1 := h.1
    refine ⟨by omega, fun hl => ?_⟩
    have := hp2 (by omega)
    omega
  · rw [if_neg h]
    unfold jumpS
    split_ifs with hr
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun hl => by have := hp2 (by omega); omega⟩

/-- **Order 2's entry from the top at `Sv`, with its lag accounting** (`entry_step` keeping the rise
estimate of `rise_step`: `2M + 2 ≤ q + s_top` and `t' + 1 ≤ M`). -/
theorem entry_step2 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {A : ℚ} {iB : ℕ}
    (hGa : ∀ i ≤ iB + 1, (G i).a = A) (hGb : ∀ i ≤ iB + 1, (G i).b.val = Splits.sj fr.cB.core i)
    (hj : iB + 1 ≤ fr.cB.j) (fA : IsFusible A) (AP : A + 1 ≤ P)
    (lag1 : (G (iB + 1)).s + S3Core.clock k fr.cB.p fr.cB.i ≤ M v n)
    (g1 : EnxLimit.Grid (G (iB + 1)).Y (M v n)) (z1 : (G (iB + 1)).Y ≤ v + 2 * gapOf v)
    (v1 : v < (G (iB + 1)).Y) (hv : (G iB).Y ≤ v) :
    ∃ q c, M v n ≤ q ∧ (G iB).s + S3Core.clock k fr.cB.p fr.cB.i ≤ q ∧
      (G iB).s + M v n ≤ q + (G (iB + 1)).s ∧
      ((G (iB + 1)).s < (G iB).s → (G iB).s + M v n + 1 ≤ q + (G (iB + 1)).s) ∧
      Reach v n (G iB).Y q c := by
  have mB0 := (stage_grid fr.cB).2
  have v0 : 0 < v := by linarith [data.band]
  have hM : hmax v + 1 ≤ M v n := by unfold M; omega
  have fb : IsFusible fr.cB.core := fr.cB.limit.1
  have ha : (G iB).a = (G (iB + 1)).a := (hGa iB (by omega)).trans (hGa (iB + 1) le_rfl).symm
  have fa1 : IsFusible (G (iB + 1)).a := by rw [hGa (iB + 1) le_rfl]; exact fA
  have aP1 : (G (iB + 1)).a + 1 ≤ P := by rw [hGa (iB + 1) le_rfl]; exact AP
  have mono := run_mono fr (j := iB + 1) hGa hGb (Nat.lt_succ_self iB)
  rcases mono.lt_or_eq with lt | hs
  · have gb : EnxLimit.Grid (G iB).b.val (S3Core.clock k fr.cB.p fr.cB.i - 1) := by
      rw [hGb iB (by omega)]; exact runB_grid fr (by omega)
    obtain ⟨q, c, re, h1, h2⟩ := rise_step data ha fa1 aP1 lt v1 z1 g1 gb (by omega)
    have sl := rise_lag_le data ha fa1 aP1 v1 z1 g1
    exact ⟨q, c, by omega, by omega, by omega, fun _ => by omega, re⟩
  · have hb : hmax (G iB).b.val ≤ hmax (G (iB + 1)).b.val := by
      rw [hGb iB (by omega), hGb (iB + 1) le_rfl, hmax_sj fb, hmax_sj fb]; omega
    have gz := smaller_target_grid (G (iB + 1)) (G iB) fa1 ha hs.symm hb
    have hh := window_hmax data.fv v0 (G (iB + 1)).fusY v1 z1 g1 hM
    exact ⟨M v n, 0, le_rfl, by omega, by omega, fun h => by omega,
      Leaf_abovev.entry_reach data.fv (G iB) hv (gUp gz hh) le_rfl⟩

/-- **The rows from the bounds of** at `k + 1 = M`, `e = 1`: both margins nonnegative, one of them
positive (C), a rank-two core makes its own margin positive, and the time test `d + K ≥ M + 1 + J`. -/
theorem rows_of_bounds {n D : ℕ} (fr : Frame P v X V H k) {e : ℤ} (e1 : e = 1) {K d : ℕ}
    (hkM : k + 1 = M v n)
    (hA0 : S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j ≤ K)
    (hB0 : fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j ≤ K)
    (hAB : S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ K ∨
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ K)
    (hra : HasLeftRank 2 fr.cA.core → S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ K)
    (hrb : HasLeftRank 2 fr.cB.core → fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ K)
    (ht : M v n + 1 + fr.cA.j + fr.cB.j ≤ d + K) : Rows fr n D e K (d : ℤ) := by
  subst e1
  have elA : ¬ (S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ K) → S3Core.Eligible fr.cA.core :=
    fun h => (S3Core.eligible_iff fr.cA.limit).mpr fun r => h (hra r)
  have elB : ¬ (fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ K) →
      S3Core.Eligible fr.cB.core :=
    fun h => (S3Core.eligible_iff fr.cB.limit).mpr fun r => h (hrb r)
  unfold Rows
  refine ⟨?_, fun _ => by omega, fun _ => ⟨fun h => by omega, fun _ => by omega⟩⟩
  by_cases a1 : S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ K
  · by_cases b1 : fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ K
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr ⟨by omega, by omega, elB b1⟩)
  · have b1 := hAB.resolve_left a1
    exact Or.inr (Or.inl ⟨by omega, by omega, elA a1⟩)

/-! ## 2. Carry one above v with both runs

Order 1's corner `U` enters as data: its value, occupancy, grid M, that it is not a successor and lies
strictly below the top, one reach from v at precision at least M, and the walk of order 1's second run from
any reach of U (gain `gMate`). Order 2 is built here (`smaller_frames_free`, `entry_step2`, `srun2q`, the
larger run `arun_reach2`). The corner `V′ = (α, b) = yA j_A`. The proof joins (`reach_join`) the plan's
count, both base orders, and one extra reach:
* `Δ > 0` (`R0.s < s`): the rise bonus on order 2 (`srun_lag_rise`, `entry_step2`);
* `Δ = 0`, `U < V′`: V′ at precision ≥ M on order 2's run, its limit departure reaches U at ≥ M+1
  (`gain_seg_p`), then order 1's second run: `K ≥ M + 1 + j_B`;
* `Δ = 0`, `V′ < U`: U at ≥ M, its departure reaches V′ (on grid M by `fixed_grid`) at ≥ M+1, then order 2's
  second run: `K ≥ M + 1 + j_A`;
* `Δ = 0`, `U = V′`: excluded by `par`. -/

theorem above_two_core {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (e1 : e = 1) (hb : D + 2 ≠ M v n) (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hR : v < R0.Y)
    (ja : 0 < fr.cA.j) (jb : 0 < fr.cB.j)
    (U : ℚ) (fU : IsFusible U) (U1 : 1 ≤ U) (gU : EnxLimit.Grid U (M v n)) (Uns : ¬ IsSucc U)
    (UR : U < R0.Y) (rU : ∃ p c, M v n ≤ p ∧ Reach v n U p c)
    (ord1 : ∀ p c, Reach v n U p c → ∃ K c', p + gMate fr * fr.cB.j ≤ K ∧ Reach v n fr.Y K c')
    (par : R0.s = fr.s → U = yA fr fr.cA.j → False) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := by
  classical
  have fv := data.fv
  have v0 : 0 < v := by linarith [data.band]
  have v1 : 1 ≤ v := by linarith [data.band]
  have kM : k + 1 = M v n := by
    rcases Leaf_headlevel.column data hk he with ⟨-, h, -⟩ | ⟨h, -, -⟩
    · exact absurd h hb
    · exact h
  obtain ⟨lag0, gR0, zR⟩ := above_entry data hk fr he R0 R0a R0b hR
  rw [kM] at lag0 gR0
  have RS := top_eq_Sv data hk fr he e1 hb R0 R0a R0b hR
  have belowS : ∀ y : ℚ, IsFusible y → y < R0.Y → y ≤ v := fun y fy h =>
    le_v_of_lt_Sv fv fy (by rw [← RS]; exact h)
  have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.stage_le; linarith [data.cut]
  have fα : IsFusible fr.cA.stage := fr.cA.lag.1
  have hB1 := runB_height fr jb
  have gM1 : 1 ≤ gMate fr := by rcases gMate_spec fr with h | ⟨h, -⟩ <;> omega
  have gL1 : 1 ≤ gLarger fr := by rcases gLarger_spec fr with h | ⟨h, -⟩ <;> omega
  -- order 2's frames `(α, S^i b)`; the top is `R0`
  obtain ⟨G, hG⟩ := smaller_frames_free data hk fr
  have hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage := fun i hi => (hG i hi).1
  have hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i := fun i hi => (hG i hi).2
  have GR : G fr.cB.j = R0 :=
    vframe_eq (by rw [hGa _ le_rfl, R0a, fr.cA.run]) (by rw [hGb _ le_rfl, R0b])
  have hjB : fr.cB.j - 1 + 1 = fr.cB.j := by omega
  have Gv : (G (fr.cB.j - 1)).Y ≤ v := by
    have lt := Y_lt_of_b (f := G fr.cB.j) (g := G (fr.cB.j - 1))
      ((hGa _ (by omega)).trans (hGa _ le_rfl).symm)
      (by rw [hGb _ (by omega), hGb _ le_rfl]; exact sj_lt_sj fb0 (by omega))
    rw [GR] at lt
    exact belowS _ (G _).fusY lt
  -- the entry: the first removal from `Sv` is the only ignored step
  obtain ⟨q, c, hq, hlag, hq2, hq3, re⟩ := entry_step2 data fr (G := G) (A := fr.cA.stage)
    (iB := fr.cB.j - 1) (fun i _ => hGa i (by omega)) (fun i _ => hGb i (by omega)) (by omega)
    fα αP (by rw [hjB, GR]; exact lag0) (by rw [hjB, GR]; exact gR0) (by rw [hjB, GR]; exact zR)
    (by rw [hjB, GR]; exact hR) Gv
  rw [hjB, GR] at hq2 hq3
  obtain ⟨p0, d0, qp, -, ch⟩ := chain_of_reach fv v1 (G (fr.cB.j - 1)).fusY
    (G (fr.cB.j - 1)).one_lt.le re
  have hGa' : ∀ t ≤ fr.cB.j - 1, (G t).a = fr.cA.stage := fun t ht => hGa t (by omega)
  have hGb' : ∀ t ≤ fr.cB.j - 1, (G t).b.val = Splits.sj fr.cB.core t := fun t ht => hGb t (by omega)
  -- order 2 down its first run to V′ = G 0
  have run2 := srun2q data fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch 0 (Nat.zero_le _)
  have psM : M v n ≤ posPrec (fr.cB.j - 1) p0 (updS fr G 0) 0 :=
    srun_floor fr (G := G) (j := fr.cB.j - 1) hGb' (le_trans hq qp) 0
  have foot := foot_lag data hk fr (hGa 0 (Nat.zero_le _)) (hGb 0 (Nat.zero_le _))
  have psB : fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ posPrec (fr.cB.j - 1) p0 (updS fr G 0) 0 := by
    have h := srun_lag fr (G := G) (A := fr.cA.stage) (j := fr.cB.j - 1)
      (mB := S3Core.clock k fr.cB.p fr.cB.i) (q := p0) hGa' hGb' (by omega) 0 (Nat.zero_le _)
    rw [foot] at h
    exact h
  have mono0 : (G (fr.cB.j - 1)).s ≤ (G 0).s := by
    have := lag_anti fr hGa hGb (fr.cB.j - 1) 0 (by omega)
    simpa using this
  have monoR : R0.s ≤ (G (fr.cB.j - 1)).s := by
    have := run_mono fr hGa hGb (i := fr.cB.j - 1) (by omega)
    rw [hjB, GR] at this
    exact this
  -- the rise bonus (`Δ > 0` improves order 2 by a rise)
  have psΔ : R0.s < fr.s →
      fr.s + (M v n - R0.s) + 1 ≤ posPrec (fr.cB.j - 1) p0 (updS fr G 0) 0 := by
    intro hΔ
    rcases monoR.lt_or_eq with lt | eq
    · have h := srun_lag fr (G := G) (A := fr.cA.stage) (j := fr.cB.j - 1)
        (mB := M v n - R0.s + 1) (q := p0) hGa' hGb' (by have := hq3 lt; omega) 0 (Nat.zero_le _)
      rw [foot] at h
      omega
    · have h := srun_lag_rise fr (G := G) (A := fr.cA.stage) (j := fr.cB.j - 1)
        (mB := M v n - R0.s) (q := p0) hGa' hGb' (by omega) 0 (Nat.zero_le _)
      rw [foot] at h
      exact h.2 (by omega)
  -- V′ = G 0 = yA j_A, a limit (mate b) strictly below the top
  have VY : (G 0).Y = yA fr fr.cA.j := stage_Y data hk fr hGa hGb
  have Vns : ¬ IsSucc (G 0).Y := by
    have NP : (G 0).N ≤ P := by
      have := Leaf_rowcases.vN_le (G 0); rw [hGa 0 (Nat.zero_le _)] at this; linarith
    exact (S3Link.limit_midpoint data.ih (by rw [hGa 0 (Nat.zero_le _)]; exact fα) (G 0).proj NP
      (by rw [hGb 0 (Nat.zero_le _), Leaf_runarith.sj_zero]; exact fr.cB.limit)).2.2
  have VR : (G 0).Y < R0.Y := by
    have lt := Y_lt_of_b (f := G fr.cB.j) (g := G 0)
      ((hGa 0 (Nat.zero_le _)).trans (hGa _ le_rfl).symm)
      (by rw [hGb 0 (Nat.zero_le _), hGb _ le_rfl]; exact sj_lt_sj fb0 jb)
    rw [GR] at lt
    exact lt
  -- order 2's second run from any reach of V′
  have yA0 : yA fr 0 = fr.Y := by
    obtain ⟨F, F0, hF⟩ := larger_frames data hk fr
    obtain ⟨Fa, -, FN⟩ := hF 0 (Nat.zero_le _)
    have h : (F 0).Y = yA fr 0 := by unfold VFrame.Y yA; rw [Fa, FN]
    rw [← h, F0, toV_Y]
  have ord2 : ∀ p c, Reach v n (yA fr fr.cA.j) p c →
      ∃ K, p + gLarger fr * fr.cA.j ≤ K ∧ Reach v n fr.Y K 0 := by
    intro p c rv
    have h := arun_reach2 data hk fr (gLarger_spec fr) rv 0 (Nat.zero_le _)
    have g := arun_gain2 data hk fr (le_refl p) (gLarger_spec fr) 0 (Nat.zero_le _)
    rw [yA0] at h
    exact ⟨_, by simpa using g, h⟩
  -- the count: the plan of order 2 (`c₁ + i_B + i_A`)
  have rc := steps_reach data hk fr (plan2q data hk fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch)
  -- base order 2 and base order 1
  have rV : Reach v n (yA fr fr.cA.j) (posPrec (fr.cB.j - 1) p0 (updS fr G 0) 0) 0 := by
    rw [← VY]; exact run2
  obtain ⟨K2, hK2, r2⟩ := ord2 _ _ rV
  obtain ⟨pU, cU, hpU, reU⟩ := rU
  obtain ⟨K1, c1', hK1, r1⟩ := ord1 pU cU reU
  -- the extra reach: `K ≥ M + 2` and one positive margin (C)
  have Uv : U ≤ v := belowS U fU UR
  have extra : ∃ K3 c3, Reach v n fr.Y K3 c3 ∧ M v n + 2 ≤ K3 ∧
      (S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ K3 ∨
        fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ K3) := by
    have sR : R0.s ≤ fr.s := by rw [← foot]; omega
    rcases sR.lt_or_eq with hΔ | hΔ
    · -- a rise on order 2
      have b := psΔ hΔ
      refine ⟨K2, 0, r2, ?_, Or.inr ?_⟩
      · have := Nat.le_mul_of_pos_left fr.cA.j gL1; omega
      · have := Nat.le_mul_of_pos_left fr.cA.j gL1; omega
    rcases lt_trichotomy U (G 0).Y with h | h | h
    · -- U < V′: depart V′ first, then order 1's whole second run
      have sg := gain_seg_p (G 0).fusY (by linarith [(G 0).one_lt]) Vns fU U1 h gU psM
      obtain ⟨K, c', hK, rK⟩ := ord1 _ _ (run2.seg sg)
      refine ⟨K, c', rK, ?_, Or.inl ?_⟩
      · have := Nat.le_mul_of_pos_left fr.cB.j gM1; omega
      · have := Nat.le_mul_of_pos_left fr.cB.j gM1; omega
    · exact (par hΔ (h.trans VY)).elim
    · -- V′ < U: depart U first, then order 2's whole second run; V′ is on grid M at a fixed lag
      have hs : ∀ i < fr.cB.j, (G (i + 1)).s = (G i).s := by
        intro i hi
        have a1 := run_mono fr hGa hGb hi
        have a2 := lag_anti fr hGa hGb i 0 (by omega)
        have a3 := lag_anti fr hGa hGb (fr.cB.j - (i + 1)) (i + 1) (by omega)
        rw [show i + 1 + (fr.cB.j - (i + 1)) = fr.cB.j by omega, GR] at a3
        simp only [Nat.zero_add] at a2
        omega
      have hc : ∀ i < fr.cB.j, cutS fr G i ≤ M v n := by
        intro i hi
        have a3 := lag_anti fr hGa hGb (fr.cB.j - i) i (by omega)
        rw [show i + (fr.cB.j - i) = fr.cB.j by omega, GR] at a3
        have a2 := lag_anti fr hGa hGb i 0 (by omega)
        simp only [Nat.zero_add] at a2
        unfold cutS
        omega
      have gV := fixed_grid fr hGa hGb hs hc (by rw [GR]; exact gR0) 0 (Nat.zero_le _)
      have sg := gain_seg_p fU (by linarith) Uns (G 0).fusY (G 0).one_lt.le h gV hpU
      have rV' := reU.seg sg
      rw [VY] at rV'
      obtain ⟨K, hK, rK⟩ := ord2 _ _ rV'
      refine ⟨K, 0, rK, ?_, Or.inr ?_⟩
      · have := Nat.le_mul_of_pos_left fr.cA.j gL1; omega
      · have := Nat.le_mul_of_pos_left fr.cA.j gL1; omega
  obtain ⟨K3, c3, r3, hK3, hC⟩ := extra
  -- join the four reaches of one visit
  have j12 := reach_join (toV fr).fusY r1 r2
  have j123 := reach_join (toV fr).fusY j12 r3
  have jall := reach_join (toV fr).fusY j123 rc
  refine ⟨_, _, jall, rows_of_bounds fr e1 kM ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have := Nat.le_mul_of_pos_left fr.cB.j gM1
    have := le_max_left K1 K2
    have := le_max_left (max K1 K2) K3
    have := le_max_left (max (max K1 K2) K3) (Leaf_planrowsk.PlanSteps.prec
      (plan2q data hk fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch))
    omega
  · have := Nat.le_mul_of_pos_left fr.cA.j gL1
    have := le_max_right K1 K2
    have := le_max_left (max K1 K2) K3
    have := le_max_left (max (max K1 K2) K3) (Leaf_planrowsk.PlanSteps.prec
      (plan2q data hk fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch))
    omega
  · have := le_max_right (max K1 K2) K3
    have := le_max_left (max (max K1 K2) K3) (Leaf_planrowsk.PlanSteps.prec
      (plan2q data hk fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch))
    omega
  · intro ra
    have gm : gMate fr = 2 := by unfold gMate; rw [if_pos ra]
    have := le_max_left K1 K2
    have := le_max_left (max K1 K2) K3
    have := le_max_left (max (max K1 K2) K3) (Leaf_planrowsk.PlanSteps.prec
      (plan2q data hk fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch))
    rw [gm] at hK1
    omega
  · intro rb
    have gl : gLarger fr = 2 := by unfold gLarger; rw [if_pos rb]
    have := le_max_right K1 K2
    have := le_max_left (max K1 K2) K3
    have := le_max_left (max (max K1 K2) K3) (Leaf_planrowsk.PlanSteps.prec
      (plan2q data hk fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch))
    rw [gl] at hK2
    omega
  · have := le_max_right (max K1 K2) K3
    have := le_max_left (max (max K1 K2) K3) (Leaf_planrowsk.PlanSteps.prec
      (plan2q data hk fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch))
    have := le_max_right (max (max c1' 0) c3)
      ((plan2q data hk fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch).c1 +
        (plan2q data hk fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch).iB +
        (plan2q data hk fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch).iA)
    have i1 : (plan2q data hk fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch).iB = fr.cB.j - 1 := rfl
    have i2 : (plan2q data hk fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch).iA = fr.cA.j := rfl
    omega

/-- **The `U = V′` exclusion**: at a fixed lag the two corners `U = (a + N₀)/2`
(order 1's, witness of the top) and `V′ = yA j_A = (α + N)/2` (order 2's) differ. -/
def TopParity : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ} (_data : Integration.Local P v X V r n D l H)
    {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → e = 1 → D + 2 ≠ M v n → ∀ R0 : VFrame,
    R0.a = Splits.sj fr.cA.core fr.cA.j → R0.b.val = Splits.sj fr.cB.core fr.cB.j → v < R0.Y →
    0 < fr.cA.j → 0 < fr.cB.j → R0.s = fr.s →
    (fr.cA.core + R0.N) / 2 ≠ yA fr fr.cA.j

/-- **No crossing** (`β ≤ a`): U is `L 0 = H_{j_B}`, the frame `(a, β)` at the top's witness. -/
theorem rows_above_two_noncross {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (e1 : e = 1) (hb : D + 2 ≠ M v n) (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hR : v < R0.Y)
    (ja : 0 < fr.cA.j) (jb : 0 < fr.cB.j) (hc : R0.b.val ≤ fr.cA.core)
    (par : R0.s = fr.s → (fr.cA.core + R0.N) / 2 ≠ yA fr fr.cA.j) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := by
  have fv := data.fv
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have kM : k + 1 = M v n := by
    rcases Leaf_headlevel.column data hk he with ⟨-, h, -⟩ | ⟨h, -, -⟩
    · exact absurd h hb
    · exact h
  obtain ⟨-, gR0, zR⟩ := above_entry data hk fr he R0 R0a R0b hR
  rw [kM] at gR0
  have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
  have hA1 := runA_height fr ja
  have aP : fr.cA.core + 1 ≤ P := by
    linarith [Leaf_headrow.core_le_stage fr.cA, fr.cA.stage_le, data.cut]
  obtain ⟨L, hL⟩ := beta_frames data fr R0 R0a hc
  have hLa : ∀ i ≤ fr.cA.j, (L i).a = Splits.sj fr.cA.core i := fun i hi => (hL i hi).1
  have hLb : ∀ i ≤ fr.cA.j, (L i).b = R0.b := fun i hi => (hL i hi).2.1
  have hLN : ∀ i ≤ fr.cA.j, (L i).N = R0.N := fun i hi => (hL i hi).2.2
  have crossB : Splits.sj fr.cB.core fr.cB.j ≤ fr.cA.core := by rw [← R0b]; exact hc
  obtain ⟨Hm, Hm0, hm⟩ := mate_frames data hk fr le_rfl crossB
  have hHa : ∀ i ≤ fr.cB.j, (Hm i).a = fr.cA.core := fun i hi => (hm i hi).1
  have hHb : ∀ i ≤ fr.cB.j, (Hm i).b.val = Splits.sj fr.cB.core i := fun i hi => (hm i hi).2
  have L0e : L 0 = Hm fr.cB.j :=
    vframe_eq (by rw [hLa 0 (Nat.zero_le _), hHa _ le_rfl, Leaf_runarith.sj_zero])
      (by rw [hLb 0 (Nat.zero_le _), hHb _ le_rfl, R0b])
  have LY : ∀ t ≤ fr.cA.j, (L t).Y = (Splits.sj fr.cA.core t + R0.N) / 2 := fun t ht => by
    show ((L t).a + (L t).N) / 2 = _
    rw [hLa t ht, hLN t ht]
  have RY : R0.Y = (Splits.sj fr.cA.core fr.cA.j + R0.N) / 2 := by
    show (R0.a + R0.N) / 2 = _
    rw [R0a]
  have UY : (Hm fr.cB.j).Y = (Splits.sj fr.cA.core 0 + R0.N) / 2 := by
    rw [← L0e, LY 0 (Nat.zero_le _)]
  have gU : EnxLimit.Grid (Hm fr.cB.j).Y (M v n) := by
    rw [UY]
    exact half_grid (a := fr.cA.core) (N := R0.N) (j := fr.cA.j) (g := M v n) (by omega)
      (by rw [← RY]; exact gR0) 0 (Nat.zero_le _)
  have UR : (Hm fr.cB.j).Y < R0.Y := by
    rw [UY, RY]
    have := sj_lt_sj fa0 ja
    linarith
  have NPU : (Hm fr.cB.j).N ≤ P := by
    have h1 := Leaf_rowcases.vN_le (Hm fr.cB.j)
    rw [hHa _ le_rfl] at h1
    linarith [Leaf_headrow.core_le_stage fr.cA, fr.cA.stage_le, data.cut]
  have Uns : ¬ IsSucc (Hm fr.cB.j).Y :=
    smaller_not_succ data.ih (Hm fr.cB.j) (by rw [hHa _ le_rfl]; exact fr.cA.limit) NPU
  have Uv : (Hm fr.cB.j).Y ≤ v :=
    mate_pos_le_v data fr (Hm fr.cB.j) (hHa _ le_rfl) (by linarith)
  have rU : ∃ p c, M v n ≤ p ∧ Reach v n (Hm fr.cB.j).Y p c :=
    ⟨M v n, 0, le_rfl, reach_entry fv n (Hm _).fusY (Hm _).one_lt.le Uv gU le_rfl (Chain.nil _ _)⟩
  have gl : gMate fr = 0 ∨ (gMate fr = 1 ∧ Limit fr.cA.core) ∨
      (gMate fr = 2 ∧ HasLeftRank 2 fr.cA.core) := by
    rcases gMate_spec fr with h | h
    · exact Or.inr (Or.inl ⟨h, fr.cA.limit⟩)
    · exact Or.inr (Or.inr h)
  have ord1 : ∀ p c, Reach v n (Hm fr.cB.j).Y p c →
      ∃ K c', p + gMate fr * fr.cB.j ≤ K ∧ Reach v n fr.Y K c' := by
    intro p c re
    have h := srun_reach2 data fr (G := Hm) (A := fr.cA.core) (j := fr.cB.j) hHa hHb fa0 aP gl re 0
      (Nat.zero_le _)
    have g := srun_gain2 data fr hHa hHb (le_refl p) (gMate_spec fr) 0 (Nat.zero_le _)
    rw [Hm0, toV_Y] at h
    exact ⟨_, 0, by simpa using g, h⟩
  exact above_two_core data hk fr he e1 hb R0 R0a R0b hR ja jb (Hm fr.cB.j).Y (Hm _).fusY
    (Hm _).one_lt.le gU Uns UR rU ord1
    (fun hs h => par hs (by rw [← h, UY, Leaf_runarith.sj_zero]))

/-- **The crossing** (`a < β`, so `a = b`, lag zero): U is `pairY a β`, order 1's second run is
`cross_walk_gain` from it. -/
theorem rows_above_two_cross {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (e1 : e = 1) (hb : D + 2 ≠ M v n) (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hR : v < R0.Y)
    (ja : 0 < fr.cA.j) (jb : 0 < fr.cB.j) (cross : fr.cA.core < R0.b.val)
    (par : R0.s = fr.s → (fr.cA.core + R0.N) / 2 ≠ yA fr fr.cA.j) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := by
  have fv := data.fv
  have kM : k + 1 = M v n := by
    rcases Leaf_headlevel.column data hk he with ⟨-, h, -⟩ | ⟨h, -, -⟩
    · exact absurd h hb
    · exact h
  obtain ⟨-, gR0, zR⟩ := above_entry data hk fr he R0 R0a R0b hR
  rw [kM] at gR0
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have crossB : fr.cA.core < Splits.sj fr.cB.core fr.cB.j := by rw [← R0b]; exact cross
  obtain ⟨-, ba, hY⟩ := frame_cross_low data fr crossB
  have aP : fr.cA.core + 1 ≤ P := by
    have h1 := fr.cA.stage_le
    have h2 := Leaf_headrow.core_le_stage fr.cA
    have h3 := data.cut
    linarith
  have lowR : R0.a < R0.b.val + 1 := by
    rw [R0a, R0b]; have := xsj_lt fr.cA.core fr.cA.j; linarith
  have NPR : R0.N ≤ P := by
    have h1 := Leaf_rowcases.vN_le R0
    rw [hα] at h1
    have h2 := fr.cA.stage_le
    linarith [data.cut]
  obtain ⟨-, βα, hR0⟩ := proj_low data.ih R0.proj NPR lowR
  have R0Y : R0.Y = pairY (Splits.sj fr.cA.core fr.cA.j) (Splits.sj fr.cB.core fr.cB.j) := by
    show (R0.a + R0.N) / 2 = _
    rw [hR0, R0a, R0b]
  have R0N : R0.N = Splits.sj fr.cB.core fr.cB.j + 1 := by
    have h : (R0.a + R0.N) / 2 = pairY R0.a R0.b.val := hR0
    unfold pairY at h
    rw [← R0b]
    linarith
  have hA1 := runA_height fr ja
  have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
  have gL := cross_L_grid (a := fr.cA.core) (j := fr.cA.j) (c := Splits.sj fr.cB.core fr.cB.j)
    (g := M v n) (by omega) (by rw [← R0Y]; exact gR0) 0 (Nat.zero_le _)
  have β1 := xsj_lt fr.cB.core fr.cB.j
  have legU : |Splits.sj fr.cB.core fr.cB.j - fr.cA.core| < 1 :=
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have UP : (Splits.sj fr.cB.core fr.cB.j + fr.cA.core + 1) / 2 ≤ P := by linarith
  have lU := S3Core.limit_midpoint data.ih UP (InteriorPrefix.nil _) legU (fus_sj fb0 fr.cB.j)
    fr.cA.limit
  have eU : pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j) =
      (Splits.sj fr.cB.core fr.cB.j + fr.cA.core + 1) / 2 := by
    rw [Leaf_runarith.sj_zero]; unfold pairY; ring
  have fU : IsFusible (pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j)) := by
    rw [eU]; exact lU.1
  have Uns : ¬ IsSucc (pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j)) := by
    rw [eU]; exact lU.2.2
  have a1 := WalkAdapter.core_one fr.cA
  have U1 : 1 ≤ pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j) := by
    rw [eU]; linarith
  have UR : pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j) < R0.Y := by
    rw [R0Y]
    have := sj_lt_sj fa0 ja
    unfold pairY
    linarith
  have Uv : pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j) ≤ v :=
    limit_le_v fv fU (by linarith) (by rw [eU]; exact lU.2.2) (by linarith)
  have rU : ∃ p c, M v n ≤ p ∧
      Reach v n (pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j)) p c :=
    ⟨M v n, 0, le_rfl, reach_entry fv n fU U1 Uv gL le_rfl (Chain.nil _ _)⟩
  have ord1 : ∀ p c, Reach v n (pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j)) p c →
      ∃ K c', p + gMate fr * fr.cB.j ≤ K ∧ Reach v n fr.Y K c' := by
    intro p c re
    obtain ⟨P1, hP1, c1, re1⟩ := cross_walk_gain (g := gMate fr) data.ih fr.cA.limit fb0 a1 ba
      crossB aP (gMate_spec fr) re
    rw [← hY] at re1
    exact ⟨P1, c1, hP1, re1⟩
  exact above_two_core data hk fr he e1 hb R0 R0a R0b hR ja jb _ fU U1 gL Uns UR rU ord1
    (fun hs h => par hs (by rw [← h, eU, R0N]; ring))

/-- **`CarryAboveTwo` from the corner exclusion**. -/
theorem carryAboveTwo_of_parity (hp : TopParity) : Leaves18.CarryAboveTwo := by
  intro P v X V r n D l H data k hk fr e he _ e1 hb R0 R0a R0b hR ja jb
  have par := fun hs => hp data hk fr e he e1 hb R0 R0a R0b hR ja jb hs
  by_cases cr : fr.cA.core < R0.b.val
  · exact rows_above_two_cross data hk fr he e1 hb R0 R0a R0b hR ja jb cr par
  · exact rows_above_two_noncross data hk fr he e1 hb R0 R0a R0b hR ja jb (not_lt.mp cr) par

end Corner

/-! ## 3. The corner exclusion `U ≠ V′`

At a fixed lag s, `U = V′` reads `α − a = 2^{−s}(β − b)` (both projections share `x = T^s α`,
`disp_formula`). Both sides are differences `b_d − b_{d+j}` with `j > 0`, exact on grid `d + j`
(`bits_exact`), so `h(α) = s + h(β)` and `h(x) = h(β)` (`iterate_height`). If x is a limit the top has a
limit larger argument after descent (`midpoint_rank`); otherwise x and β are successors of one height q,
odd on grid q, so their fusion lies on grid q with height at least q + 1 (`fuse_lb`) and is a limit, which
strict lifting carries to the top (`rank_iff`). Either way the top `Sv` would be a limit below `Z v`, hence at
most v. -/

/-- `b_d − b_E` (d < E) lies on no grid below E. -/
theorem bits_not_grid {d E j : ℕ} (hd : d < E) (hj : j < E) :
    ¬ EnxLimit.Grid (bit d - bit E) j := by
  intro g
  obtain ⟨t, rfl⟩ : ∃ t, E = t + 1 := ⟨E - 1, by omega⟩
  have g1 : EnxLimit.Grid (bit d - bit (t + 1)) t := gUp g (by omega)
  have g2 : EnxLimit.Grid (bit (t + 1)) t := by
    have h := gSub (gUp (plan_bit_grid d) (show d ≤ t by omega)) g1
    rwa [show bit d - (bit d - bit (t + 1)) = bit (t + 1) by ring] at h
  exact Splits.not_grid_half t g2

/-- Two such differences agree only with equal lower exponents `E`. -/
theorem bits_exact {d E d' E' : ℕ} (hd : d < E) (hd' : d' < E')
    (h : bit d - bit E = bit d' - bit E') : E = E' := by
  rcases lt_trichotomy E E' with lt | eq | gt
  · exfalso
    have g : EnxLimit.Grid (bit d - bit E) E :=
      gSub (gUp (plan_bit_grid d) hd.le) (plan_bit_grid E)
    rw [h] at g
    exact bits_not_grid hd' lt g
  · exact eq
  · exfalso
    have g : EnxLimit.Grid (bit d' - bit E') E' :=
      gSub (gUp (plan_bit_grid d') hd'.le) (plan_bit_grid E')
    rw [← h] at g
    exact bits_not_grid hd gt g

theorem sj_sub_bits (x : ℚ) (j : ℕ) :
    Splits.sj x j - x = bit (hmax x) - bit (hmax x + j) := by
  unfold Splits.sj
  simp only [bit, pow_add, pow_succ]
  field_simp
  ring

/-- Two points exact on grid `m + 1` (odd numerators) sum onto grid m. -/
theorem odd_add_grid {x y : ℚ} {m : ℕ} (hx : EnxLimit.Grid x (m + 1)) (nx : ¬ EnxLimit.Grid x m)
    (hy : EnxLimit.Grid y (m + 1)) (ny : ¬ EnxLimit.Grid y m) : EnxLimit.Grid (x + y) m := by
  obtain ⟨X, rfl⟩ := hx
  obtain ⟨Y, rfl⟩ := hy
  have oX : X % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one X with h | h
    · exfalso
      apply nx
      refine ⟨X / 2, ?_⟩
      have e : (X : ℚ) = 2 * ((X / 2 : ℤ) : ℚ) := by exact_mod_cast (by omega : X = 2 * (X / 2))
      rw [e, pow_succ]
      field_simp
    · exact h
  have oY : Y % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one Y with h | h
    · exfalso
      apply ny
      refine ⟨Y / 2, ?_⟩
      have e : (Y : ℚ) = 2 * ((Y / 2 : ℤ) : ℚ) := by exact_mod_cast (by omega : Y = 2 * (Y / 2))
      rw [e, pow_succ]
      field_simp
    · exact h
  refine ⟨(X + Y) / 2, ?_⟩
  have e : (X : ℚ) + Y = 2 * (((X + Y) / 2 : ℤ) : ℚ) := by
    exact_mod_cast (by omega : X + Y = 2 * ((X + Y) / 2))
  rw [← add_div, e, pow_succ]
  field_simp

section Parity
variable {P v X V : ℚ} {H k : ℕ}
open Leaf_lowering Leaf_entry Leaf_toplag Leaf_abovev Leaf_abovev2

/-- **`TopParity` holds**. -/
theorem topParity : TopParity := by
  intro P v X V r n D l H data k hk fr e he e1 hb R0 R0a R0b hR ja jb hs hU
  have fv := data.fv
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have fα : IsFusible R0.a := by rw [hα]; exact fr.cA.lag.1
  have αP : R0.a + 1 ≤ P := by rw [hα]; have := fr.cA.stage_le; linarith [data.cut]
  have NP : R0.N ≤ P := by
    have := Leaf_rowcases.vN_le R0; rw [hα] at this; linarith
  have RS := top_eq_Sv data hk fr he e1 hb R0 R0a R0b hR
  -- the top is not a limit
  have notLim : ¬ HasLeftRank 1 ((R0.a + R0.N) / 2) := by
    intro r1
    have lY : Limit R0.Y := S3Core.limit_of_rank_one r1
    have := limit_le_v fv R0.fusY (by linarith [R0.one_lt]) lY.2.2
      (by rw [RS]; linarith [gapOf_pos v])
    linarith
  -- order 2's corner V′ = (α, b) at the frame lag
  obtain ⟨G, hG⟩ := smaller_frames_free data hk fr
  have hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage := fun i hi => (hG i hi).1
  have hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i := fun i hi => (hG i hi).2
  have VY : (G 0).Y = yA fr fr.cA.j := stage_Y data hk fr hGa hGb
  have foot := foot_lag data hk fr (hGa 0 (Nat.zero_le _)) (hGb 0 (Nat.zero_le _))
  have dR := disp_formula R0
  have dG := disp_formula (G 0)
  have Ga : (G 0).a = R0.a := (hGa 0 (Nat.zero_le _)).trans hα.symm
  have Gb : (G 0).b.val = fr.cB.core := by rw [hGb 0 (Nat.zero_le _), Leaf_runarith.sj_zero]
  have Gs : (G 0).s = R0.s := foot.trans hs.symm
  rw [Ga, Gb, Gs] at dG
  have RY : R0.Y = (R0.a + R0.N) / 2 := rfl
  -- α − a = 2^{−s}(β − b)
  have key : R0.a - fr.cA.core = (R0.b.val - fr.cB.core) / 2 ^ R0.s := by
    have hUV : (fr.cA.core + R0.N) / 2 = (G 0).Y := by rw [hU, VY]
    rw [dG] at hUV
    have e1' : (R0.b.val + 1 - T^[R0.s] R0.a) / 2 ^ (R0.s + 1) =
        ((R0.b.val + 1 - T^[R0.s] R0.a) / 2 ^ R0.s) / 2 := by rw [pow_succ, div_div]
    have e2' : (fr.cB.core + 1 - T^[R0.s] R0.a) / 2 ^ (R0.s + 1) =
        ((fr.cB.core + 1 - T^[R0.s] R0.a) / 2 ^ R0.s) / 2 := by rw [pow_succ, div_div]
    have e3' : (R0.b.val - fr.cB.core) / 2 ^ R0.s =
        (R0.b.val + 1 - T^[R0.s] R0.a) / 2 ^ R0.s - (fr.cB.core + 1 - T^[R0.s] R0.a) / 2 ^ R0.s := by
      rw [div_sub_div_same]; congr 1; ring
    linarith
  -- the exponents: h(a) + j_A = s + h(b) + j_B
  have lhs : R0.a - fr.cA.core = bit (hmax fr.cA.core) - bit (hmax fr.cA.core + fr.cA.j) := by
    rw [R0a]; exact sj_sub_bits _ _
  have rhs : (R0.b.val - fr.cB.core) / 2 ^ R0.s =
      bit (R0.s + hmax fr.cB.core) - bit (R0.s + hmax fr.cB.core + fr.cB.j) := by
    rw [R0b, sj_sub_bits]
    simp only [bit, pow_add]
    field_simp
  have hE := bits_exact (by omega) (by omega) (lhs.symm.trans (key.trans rhs))
  have hαh : hmax R0.a = hmax fr.cA.core + fr.cA.j := by rw [R0a]; exact hmax_sj fa0 _
  have hβh : hmax R0.b.val = hmax fr.cB.core + fr.cB.j := by rw [R0b]; exact hmax_sj fb0 _
  -- x = T^s α has the height of β
  have b1 : 1 ≤ R0.b.val := by
    rw [R0b]; linarith [S3Core.sj_ge fr.cB.core fr.cB.j, WalkAdapter.core_one fr.cB]
  obtain ⟨fx, -, hx⟩ := Leaf_smalledge.iterate_height data.ih fα (by linarith) R0.s
    (fun i hi => by have := R0.proj.1.2 i hi; linarith)
  have xb : R0.b.val ≤ T^[R0.s] R0.a := R0.proj.2.2.2.1
  have hxq : hmax (T^[R0.s] R0.a) = hmax R0.b.val := by omega
  by_cases sx : IsSucc (T^[R0.s] R0.a)
  · -- x and β successors on one exact grid q: the local fusion is a limit
    have sβ : IsSucc R0.b.val := by
      have h := Theorem6.run_point_succ' fb0 (fr.cB.j - 1)
      rw [show fr.cB.j - 1 + 1 = fr.cB.j by omega, ← R0b] at h
      exact h
    obtain ⟨m, hm⟩ : ∃ m, hmax R0.b.val = m + 1 := ⟨hmax R0.b.val - 1, by omega⟩
    have exactG : ∀ z : ℚ, IsFusible z → IsSucc z → hmax z = m + 1 →
        EnxLimit.Grid z (m + 1) ∧ ¬ EnxLimit.Grid z m := by
      intro z fz sz hz
      obtain ⟨p, fp, ep⟩ := sz
      refine ⟨Splits.gridF fz (by omega), fun g => ?_⟩
      have c := succ_choice fp m (by rw [← ep]; omega)
      rw [← ep] at c
      exact c g
    obtain ⟨gx, nx⟩ := exactG _ fx sx (hxq.trans hm)
    obtain ⟨gβ, nβ⟩ := exactG _ R0.b.2.1 sβ hm
    have gsum := odd_add_grid gx nx gβ nβ
    have gw : EnxLimit.Grid ((T^[R0.s] R0.a + R0.b.val + 1) / 2) (m + 1) :=
      plan_div_grid (gAdd gsum (gOne m)) 1
    have legx : |T^[R0.s] R0.a - R0.b.val| < 1 := S3Link.leg R0.proj
    obtain ⟨fw, hw, -⟩ := Splits.fuse_lb fx R0.b.2.1 legx rfl
    have nsw : ¬ IsSucc ((T^[R0.s] R0.a + R0.b.val + 1) / 2) := by
      intro sw
      obtain ⟨p, fp, ep⟩ := sw
      have c := succ_choice fp (m + 1) (by rw [← ep]; omega)
      rw [← ep] at c
      exact c gw
    have lw : Limit ((T^[R0.s] R0.a + R0.b.val + 1) / 2) := ⟨fw, by linarith, nsw⟩
    have lift := S3Link.strict_lift data.ih fα R0.proj NP
    exact notLim ((rank_iff lift data.ih (by linarith [R0.proj.2.1.1, NP]) 1).mpr
      (Limit.hasLeftRank lw))
  · -- x a limit: the top has a limit larger argument after descent
    have lx : Limit (T^[R0.s] R0.a) := ⟨fx, by linarith, sx⟩
    have r := S3Link.midpoint_rank (m := 1) (k := 0) data.ih fα R0.proj NP (Limit.hasLeftRank lx)
      R0.b.2.1
    exact notLim (by simpa using r)

/-- **`CarryAboveTwo` holds.** -/
theorem carryAboveTwo : Leaves18.CarryAboveTwo := carryAboveTwo_of_parity topParity

end Parity

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaves19

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.gain_seg_p
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.half_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.runB_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.top_eq_Sv
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.fixed_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.srun_lag_rise
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.entry_step2
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.rows_of_bounds
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.above_two_core
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.rows_above_two_noncross
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.rows_above_two_cross
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.carryAboveTwo_of_parity
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.bits_exact
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.odd_add_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.topParity
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves19.carryAboveTwo
