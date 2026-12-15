-- `LeafResetReach`: Col33T's field 4 (ResetReach) with no hypothesis. and
module

public import Fusible.LeafCol33E
public import Fusible.LeafSmallEdge

@[expose] public section

/-! **ResetReach: every non-one-bit run step is a walk segment from the old frame.**

`LeafCol33E`'s `Col33T` asks, for each step of the four runs that is not a one-bit erasure, a fresh
`Reach` of the new frame at a stated precision with a floor (`sStep`, `aStep`, `s1Step`,
`Leg1.lStep`). This module supplies all four, with no hypothesis. The step is never a fresh visit
from v here: it is a segment from the old frame, which the run walk has just reached.

* **The new frame is on the old frame's grid** ((10) at the old frame: "at fixed lag
  every step is on the current grid … at a visit this follows from K − s₀ ≥ h(γ)+2"):
  `smaller_target_grid` (same larger argument and lag) and `larger_target_grid` (same witness).
  So a grid visit reaches it with no loss (`grid_seg`), and from a non-successor source the limit
  move adds one place first (`gain_seg`).
* **A lag rise is the smaller reset** ("use the smaller reset"):
  `lagRise_seg` runs `LeafSmallEdge`'s next edge E and `reset_smaller_gap` from the visited old
  projection. It lands at `p − s + 4 + s'`: at least one place more, and `K − s_current` never
  falls.
* **The resets' precisions are the runs' own** (`updS`, `updA`, `updL`): the reset precision of
  step i is the run's tracked precision at i, so every floor of `Col33T` follows from the run's
  invariants (`srun_floor`, `srun_lag`, `srun_gain`, `arun_gain`, `lrun_floor`).
* `col33T_of_C`: `Col33C` (= `Col33T` without the four reset fields) gives `Col33T`.
  `leg1_exists` gives `Leg1` from a reach of its top. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
noncomputable section

/-! ## 1. The new frame lies on the old frame's grid ((10)) -/

/-- **A larger-run step lands on the old grid** ((10) at the old frame f). Lowering the larger
argument at the same witness N gives a Y on grid `h(Y_f)`: N is on grid `h(Y_f) − 1` by
`N − a = (b+1−T^s a)/2^s` and `s+1+max(h(T^s a), h(b)) ≤ h(Y_f)`. -/
theorem larger_target_grid (f g : VFrame) (ffa : IsFusible f.a) (fga : IsFusible g.a)
    (hN : g.N = f.N) (ha : hmax g.a ≤ hmax f.a) : EnxLimit.Grid g.Y (hmax f.Y) := by
  have hA := frame_hA f
  have hB := frame_hB f
  have m1 := le_max_left (hmax (T^[f.s] f.a)) (hmax f.b.val)
  have m2 := le_max_right (hmax (T^[f.s] f.a)) (hmax f.b.val)
  have fx : IsFusible (T^[f.s] f.a) := f.proj.2.2.1
  have gx : EnxLimit.Grid (T^[f.s] f.a) (hmax f.Y - f.s - 1) := Splits.gridF fx (by omega)
  have gb : EnxLimit.Grid f.b.val (hmax f.Y - f.s - 1) := Splits.gridF f.b.2.1 (by omega)
  have q := plan_div_grid (gSub (gAdd gb (gOne _)) gx) f.s
  rw [show hmax f.Y - f.s - 1 + f.s = hmax f.Y - 1 by omega] at q
  have hNf : f.N = f.a + (f.b.val + 1 - T^[f.s] f.a) / 2 ^ f.s := by
    have := f.proj.2.2.2.2.1
    linarith
  have gN : EnxLimit.Grid f.N (hmax f.Y - 1) := by
    rw [hNf]
    exact gAdd (Splits.gridF ffa (by omega)) q
  have gga : EnxLimit.Grid g.a (hmax f.Y - 1) := Splits.gridF fga (by omega)
  have h := plan_half_grid (gAdd gga gN)
  rw [show hmax f.Y - 1 + 1 = hmax f.Y by omega] at h
  show EnxLimit.Grid ((g.a + g.N) / 2) (hmax f.Y)
  rw [hN]
  exact h

/-- **A fixed-lag smaller-run step lands on the old grid** ((10) at the old frame f, by the
displacement formula): same larger argument and lag, a base no higher. -/
theorem smaller_target_grid (f g : VFrame) (ffa : IsFusible f.a) (ha : g.a = f.a)
    (hs : g.s = f.s) (hb : hmax g.b.val ≤ hmax f.b.val) : EnxLimit.Grid g.Y (hmax f.Y) := by
  have hA := frame_hA f
  have hB := frame_hB f
  have m1 := le_max_left (hmax (T^[f.s] f.a)) (hmax f.b.val)
  have m2 := le_max_right (hmax (T^[f.s] f.a)) (hmax f.b.val)
  have fx : IsFusible (T^[f.s] f.a) := f.proj.2.2.1
  have gx : EnxLimit.Grid (T^[f.s] f.a) (hmax f.Y - f.s - 1) := Splits.gridF fx (by omega)
  have gb : EnxLimit.Grid g.b.val (hmax f.Y - f.s - 1) := Splits.gridF g.b.2.1 (by omega)
  have q := plan_div_grid (gSub (gAdd gb (gOne _)) gx) (f.s + 1)
  rw [show hmax f.Y - f.s - 1 + (f.s + 1) = hmax f.Y by omega] at q
  rw [disp_formula g, ha, hs]
  exact gAdd (Splits.gridF ffa (by omega)) q

/-! ## 2. The three segments -/

/-- **Grid visit: no loss**. From the cell over y at any precision p, a point
z ≤ y on a grid at most `h(y)+1` is reached at precision p. -/
theorem grid_seg {y z : ℚ} {p G : ℕ} (fy : IsFusible y) (fz : IsFusible z) (z1 : 1 ≤ z)
    (zy : z ≤ y) (gz : EnxLimit.Grid z G) (hG : G ≤ hmax y + 1) : Seg y p z p 0 := by
  intro n hn
  obtain ⟨d, m, tr, prec, -⟩ := grid_visit_trace fz fy (by linarith) zy n G gz (by omega)
  exact ⟨d, m, tr.lower (by linarith), Nat.zero_le _, by omega⟩

/-- **Limit move, then grid visit: one place gained** (a departure
from a non-successor gains). From a non-successor y, a point z < y on a grid at most `h(y)+1` is
reached at precision p + 1. -/
theorem gain_seg {y z : ℚ} {p G : ℕ} (fy : IsFusible y) (y0 : 0 < y) (ns : ¬ IsSucc y)
    (fz : IsFusible z) (z1 : 1 ≤ z) (zy : z < y) (gz : EnxLimit.Grid z G)
    (hG : G ≤ hmax y + 1) : Seg y p z (p + 1) 0 := by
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

/-- **A lag rise is the smaller reset**. Frames f = (a, b, s) and
g = (a, b', s') with s < s' and h(b') ≤ h(b): `LeafSmallEdge`'s next edge E at `T^s a`
(`next_edge_gap`), the mark lift at the old projection (`S3Link.markLift`) and
`reset_smaller_gap` give a segment from f's cell at precision p to g at `p − s + 4 + s'`. Every
input of `reset_smaller_gap` follows from (10) at f: `s' ≤ h(a) ≤ h(Y_f) − 1`. -/
theorem lagRise_seg {P : ℚ} (ih : IH P) {f g : VFrame} (fa : IsFusible f.a) (aP : f.a + 1 ≤ P)
    (ha : g.a = f.a) (lt : f.s < g.s) (hb : hmax g.b.val ≤ hmax f.b.val) (p : ℕ) :
    Seg f.Y p g.Y (p - f.s + 4 + g.s) 0 := by
  intro n hn
  have NP : f.N ≤ P := by have := Leaf_rowcases.vN_le f; linarith
  have pr₁ : S3Project.Projection g.b f.a g.s g.N := by rw [← ha]; exact g.proj
  obtain ⟨E, bp, xE, EY, gE, gap⟩ := Leaf_smalledge.next_edge_gap ih fa f.proj NP aP pr₁ lt n
  have L := S3Link.markLift ih fa f.proj NP
  have gb : EnxLimit.Grid g.b.val (hmax g.b.val) := Splits.gridF g.b.2.1 le_rfl
  have gm := Leaf_smalledge.new_mid_grid ih fa (by linarith) pr₁ gb
  have sa := Leaf_smalledge.lag_le_height ih fa (by linarith) pr₁.1
  have fnew : IsFusible ((f.a + g.N) / 2) := pr₁.2.2.2.2.2.1
  have hA := frame_hA f
  have hB := frame_hB f
  have m2 := le_max_right (hmax (T^[f.s] f.a)) (hmax f.b.val)
  have e2 : hmax f.Y = hmax ((f.a + f.N) / 2) := rfl
  have sK : f.s ≤ hmax ((f.a + f.N) / 2) + 1 + n := by omega
  have lagK : g.s + 2 ≤ hmax ((f.a + f.N) / 2) + 1 + n := by omega
  have fit : max (hmax f.a + 1) (g.s + 1 + hmax g.b.val) + f.s ≤
      2 * (hmax ((f.a + f.N) / 2) + 1 + n) + 2 := by
    rcases le_total (hmax f.a + 1) (g.s + 1 + hmax g.b.val) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  obtain ⟨d, m, tr, -, h2⟩ :=
    Leaf_smalledge.reset_smaller_gap (s' := g.s) L bp xE EY gE fnew gm fit gap sK lagK
  have gY : g.Y = (f.a + g.N) / 2 := by
    show (g.a + g.N) / 2 = _
    rw [ha]
  have g1 : 1 < (f.a + g.N) / 2 := by rw [← gY]; exact g.one_lt
  refine ⟨d, m, ?_, Nat.zero_le _, ?_⟩
  · rw [gY]
    exact tr.lower (by linarith)
  · rw [gY]
    omega

/-! ## 3. The smaller runs (order 2 at the stage α; order 1 at the limit core a) -/

/-- Precision after a smaller step that is not one-bit: the lag-rise reset `p − s + 4 + s'`, else
the grid visit `p + g` (g = 1 when the source is a non-successor, order 1). -/
def jumpS (s s' g p : ℕ) : ℕ := if s < s' then p - s + 4 + s' else p + g

section Runs
variable {P v X V : ℚ} {H k : ℕ}

/-- The smaller run's precision update: one-bit as in `fS`, else the segment's precision. -/
def updS (fr : Frame P v X V H k) (G : ℕ → VFrame) (g i p : ℕ) : ℕ :=
  open Classical in
  if OneS fr G i then hmax (G i).Y + 1 + (p - cutS fr G i) else jumpS (G (i + 1)).s (G i).s g p

/-- **The lag only rises down a smaller run** (`lag_mono`). -/
theorem run_mono (fr : Frame P v X V H k) {G : ℕ → VFrame} {A : ℚ} {j : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = A) (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i)
    {i : ℕ} (hi : i < j) : (G (i + 1)).s ≤ (G i).s := by
  have l0 : S3Project.Lag (G i).b A (G i).s := by
    have h0 := (G i).proj.1
    rwa [hGa i hi.le] at h0
  have l1 : S3Project.Lag (G (i + 1)).b A (G (i + 1)).s := by
    have h1 := (G (i + 1)).proj.1
    rwa [hGa (i + 1) hi] at h1
  exact lag_mono (by rw [hGb i hi.le, hGb (i + 1) hi]; exact sj_le_sj _ (Nat.le_succ i)) l0 l1

/-- **One smaller step**: one-bit (`smaller_jstep`), a lag rise (`lagRise_seg`),
or a fixed-lag grid visit (`grid_seg`; `gain_seg` when the larger argument is a limit). -/
theorem sstep_reach {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {A : ℚ} {j g : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = A) (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i)
    (fA : IsFusible A) (AP : A + 1 ≤ P) (gl : g = 0 ∨ (g = 1 ∧ Limit A))
    {i p c : ℕ} (hi : i < j) (re : Reach v n (G (i + 1)).Y p c) :
    Reach v n (G i).Y (updS fr G g i p) 0 := by
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have hb1 := hGb (i + 1) hi
  have hb0 := hGb i hi.le
  have ha : (G (i + 1)).a = (G i).a := (hGa (i + 1) hi).trans (hGa i hi.le).symm
  have hf : hmax (G (i + 1)).b.val = hmax fr.cB.core + (i + 1) := by
    rw [hb1]; exact hmax_sj fb0 _
  have hg : hmax (G i).b.val = hmax fr.cB.core + i := by rw [hb0]; exact hmax_sj fb0 _
  unfold updS
  by_cases h : OneS fr G i
  · rw [if_pos h]
    have gB := frame_hB (G i)
    have m := le_max_right (hmax (T^[(G i).s] (G i).a)) (hmax (G i).b.val)
    have st : RunStep v n (G (i + 1)).Y (G i).Y (hmax fr.cB.core + i + 1 + (G i).s + 1)
        ((G (i + 1)).s = (G i).s) p c (hmax (G i).Y + 1 + (p - cutS fr G i)) 0 :=
      Or.inl ⟨h.1, h.2, le_rfl, Nat.zero_le _⟩
    exact jwalk_reach (smaller_jstep (e := hmax fr.cB.core + i + 1) ha
      (by rw [hb1, hb0]; exact Leaf_runarith.sj_succ_sub _ i) (by omega) (by omega) st) re
  · rw [if_neg h]
    have fA1 : IsFusible (G (i + 1)).a := by rw [hGa (i + 1) hi]; exact fA
    have AP1 : (G (i + 1)).a + 1 ≤ P := by rw [hGa (i + 1) hi]; exact AP
    have hhb : hmax (G i).b.val ≤ hmax (G (i + 1)).b.val := by omega
    have mono := run_mono fr hGa hGb hi
    unfold jumpS
    by_cases lt : (G (i + 1)).s < (G i).s
    · rw [if_pos lt]
      exact (re.seg (lagRise_seg data.ih fA1 AP1 ha.symm lt hhb p)).weaken le_rfl
        (Nat.zero_le _)
    · rw [if_neg lt]
      have hs : (G (i + 1)).s = (G i).s := by omega
      have gz := smaller_target_grid (G (i + 1)) (G i) fA1 ha.symm hs.symm hhb
      have eY : (G (i + 1)).Y = (G i).Y + bit (cutS fr G i) :=
        yS_step fr (G := G) ha (fun m hm => by
          rcases hm with hm | hm
          · rw [hm]; exact hb0
          · rw [hm]; exact hb1) hs
      have zy : (G i).Y < (G (i + 1)).Y := by rw [eY]; linarith [bit_pos (cutS fr G i)]
      rcases gl with rfl | ⟨rfl, lA⟩
      · exact (re.seg (grid_seg (p := p) (G (i + 1)).fusY (G i).fusY (G i).one_lt.le zy.le gz
          (by omega))).weaken (by omega) (Nat.zero_le _)
      · have la : Limit (G (i + 1)).a := by rw [hGa (i + 1) hi]; exact lA
        have NP : (G (i + 1)).N ≤ P := by
          have := Leaf_rowcases.vN_le (G (i + 1))
          linarith
        have ns := smaller_not_succ data.ih (G (i + 1)) la NP
        exact (re.seg (gain_seg (p := p) (G (i + 1)).fusY
          (by linarith [(G (i + 1)).one_lt]) ns (G i).fusY (G i).one_lt.le zy gz
          (by omega))).weaken le_rfl (Nat.zero_le _)

/-- **The smaller run reaches every frame at its tracked precision**, from a reach of its top. -/
theorem srun_reach {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {A : ℚ} {j g q c : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = A) (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i)
    (fA : IsFusible A) (AP : A + 1 ≤ P) (gl : g = 0 ∨ (g = 1 ∧ Limit A))
    (top : Reach v n (G j).Y q c) :
    ∀ i ≤ j, Reach v n (G i).Y (posPrec j q (updS fr G g) i) 0 := by
  have key : ∀ m i, j - i = m → i ≤ j →
      Reach v n (G i).Y (posPrec j q (updS fr G g) i) 0 := by
    intro m
    induction m with
    | zero =>
      intro i e hi
      obtain rfl : i = j := by omega
      rw [posPrec_above le_rfl]
      exact top.weaken le_rfl (Nat.zero_le _)
    | succ m ih =>
      intro i e hi
      have hij : i < j := by omega
      rw [posPrec_step hij]
      exact sstep_reach data fr hGa hGb fA AP gl hij (ih (i + 1) (by omega) (by omega))
  exact fun i hi => key _ i rfl hi

/-- **No step lowers the precision**: the floor at the top is kept. -/
theorem srun_floor (fr : Frame P v X V H k) {G : ℕ → VFrame} {j q L g : ℕ}
    (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i) (hq : L ≤ q) :
    ∀ i, L ≤ posPrec j q (updS fr G g) i :=
  posPrec_floor hq (fun i hi p hp => by
    have cl := cutS_le fr hGb hi.le
    unfold updS
    by_cases h : OneS fr G i
    · rw [if_pos h]; omega
    · rw [if_neg h]; unfold jumpS; split_ifs <;> omega)

/-- **`K − s_current` never falls**: with `s + m_B ≤ K` at the top, every frame of the
run has it at its tracked precision. One-bit and fixed-lag steps keep the lag and do not lower K;
a lag rise lands at `p − s + 4 + s'`. -/
theorem srun_lag (fr : Frame P v X V H k) {G : ℕ → VFrame} {A : ℚ} {j mB q : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = A) (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i)
    (top : (G j).s + mB ≤ q) : ∀ i ≤ j, (G i).s + mB ≤ posPrec j q (updS fr G 0) i := by
  refine posPrec_inv (fun i p => (G i).s + mB ≤ p) top (fun i hi p hp => ?_)
  show (G i).s + mB ≤ updS fr G 0 i p
  have hp' : (G (i + 1)).s + mB ≤ p := hp
  have mono := run_mono fr hGa hGb hi
  have cl := cutS_le fr hGb hi.le
  unfold updS
  by_cases h : OneS fr G i
  · rw [if_pos h]
    have := h.1
    omega
  · rw [if_neg h]; unfold jumpS; split_ifs <;> omega

/-- **The run at the limit mate gains its length**: one place per
step, one-bit (`mate_gain`) or not. -/
theorem srun_gain {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {j q L : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = fr.cA.core) (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i)
    (hq : L ≤ q) : ∀ i ≤ j, L + (j - i) ≤ posPrec j q (updS fr G 1) i :=
  Leaf_rowcases.posPrec_unit hq (fun i hi p hp => by
    have cl := cutS_le fr hGb hi.le
    unfold updS
    by_cases h : OneS fr G i
    · rw [if_pos h]
      have g := mate_gain data fr hGa hGb hi h
      unfold gainS at g
      omega
    · rw [if_neg h]; unfold jumpS; split_ifs <;> omega)

/-! ## 4. The larger run of order 2 (mate b) -/

/-- The larger run's precision update: one-bit as in `fA`, else the limit move and grid visit. -/
def updA (fr : Frame P v X V H k) (i p : ℕ) : ℕ :=
  open Classical in
  if OneA fr i then hmax (yA fr i) + 1 + (p - cutA fr i) else p + 1

/-- **One larger step** (the witness is fixed): one-bit (`larger_jstep`), else a
departure from the limit `Y(S^{i+1} a, b)` (`yA_limit`) and a grid visit (`gain_seg`). -/
theorem astep_reach {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {F : ℕ → VFrame}
    (hF : ∀ i ≤ fr.cA.j, (F i).a = Splits.sj fr.cA.core i ∧ (F i).b = baseOf fr.cB ∧
      (F i).N = fr.N)
    {i p c : ℕ} (hi : i < fr.cA.j) (re : Reach v n (yA fr (i + 1)) p c) :
    Reach v n (yA fr i) (updA fr i p) 0 := by
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  obtain ⟨Fa1, Fb1, FN1⟩ := hF (i + 1) hi
  obtain ⟨Fa0, Fb0, FN0⟩ := hF i hi.le
  have Y1 : (F (i + 1)).Y = yA fr (i + 1) := by unfold VFrame.Y yA; rw [Fa1, FN1]
  have Y0 : (F i).Y = yA fr i := by unfold VFrame.Y yA; rw [Fa0, FN0]
  have hf : hmax (F (i + 1)).a = hmax fr.cA.core + (i + 1) := by rw [Fa1]; exact hmax_sj fa0 _
  have hg : hmax (F i).a = hmax fr.cA.core + i := by rw [Fa0]; exact hmax_sj fa0 _
  rw [← Y1] at re
  rw [← Y0]
  unfold updA
  by_cases h : OneA fr i
  · rw [if_pos h]
    have gA := frame_hA (F i)
    have st : RunStep v n (F (i + 1)).Y (F i).Y (hmax fr.cA.core + i + 1 + 1) True p c
        (hmax (yA fr i) + 1 + (p - cutA fr i)) 0 := by
      refine Or.inl ⟨trivial, ?_, ?_, Nat.zero_le _⟩
      · rw [Y1]; exact h
      · rw [Y0]; exact le_rfl
    exact jwalk_reach (larger_jstep (e := hmax fr.cA.core + i + 1) (Fb1.trans Fb0.symm)
      (FN1.trans FN0.symm) (by rw [Fa1, Fa0]; exact Leaf_runarith.sj_succ_sub _ i)
      (by omega) (by omega) st) re
  · rw [if_neg h]
    have ns : ¬ IsSucc (F (i + 1)).Y := by rw [Y1]; exact (yA_limit data hk fr (i := i + 1) hi).2.2
    have gz := larger_target_grid (F (i + 1)) (F i) (by rw [Fa1]; exact fus_sj fa0 _)
      (by rw [Fa0]; exact fus_sj fa0 _) (FN0.trans FN1.symm) (by omega)
    have zy : (F i).Y < (F (i + 1)).Y := by
      rw [Y0, Y1, yA_step fr i]
      linarith [bit_pos (cutA fr i)]
    exact (re.seg (gain_seg (p := p) (F (i + 1)).fusY (by linarith [(F (i + 1)).one_lt]) ns
      (F i).fusY (F i).one_lt.le zy gz (by omega))).weaken le_rfl (Nat.zero_le _)

/-- **The larger run reaches every `Y(S^i a, b)`** at its tracked precision, from its top. -/
theorem arun_reach {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {q c : ℕ}
    (top : Reach v n (yA fr fr.cA.j) q c) :
    ∀ i ≤ fr.cA.j, Reach v n (yA fr i) (posPrec fr.cA.j q (updA fr) i) 0 := by
  obtain ⟨F, -, hF⟩ := larger_frames data hk fr
  have key : ∀ m i, fr.cA.j - i = m → i ≤ fr.cA.j →
      Reach v n (yA fr i) (posPrec fr.cA.j q (updA fr) i) 0 := by
    intro m
    induction m with
    | zero =>
      intro i e hi
      obtain rfl : i = fr.cA.j := by omega
      rw [posPrec_above le_rfl]
      exact top.weaken le_rfl (Nat.zero_le _)
    | succ m ih =>
      intro i e hi
      have hij : i < fr.cA.j := by omega
      rw [posPrec_step hij]
      exact astep_reach data hk fr hF hij (ih (i + 1) (by omega) (by omega))
  exact fun i hi => key _ i rfl hi

/-- **The larger run gains its length** (`K − s ≥ M − s₀ + j_A`):
one-bit steps by `gainA_pos`, the others by the limit move. -/
theorem arun_gain {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {q L : ℕ} (hq : L ≤ q) :
    ∀ i ≤ fr.cA.j, L + (fr.cA.j - i) ≤ posPrec fr.cA.j q (updA fr) i :=
  Leaf_rowcases.posPrec_unit hq (fun i hi p hp => by
    unfold updA
    by_cases h : OneA fr i
    · rw [if_pos h]
      have g := gainA_pos data hk fr hi
      have cl := stepA_cut data hk fr hi.le
      unfold gainA at g
      omega
    · rw [if_neg h]; omega)

/-- The order-2 smaller run's foot is the larger run's top: `Y(α, b) = Y(S^{j_A} a, b)`. -/
theorem stage_Y {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {G : ℕ → VFrame}
    (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) :
    (G 0).Y = yA fr fr.cA.j := by
  obtain ⟨F, -, hF⟩ := larger_frames data hk fr
  obtain ⟨Fa, Fb, FN⟩ := hF fr.cA.j le_rfl
  have e : F fr.cA.j = G 0 := vframe_eq (by rw [Fa, hGa 0 (Nat.zero_le _), fr.cA.run])
    (by rw [Fb, hGb 0 (Nat.zero_le _), Leaf_runarith.sj_zero]; rfl)
  rw [← e]
  unfold VFrame.Y yA
  rw [Fa, FN]

/-! ## 5. Order 1's first leg (mate β): `Leg1` with no open field -/

/-- The leg's precision update: one-bit as in `fL`, else the grid visit (no loss). -/
def updL (fr : Frame P v X V H k) (L : ℕ → VFrame) (i p : ℕ) : ℕ :=
  open Classical in
  if OneL fr L i then hmax (L i).Y + 1 + (p - cutA fr i) else p

/-- **One step of the leg**: one-bit (`larger_jstep`) or a grid visit. -/
theorem lstep_reach (fr : Frame P v X V H k) {n : ℕ} {L : ℕ → VFrame} {B : OmegaBase} {N0 : ℚ}
    (hLa : ∀ i ≤ fr.cA.j, (L i).a = Splits.sj fr.cA.core i) (hLb : ∀ i ≤ fr.cA.j, (L i).b = B)
    (hLN : ∀ i ≤ fr.cA.j, (L i).N = N0) {i p c : ℕ} (hi : i < fr.cA.j)
    (re : Reach v n (L (i + 1)).Y p c) : Reach v n (L i).Y (updL fr L i p) 0 := by
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have hf : hmax (L (i + 1)).a = hmax fr.cA.core + (i + 1) := by
    rw [hLa (i + 1) hi]; exact hmax_sj fa0 _
  have hg : hmax (L i).a = hmax fr.cA.core + i := by rw [hLa i hi.le]; exact hmax_sj fa0 _
  have gA := frame_hA (L i)
  unfold updL
  by_cases h : OneL fr L i
  · rw [if_pos h]
    have st : RunStep v n (L (i + 1)).Y (L i).Y (hmax fr.cA.core + i + 1 + 1) True p c
        (hmax (L i).Y + 1 + (p - cutA fr i)) 0 :=
      Or.inl ⟨trivial, h, le_rfl, Nat.zero_le _⟩
    exact jwalk_reach (larger_jstep (e := hmax fr.cA.core + i + 1)
      ((hLb (i + 1) hi).trans (hLb i hi.le).symm) ((hLN (i + 1) hi).trans (hLN i hi.le).symm)
      (by rw [hLa (i + 1) hi, hLa i hi.le]; exact Leaf_runarith.sj_succ_sub _ i)
      (by omega) (by omega) st) re
  · rw [if_neg h]
    have gz := larger_target_grid (L (i + 1)) (L i) (by rw [hLa (i + 1) hi]; exact fus_sj fa0 _)
      (by rw [hLa i hi.le]; exact fus_sj fa0 _) ((hLN i hi.le).trans (hLN (i + 1) hi).symm)
      (by omega)
    have zy : (L i).Y ≤ (L (i + 1)).Y := by
      show ((L i).a + (L i).N) / 2 ≤ ((L (i + 1)).a + (L (i + 1)).N) / 2
      rw [hLa i hi.le, hLa (i + 1) hi, hLN i hi.le, hLN (i + 1) hi]
      linarith [sj_le_sj fr.cA.core (Nat.le_succ i)]
    exact (re.seg (grid_seg (p := p) (L (i + 1)).fusY (L i).fusY (L i).one_lt.le zy gz
      (by omega))).weaken le_rfl (Nat.zero_le _)

/-- **The leg reaches every frame** at its tracked precision, from a reach of its top. -/
theorem lrun_reach (fr : Frame P v X V H k) {n : ℕ} {L : ℕ → VFrame} {B : OmegaBase} {N0 : ℚ}
    (hLa : ∀ i ≤ fr.cA.j, (L i).a = Splits.sj fr.cA.core i) (hLb : ∀ i ≤ fr.cA.j, (L i).b = B)
    (hLN : ∀ i ≤ fr.cA.j, (L i).N = N0) {q c : ℕ} (top : Reach v n (L fr.cA.j).Y q c) :
    ∀ i ≤ fr.cA.j, Reach v n (L i).Y (posPrec fr.cA.j q (updL fr L) i) 0 := by
  have key : ∀ m i, fr.cA.j - i = m → i ≤ fr.cA.j →
      Reach v n (L i).Y (posPrec fr.cA.j q (updL fr L) i) 0 := by
    intro m
    induction m with
    | zero =>
      intro i e hi
      obtain rfl : i = fr.cA.j := by omega
      rw [posPrec_above le_rfl]
      exact top.weaken le_rfl (Nat.zero_le _)
    | succ m ih =>
      intro i e hi
      have hij : i < fr.cA.j := by omega
      rw [posPrec_step hij]
      exact lstep_reach fr hLa hLb hLN hij (ih (i + 1) (by omega) (by omega))
  exact fun i hi => key _ i rfl hi

/-- The leg keeps its floor (one-bit steps cut within `h(Y)+1`; grid visits lose nothing). -/
theorem lrun_floor (fr : Frame P v X V H k) {L : ℕ → VFrame}
    (hLa : ∀ i ≤ fr.cA.j, (L i).a = Splits.sj fr.cA.core i) {q : ℕ} :
    ∀ i, q ≤ posPrec fr.cA.j q (updL fr L) i :=
  posPrec_floor le_rfl (fun i hi p hp => by
    have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
    have ha : hmax (L i).a = hmax fr.cA.core + i := by
      rw [hLa i hi.le]; exact hmax_sj fa0 _
    have gA := frame_hA (L i)
    unfold updL
    by_cases h : OneL fr L i
    · rw [if_pos h]; unfold cutA; omega
    · rw [if_neg h]; exact hp)

/-- **`Leg1` with no open field**: from the stage frame
`R0 = (α, β)` reached at q1 and `β ≤ a`, the leg's frames (`beta_frames`) and its resets (the
leg's own tracked precision, reached by `lrun_reach`, floor q1 by `lrun_floor`). -/
theorem leg1_exists {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {R0 : VFrame} {q1 c1 : ℕ}
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (cross : R0.b.val ≤ fr.cA.core)
    (r0 : Reach v n R0.Y q1 c1) : Nonempty (Leg1 fr n R0 q1) := by
  obtain ⟨L, hL⟩ := beta_frames data fr R0 R0a cross
  have hLa : ∀ i ≤ fr.cA.j, (L i).a = Splits.sj fr.cA.core i := fun i hi => (hL i hi).1
  have hLb : ∀ i ≤ fr.cA.j, (L i).b = R0.b := fun i hi => (hL i hi).2.1
  have hLN : ∀ i ≤ fr.cA.j, (L i).N = R0.N := fun i hi => (hL i hi).2.2
  have top : Reach v n (L fr.cA.j).Y q1 c1 := by
    have Ytop : (L fr.cA.j).Y = R0.Y := by
      show ((L fr.cA.j).a + (L fr.cA.j).N) / 2 = (R0.a + R0.N) / 2
      rw [hLa _ le_rfl, hLN _ le_rfl, R0a]
    rw [Ytop]
    exact r0
  have run := lrun_reach fr hLa hLb hLN top
  refine ⟨{ L := L, hLa := hLa, hLb := hLb, hLN := hLN, rL := posPrec fr.cA.j q1 (updL fr L),
             lStep := ?_ }⟩
  exact fun i hi _ => ⟨⟨0, run i hi.le⟩, lrun_floor fr hLa i⟩

/-! ## 6. `Col33T` without its reset fields -/

/-- Order 2's smaller-run precision (top j_B at q1): the reset precision of each step. -/
def sPrec (fr : Frame P v X V H k) (G : ℕ → VFrame) (q1 : ℕ) : ℕ → ℕ :=
  posPrec fr.cB.j q1 (updS fr G 0)

/-- Order 2's larger-run precision (top j_A at P2). -/
def aPrec (fr : Frame P v X V H k) (P2 : ℕ) : ℕ → ℕ := posPrec fr.cA.j P2 (updA fr)

/-- Order 1's second-run precision (top i1 at P1). -/
def mPrec (fr : Frame P v X V H k) (Hm : ℕ → VFrame) (i1 P1 : ℕ) : ℕ → ℕ :=
  posPrec i1 P1 (updS fr Hm 1)

/-- Two updates that agree along g's own sequence give one sequence. -/
theorem posPrec_agree {j q : ℕ} {f g : ℕ → ℕ → ℕ}
    (h : ∀ i < j, f i (posPrec j q g (i + 1)) = g i (posPrec j q g (i + 1))) :
    ∀ i, posPrec j q f i = posPrec j q g i := by
  have key : ∀ m i, j - i = m → posPrec j q f i = posPrec j q g i := by
    intro m
    induction m with
    | zero =>
      intro i e
      rw [posPrec_above (by omega), posPrec_above (by omega)]
    | succ m ih =>
      intro i e
      have hij : i < j := by omega
      rw [posPrec_step (f := f) hij, posPrec_step (f := g) hij, ih (i + 1) (by omega)]
      exact h i hij
  exact fun i => key _ i rfl

/-- **`Col33T`'s tracked P2 is `sPrec`** when its resets are `sPrec` (so `Unit1T` can be read on
`sPrec fr G q1 0`). -/
theorem ps_agree (fr : Frame P v X V H k) (G : ℕ → VFrame) (q : ℕ) :
    ∀ i, posPrec fr.cB.j q (fS fr G (sPrec fr G q)) i = sPrec fr G q i := by
  intro i
  refine posPrec_agree (g := updS fr G 0) (fun i hi => ?_) i
  unfold fS
  by_cases h : OneS fr G i
  · rw [if_pos h]; unfold updS; rw [if_pos h]
  · rw [if_neg h]; exact posPrec_step hi

/-- **`Col33T` minus field 4**. Every field of `Col33T` except the
reset data `rS, sStep, rA, aStep, rS1, s1Step`, which `col33T_of_C` builds. `eCase` is read on
order 2's tracked precision `sPrec fr G q1 0` (equal to `Col33T`'s P2 by `ps_agree`). -/
structure Col33C (fr : Frame P v X V H k) (n D : ℕ) (e : ℤ) where
  x : ℚ
  g : ℕ
  E : VFrame
  p0 : ℕ
  d0 : ℕ
  fx : IsFusible x
  x1 : 1 ≤ x
  xv : x ≤ v
  gx : EnxLimit.Grid x g
  gM : g ≤ M v n
  chain : Chain x (M v n) E.Y p0 d0
  R0 : VFrame
  R0a : R0.a = Splits.sj fr.cA.core fr.cA.j
  R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j
  q1 : ℕ
  c1 : ℕ
  lower : JWalk v n E p0 d0 R0 q1 c1
  hq1 : M v n ≤ q1
  G : ℕ → VFrame
  hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage
  hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i
  topLag : fr.N ≤ v → (G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ q1
  i1 : ℕ
  hi1 : i1 ≤ fr.cB.j
  Hm : ℕ → VFrame
  hHa : ∀ i ≤ i1, (Hm i).a = fr.cA.core
  hHb : ∀ i ≤ i1, (Hm i).b.val = Splits.sj fr.cB.core i
  P1 : ℕ
  leg1 : ∃ c, Reach v n (Hm i1).Y P1 c
  o1 : M v n + (fr.cB.j - i1) ≤ P1
  eCase : e ≤ 0 ∨ (e = 1 ∧ Unit1T fr n D (P1 + i1) (sPrec fr G q1 0) q1 c1)

/-- Order 2's top `(α, β) = R0` is reached at q1 (entry, then the lowering). -/
theorem top_of_C {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {e : ℤ} (c : Col33C fr n D e) :
    Reach v n (c.G fr.cB.j).Y c.q1 c.c1 := by
  have r0 := jwalk_reach c.lower (reach_entry data.fv n c.fx c.x1 c.xv c.gx c.gM c.chain)
  have eq : c.G fr.cB.j = c.R0 := vframe_eq (by rw [c.hGa _ le_rfl, c.R0a, fr.cA.run])
    (by rw [c.hGb _ le_rfl, c.R0b])
  rw [eq]
  exact r0

/-- The top lag `s(α, β) + m_B ≤ q1` (`top_lag_of_vN` above v, `topLag` below). -/
theorem topLag_of_C {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (c : Col33C fr n D e) :
    (c.G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ c.q1 := by
  by_cases vN : v < fr.N
  · have t := top_lag_of_vN data hk fr c.hGa c.hGb vN
    have q := c.hq1
    have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
    omega
  · exact c.topLag (not_lt.mp vN)

/-- **`sStep`**: order 2's smaller-run resets at `sPrec`, reached, with floors q1
and `s' + m_B`. -/
theorem sStep_of_C {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (c : Col33C fr n D e) :
    ∀ i < fr.cB.j, ¬ OneS fr c.G i → (∃ cc, Reach v n (c.G i).Y (sPrec fr c.G c.q1 i) cc) ∧
      c.q1 ≤ sPrec fr c.G c.q1 i ∧
      (c.G i).s + S3Core.clock k fr.cB.p fr.cB.i ≤ sPrec fr c.G c.q1 i := by
  intro i hi _
  have run := srun_reach data fr c.hGa c.hGb fr.cA.lag.1
    (by linarith [fr.cA.stage_le, data.cut]) (Or.inl rfl) (top_of_C data fr c)
  exact ⟨⟨0, run i hi.le⟩, srun_floor fr c.hGb le_rfl i,
    srun_lag fr c.hGa c.hGb (topLag_of_C data hk fr c) i hi.le⟩

/-- **`aStep`**: order 2's larger-run resets at `aPrec`, reached, with
floor `P2 + (j_A − i)`. -/
theorem aStep_of_C {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (c : Col33C fr n D e) :
    ∀ i < fr.cA.j, ¬ OneA fr i →
      (∃ cc, Reach v n (yA fr i)
        (aPrec fr (posPrec fr.cB.j c.q1 (fS fr c.G (sPrec fr c.G c.q1)) 0) i) cc) ∧
      posPrec fr.cB.j c.q1 (fS fr c.G (sPrec fr c.G c.q1)) 0 + (fr.cA.j - i) ≤
        aPrec fr (posPrec fr.cB.j c.q1 (fS fr c.G (sPrec fr c.G c.q1)) 0) i := by
  intro i hi _
  have run := srun_reach data fr c.hGa c.hGb fr.cA.lag.1
    (by linarith [fr.cA.stage_le, data.cut]) (Or.inl rfl) (top_of_C data fr c)
  have r0 : Reach v n (yA fr fr.cA.j)
      (posPrec fr.cB.j c.q1 (fS fr c.G (sPrec fr c.G c.q1)) 0) 0 := by
    rw [ps_agree, ← stage_Y data hk fr c.hGa c.hGb]
    exact run 0 (Nat.zero_le _)
  exact ⟨⟨0, arun_reach data hk fr r0 i hi.le⟩, arun_gain data hk fr le_rfl i hi.le⟩

/-- **`s1Step`**: order 1's second-run resets at `mPrec`, reached from `leg1`,
with floor `P1 + (i1 − i)`. -/
theorem s1Step_of_C {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {e : ℤ} (c : Col33C fr n D e) :
    ∀ i < c.i1, ¬ OneS fr c.Hm i →
      (∃ cc, Reach v n (c.Hm i).Y (mPrec fr c.Hm c.i1 c.P1 i) cc) ∧
      c.P1 + (c.i1 - i) ≤ mPrec fr c.Hm c.i1 c.P1 i := by
  intro i hi _
  obtain ⟨c0, l1⟩ := c.leg1
  have run := srun_reach data fr c.hHa c.hHb fr.cA.limit.1
    (by linarith [Leaf_headrow.core_le_stage fr.cA, fr.cA.stage_le, data.cut])
    (Or.inr ⟨rfl, fr.cA.limit⟩) l1
  exact ⟨⟨0, run i hi.le⟩, srun_gain data fr c.hHa c.hHb le_rfl i hi.le⟩

/-- **Field 4 discharged: `Col33C` gives `Col33T`.** The resets are the runs' own tracked
precisions; every reset field is proved (`sStep_of_C`, `aStep_of_C`, `s1Step_of_C`). -/
def col33T_of_C {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (c : Col33C fr n D e) :
    Col33T fr n D e where
  x := c.x
  g := c.g
  E := c.E
  p0 := c.p0
  d0 := c.d0
  fx := c.fx
  x1 := c.x1
  xv := c.xv
  gx := c.gx
  gM := c.gM
  chain := c.chain
  R0 := c.R0
  R0a := c.R0a
  R0b := c.R0b
  q1 := c.q1
  c1 := c.c1
  lower := c.lower
  hq1 := c.hq1
  G := c.G
  hGa := c.hGa
  hGb := c.hGb
  rS := sPrec fr c.G c.q1
  rA := aPrec fr (posPrec fr.cB.j c.q1 (fS fr c.G (sPrec fr c.G c.q1)) 0)
  sStep := sStep_of_C data hk fr c
  topLag := c.topLag
  aStep := aStep_of_C data hk fr c
  i1 := c.i1
  hi1 := c.hi1
  Hm := c.Hm
  hHa := c.hHa
  hHb := c.hHb
  P1 := c.P1
  leg1 := c.leg1
  o1 := c.o1
  rS1 := mPrec fr c.Hm c.i1 c.P1
  s1Step := s1Step_of_C data fr c
  eCase := by rw [ps_agree]; exact c.eCase

/-- **The rows from `Col33C`**. -/
theorem col33C_rows {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (c : Col33C fr n D e) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) :=
  col33T_rows data hk fr (col33T_of_C data hk fr c)

end Runs

/-! ## 7. The named input without field 4 -/

/-- **`RowCasesC`**: `RowCasesT` with `Col33C` (no reset fields) in place of `Col33T`. -/
def RowCasesC : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H → ∀ {k : ℕ},
    k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ), (e : ℚ) = carry v X V r n H k →
    fr.Y ≠ v → Nonempty (Col33C fr n D e) ∨
      ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)

theorem rowCasesT_of_rowCasesC (h : RowCasesC) : RowCasesT := by
  intro P v X V r n D l H data k hk fr e he hY
  rcases h data hk fr e he hY with hc | hp
  · obtain ⟨c⟩ := hc
    exact Or.inl ⟨col33T_of_C data hk fr c⟩
  · exact Or.inr hp

theorem jAlignRows_of_rowCasesC (h : RowCasesC) : JAlignRows :=
  jAlignRows_of_rowCasesT (rowCasesT_of_rowCasesC h)

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.larger_target_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.smaller_target_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.grid_seg
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.gain_seg
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.lagRise_seg
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.run_mono
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.sstep_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.srun_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.srun_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.srun_lag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.srun_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.astep_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.arun_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.arun_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.stage_Y
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.lstep_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.lrun_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.lrun_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.leg1_exists
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.posPrec_agree
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.ps_agree
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.top_of_C
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.topLag_of_C
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.sStep_of_C
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.aStep_of_C
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.s1Step_of_C
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.col33T_of_C
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.col33C_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.rowCasesT_of_rowCasesC
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetreach.jAlignRows_of_rowCasesC
