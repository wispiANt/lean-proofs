-- `LeafPlanRowsJ`: the count of PlanRowsJ, the flag on resets, and the corrected plan
-- type.
module

public import Fusible.LeafWalkJump

@[expose] public section

/-! **PlanRowsJ: count, resets and the start above v.**

* **The flag (across a reset).** The walk from the head cell is one deterministic
  orbit of `T`, and `T` strictly descends. A reach of a strictly lower occupied position is
  therefore strictly later than any reach of a higher one (`reach_later`). So a reset never loses
  the count: `reset_keeps_count` replaces a reset's own count by `max c0 (c + 1)`. Along a run
  every step strictly lowers Y, in both runs and at every lag (`smaller_desc`, `larger_desc`,
  from `S3Project.midpoint_strict_stage`/`midpoint_strict_left`). Hence `chain_count`: from the
  first tracked position the count gains one per run step, whatever alternative each step takes.
  "At least j_A + j_B steps" survives resets. No MISMATCH there.
* **The mismatch.** `WalkPlanJ` walks from the entry E to
  the frame `top` at (α, β), so a plan gives a reach of Y(α, β) from the head cell
  (`planJ_top_reach`). No cell above the head cell is reachable (`reach_le_head`), so every
  plan has Y(α, β) ≤ v (`planJ_top_le`), and a frame with Y(α, β) above v has no plan at all
  (`no_planJ_of_top_above`). The argument allows Y_* ∈ {Sv, S²v, Z_run v} above v, and at the run
  end γ = β, so Y(α, β) = Y_* = Z_run v > v. The argument ignores those transitions; the Lean type cannot.
* **The corrected type `WalkPlanK`.** The tracked walk starts at a retained frame R0 on the path:
  `(α, S^{iB} b)` in the smaller run (with the whole larger run still to go), or
  `(S^{iA} a, b)` in the larger run (smaller run done). Only steps below R0 are listed.
  `planK_of_planJ` embeds every old plan (R0 = top). `planK_reach` gives the final reach at
  precision `pa 0` and count `max (ca 0) (c1 + iB + iA)`. `PlanRowsK` asks Rows there and plugs
  into `JAlignRows`, hence MovedRows, HeadWalk and Integration.Walk. `planRowsK_of_planRowsJ`:
  the new input is no stronger than the old one. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump
noncomputable section

/-! ## 1. Determinism of the walk from the head cell -/

/-- Along a trace with floor at least one, `T` strictly decreases (as `LeafRoofStages`'s
`trace_desc`, restated: that module's closure is not imported here). -/
theorem trace_desc {f x w : ℚ} {D : ℕ} (one : 1 ≤ f) (tr : CellTrace f x D w) :
    ∀ t t', t < t' → t' ≤ D → T^[t'] x < T^[t] x := by
  induction tr with
  | nil => intro t t' lt le; omega
  | @step y e z hy tr ih =>
    intro t t' lt le
    have Ty : T y < y := T_lt (one.trans hy)
    obtain ⟨t', rfl⟩ : ∃ r, t' = r + 1 := ⟨t' - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    cases t with
    | zero =>
      rw [Function.iterate_zero_apply]
      rcases Nat.eq_zero_or_pos t' with h0 | hp
      · subst h0
        simpa using Ty
      · exact (ih 0 t' hp (by omega)).trans Ty
    | succ t =>
      rw [Function.iterate_succ_apply]
      exact ih t t' (by omega) (by omega)

/-- Cells over different occupied bases are ordered as their bases. -/
theorem cellR_lt_cellR {a z : ℚ} (fa : IsFusible a) (fz : IsFusible z) (lt : a < z)
    (m m' : ℕ) : cellR a m < cellR z m' := by
  have sl : a + gapOf a ≤ z := by
    by_contra! hw
    exact (succ_eq fa).2 z fz ⟨lt, hw⟩
  have g1 : 0 < gapOf a / 2 ^ m := div_pos (gapOf_pos a) (by positivity)
  have g2 : gapOf z / 2 ^ m' ≤ gapOf z :=
    div_le_self (gapOf_pos z).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))
  unfold cellR
  linarith

/-- **The flag, settled.** On the one orbit from the head cell, a reach of a strictly lower
occupied position comes strictly after any reach of a higher one: its count is at least the
higher count plus one ("the paths give the same visit from v by determinism"). -/
theorem reach_later {v y y' : ℚ} {n p c q c' : ℕ} (h : Reach v n y p c) (h' : Reach v n y' q c')
    (fy : IsFusible y) (fy' : IsFusible y') (lt : y' < y) : Reach v n y' q (max c' (c + 1)) := by
  obtain ⟨d1, m1, t1, c1, -⟩ := h
  obtain ⟨d2, m2, t2, c2, q2⟩ := h'
  have hc := cellR_lt_cellR fy' fy lt m2 m1
  have e1 := t1.at_end
  have e2 := t2.at_end
  have dd : d1 < d2 := by
    by_contra! le
    rcases le.lt_or_eq with lt' | eq
    · have := trace_desc (by norm_num) t1 d2 d1 lt' le_rfl
      rw [e1, e2] at this
      linarith
    · rw [← eq, e2] at e1
      linarith
  exact ⟨d2, m2, t2, max_le c2 (by omega), q2⟩

/-- **A reset keeps the count**: a reset to a strictly lower frame
may always carry count `c + 1` on top of its own. -/
theorem reset_keeps_count {v : ℚ} {n : ℕ} {f g : VFrame} {p c q c0 : ℕ}
    (hf : Reach v n f.Y p c) (re : Reach v n g.Y q c0) (lt : g.Y < f.Y) :
    JWalk v n f p c g q (max c0 (c + 1)) :=
  .reset (reach_later hf re f.fusY g.fusY lt) (.nil g q _)

/-- Nothing above the head cell is reached: a reach of an occupied y has y ≤ v. -/
theorem reach_le_head {v y : ℚ} {n p d : ℕ} (fv : IsFusible v) (fy : IsFusible y)
    (h : Reach v n y p d) : y ≤ v := by
  obtain ⟨d', m, t, -, -⟩ := h
  have e := t.at_end
  have le : cellR y m ≤ cellR v n := by
    rcases Nat.eq_zero_or_pos d' with h0 | hp
    · subst h0; rw [← e]; rfl
    · have := trace_desc (by norm_num) t 0 d' hp le_rfl
      rw [e] at this
      exact this.le
  by_contra! hv
  linarith [cellR_lt_cellR fv fy hv n m]

/-! ## 2. The count along a run -/

/-- **One per step, whatever the step.** Along a chain of walk steps with strictly descending Y,
from a reach of the top at count `c0`, the k-th position below is reached at count `c0 + k` (and
at its own tracked count). Each step may be a one-bit removal, a jump or a reset. -/
theorem chain_count {v : ℚ} {n : ℕ} {Fr : ℕ → VFrame} {ps cs : ℕ → ℕ} {j : ℕ}
    (st : ∀ i < j, JWalk v n (Fr (i + 1)) (ps (i + 1)) (cs (i + 1)) (Fr i) (ps i) (cs i))
    (desc : ∀ i < j, (Fr i).Y < (Fr (i + 1)).Y) {c0 : ℕ} (hc : cs j ≤ c0)
    (r : Reach v n (Fr j).Y (ps j) c0) :
    ∀ k ≤ j, Reach v n (Fr (j - k)).Y (ps (j - k)) (max (cs (j - k)) (c0 + k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, Nat.add_zero, max_eq_right hc]
    exact r
  | succ k ih =>
    intro hk
    have e : j - k = (j - (k + 1)) + 1 := by omega
    have r1 := ih (by omega)
    rw [e] at r1
    have r2 := jwalk_reach (st (j - (k + 1)) (by omega)) (r1.weaken le_rfl (le_max_left _ _))
    have r3 := reach_later r1 r2 (Fr _).fusY (Fr _).fusY (desc _ (by omega))
    have m := le_max_right (cs (j - (k + 1) + 1)) (c0 + k)
    exact r3.weaken le_rfl (max_le_max le_rfl (by omega))

/-- Two virtual frames with the same cores are equal (lag and witness are unique). -/
theorem vframe_eq {f g : VFrame} (ha : f.a = g.a) (hb : f.b.val = g.b.val) : f = g := by
  have eb : f.b = g.b := Subtype.ext hb
  have l1 := f.proj.1
  have f1 := f.proj.2.1
  rw [ha, eb] at l1 f1
  exact vframe_ext ha eb (S3Project.Lag.unique l1 g.proj.1) (S3Project.First.unique f1 g.proj.2.1)

/-- **The smaller run descends** (at a lag increase): at fixed α,
Y(α, S^i b) < Y(α, S^{i+1} b), at any lags (cofinality, `midpoint_strict_stage`). -/
theorem smaller_desc {G : ℕ → VFrame} {A b0 : ℚ} {j : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = A) (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj b0 i) :
    ∀ i < j, (G i).Y < (G (i + 1)).Y := by
  intro i hi
  have a0 := hGa i (by omega)
  have a1 := hGa (i + 1) hi
  have bc : (G i).b.val < (G (i + 1)).b.val := by
    rw [hGb i (by omega), hGb (i + 1) hi]
    linarith [sj_succ_sub b0 i, bit_pos (hmax b0 + i + 1)]
  have f0 := (G i).proj.2.1
  have f1 := (G (i + 1)).proj.2.1
  rw [a0] at f0
  rw [a1] at f1
  have := S3Project.midpoint_strict_stage bc f0 f1
  unfold VFrame.Y
  rw [a0, a1]
  exact this

/-- **The larger run descends**: at fixed b, Y(S^i a, b) < Y(S^{i+1} a, b). -/
theorem larger_desc {F : ℕ → VFrame} {a0 N : ℚ} {B : OmegaBase} {j : ℕ}
    (hF : ∀ i ≤ j, (F i).a = Splits.sj a0 i ∧ (F i).b = B ∧ (F i).N = N) :
    ∀ i < j, (F i).Y < (F (i + 1)).Y := by
  intro i hi
  obtain ⟨Fa0, Fb0, -⟩ := hF i (by omega)
  obtain ⟨Fa1, Fb1, -⟩ := hF (i + 1) hi
  have aa : (F i).a < (F (i + 1)).a := by
    rw [Fa0, Fa1]
    linarith [sj_succ_sub a0 i, bit_pos (hmax a0 + i + 1)]
  have f0 := (F i).proj.2.1
  have f1 := (F (i + 1)).proj.2.1
  rw [Fb0] at f0
  rw [Fb1] at f1
  exact S3Project.midpoint_strict_left f0 f1 aa

/-! ## 3. The mismatch: a plan must reach Y(α, β) -/

/-- A `WalkPlanJ` gives a reach of its top frame (α, β) from the head cell. -/
theorem planJ_top_reach {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) (fr : Frame P v X V H k) (pl : WalkPlanJ fr n) :
    Reach v n pl.top.Y pl.q1 pl.c1 :=
  jwalk_reach pl.lower (reach_entry data.fv n pl.fx pl.x1 pl.xv pl.gx pl.gM pl.chain)

/-- Every `WalkPlanJ` has Y(α, β) ≤ v. -/
theorem planJ_top_le {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) (fr : Frame P v X V H k) (pl : WalkPlanJ fr n) :
    pl.top.Y ≤ v :=
  reach_le_head data.fv pl.top.fusY (planJ_top_reach data fr pl)

/-- **MISMATCH.** If the frame at (α, β) lies above v (Y_* = Z_run v,
γ = β), there is no `WalkPlanJ`, so `PlanReachJ` and `PlanRowsJ` fail at that frame. -/
theorem no_planJ_of_top_above {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) (fr : Frame P v X V H k) {T0 : VFrame}
    (ha : T0.a = fr.cA.stage) (hb : T0.b.val = fr.cB.stage) (above : v < T0.Y) :
    IsEmpty (WalkPlanJ fr n) := by
  refine ⟨fun pl => ?_⟩
  have e : pl.top = T0 := vframe_eq (pl.topA.trans ha.symm) (pl.topB.trans hb.symm)
  have := planJ_top_le data fr pl
  rw [e] at this
  linarith

/-! ## 4. The corrected plan: start at the first retained position -/

/-- **The walk plan from the first retained position**. As
`WalkPlanJ`, but the tracked walk starts at a retained frame `R0` on the path, so the positions
above v ("assign precision M without gain", "ignore transitions starting
above v") are not reached:
* `start` left: `R0 = (α, S^{iB} b)` in the smaller run, the smaller steps below it, then the
  whole larger run (`iA = j_A`);
* `start` right: `R0 = (S^{iA} a, b)` in the larger run (`iB = 0`), the larger steps below it.
The entry, lowering and step alternatives are those of `WalkPlanJ`. -/
structure WalkPlanK {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (n : ℕ) where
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
  iA : ℕ
  iB : ℕ
  hiA : iA ≤ fr.cA.j
  hiB : iB ≤ fr.cB.j
  R0 : VFrame
  R0a : R0.a = Splits.sj fr.cA.core iA
  R0b : R0.b.val = Splits.sj fr.cB.core iB
  q1 : ℕ
  c1 : ℕ
  lower : JWalk v n E p0 d0 R0 q1 c1
  G : ℕ → VFrame
  hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage
  hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i
  ps : ℕ → ℕ
  cs : ℕ → ℕ
  pa : ℕ → ℕ
  ca : ℕ → ℕ
  start : (iA = fr.cA.j ∧ ps iB ≤ q1 ∧ cs iB ≤ c1) ∨ (iB = 0 ∧ pa iA ≤ q1 ∧ ca iA ≤ c1)
  sStep : ∀ i < iB, RunStep v n (G (i + 1)).Y (G i).Y
    (hmax fr.cB.core + i + 1 + (G i).s + 1) ((G (i + 1)).s = (G i).s)
    (ps (i + 1)) (cs (i + 1)) (ps i) (cs i)
  aTop : pa fr.cA.j ≤ ps 0 ∧ ca fr.cA.j ≤ cs 0
  aStep : ∀ i < iA, RunStep v n ((Splits.sj fr.cA.core (i + 1) + fr.N) / 2)
    ((Splits.sj fr.cA.core i + fr.N) / 2) (hmax fr.cA.core + i + 1 + 1) True
    (pa (i + 1)) (ca (i + 1)) (pa i) (ca i)

/-- **Every old plan is a corrected plan** (R0 = top, iA = j_A, iB = j_B), with the same final
precision and count. -/
def planK_of_planJ {P v X V : ℚ} {H k n : ℕ} {fr : Frame P v X V H k} (pl : WalkPlanJ fr n) :
    WalkPlanK fr n where
  x := pl.x
  g := pl.g
  E := pl.E
  p0 := pl.p0
  d0 := pl.d0
  fx := pl.fx
  x1 := pl.x1
  xv := pl.xv
  gx := pl.gx
  gM := pl.gM
  chain := pl.chain
  iA := fr.cA.j
  iB := fr.cB.j
  hiA := le_rfl
  hiB := le_rfl
  R0 := pl.top
  R0a := pl.topA.trans fr.cA.run.symm
  R0b := pl.topB.trans fr.cB.run.symm
  q1 := pl.q1
  c1 := pl.c1
  lower := pl.lower
  G := pl.G
  hGa := pl.hGa
  hGb := pl.hGb
  ps := pl.ps
  cs := pl.cs
  pa := pl.pa
  ca := pl.ca
  start := Or.inl ⟨rfl, pl.sTop⟩
  sStep := pl.sStep
  aTop := pl.aTop
  aStep := pl.aStep

theorem planK_of_planJ_pa {P v X V : ℚ} {H k n : ℕ} {fr : Frame P v X V H k}
    (pl : WalkPlanJ fr n) : (planK_of_planJ pl).pa 0 = pl.pa 0 ∧ (planK_of_planJ pl).ca 0 = pl.ca 0 :=
  ⟨rfl, rfl⟩

/-! ## 5. The final reach of a corrected plan -/

/-- **The final reach**: the plan reaches the frame's Y at precision `pa 0` and
count at least `ca 0` and at least `c1 + iB + iA`: one count per run step below R0, whatever the
step (one-bit, jump or reset). -/
theorem planK_reach {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (pl : WalkPlanK fr n) :
    Reach v n fr.Y (pl.pa 0) (max (pl.ca 0) (pl.c1 + pl.iB + pl.iA)) := by
  obtain ⟨F, F0, hF⟩ := larger_frames data hk fr
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have r0 : Reach v n pl.R0.Y pl.q1 pl.c1 :=
    jwalk_reach pl.lower (reach_entry data.fv n pl.fx pl.x1 pl.xv pl.gx pl.gM pl.chain)
  -- the smaller run's steps below R0
  have wG : ∀ i < pl.iB, JWalk v n (pl.G (i + 1)) (pl.ps (i + 1)) (pl.cs (i + 1)) (pl.G i)
      (pl.ps i) (pl.cs i) := by
    intro i hi'
    have hi : i < fr.cB.j := lt_of_lt_of_le hi' pl.hiB
    have hb1 := pl.hGb (i + 1) hi
    have hb0 := pl.hGb i (by omega)
    have hf : hmax (pl.G (i + 1)).b.val = hmax fr.cB.core + (i + 1) := by
      rw [hb1]; exact hmax_sj fb0 _
    have hg : hmax (pl.G i).b.val = hmax fr.cB.core + i := by rw [hb0]; exact hmax_sj fb0 _
    have gB := frame_hB (pl.G i)
    have m := le_max_right (hmax (T^[(pl.G i).s] (pl.G i).a)) (hmax (pl.G i).b.val)
    exact smaller_jstep (e := hmax fr.cB.core + i + 1)
      ((pl.hGa (i + 1) hi).trans (pl.hGa i (by omega)).symm)
      (by rw [hb1, hb0]; exact Leaf_runarith.sj_succ_sub _ i) (by omega) (by omega)
      (pl.sStep i hi')
  -- the larger run's steps below R0
  have wF : ∀ i < pl.iA, JWalk v n (F (i + 1)) (pl.pa (i + 1)) (pl.ca (i + 1)) (F i)
      (pl.pa i) (pl.ca i) := by
    intro i hi'
    have hi : i < fr.cA.j := lt_of_lt_of_le hi' pl.hiA
    obtain ⟨Fa1, Fb1, FN1⟩ := hF (i + 1) hi
    obtain ⟨Fa0, Fb0, FN0⟩ := hF i (by omega)
    have hf : hmax (F (i + 1)).a = hmax fr.cA.core + (i + 1) := by
      rw [Fa1]; exact hmax_sj fa0 _
    have hg : hmax (F i).a = hmax fr.cA.core + i := by rw [Fa0]; exact hmax_sj fa0 _
    have gA := frame_hA (F i)
    have y1 : (F (i + 1)).Y = (Splits.sj fr.cA.core (i + 1) + fr.N) / 2 := by
      unfold VFrame.Y; rw [Fa1, FN1]
    have y0 : (F i).Y = (Splits.sj fr.cA.core i + fr.N) / 2 := by
      unfold VFrame.Y; rw [Fa0, FN0]
    have st := pl.aStep i hi'
    rw [← y1, ← y0] at st
    exact larger_jstep (e := hmax fr.cA.core + i + 1) (Fb1.trans Fb0.symm)
      (FN1.trans FN0.symm) (by rw [Fa1, Fa0]; exact Leaf_runarith.sj_succ_sub _ i)
      (by omega) (by omega) st
  have dG : ∀ i < pl.iB, (pl.G i).Y < (pl.G (i + 1)).Y := fun i hi =>
    smaller_desc pl.hGa pl.hGb i (lt_of_lt_of_le hi pl.hiB)
  have dF : ∀ i < pl.iA, (F i).Y < (F (i + 1)).Y := fun i hi =>
    larger_desc hF i (lt_of_lt_of_le hi pl.hiA)
  have Fr : ∀ i ≤ fr.cA.j, ∀ f : VFrame, f.a = Splits.sj fr.cA.core i →
      f.b.val = fr.cB.core → f = F i := by
    intro i hi f ha hb
    obtain ⟨Fa, Fb, -⟩ := hF i hi
    exact vframe_eq (ha.trans Fa.symm) (by rw [hb, Fb]; rfl)
  -- the larger run from F iA, given a reach of F iA at count ≥ ca iA
  have finish : ∀ c, pl.ca pl.iA ≤ c → Reach v n (F pl.iA).Y (pl.pa pl.iA) c →
      Reach v n fr.Y (pl.pa 0) (max (pl.ca 0) (c + pl.iA)) := by
    intro c hc r
    have h := chain_count wF dF hc r pl.iA le_rfl
    rw [Nat.sub_self, F0] at h
    exact h
  rcases pl.start with ⟨eA, sp, sc⟩ | ⟨eB, sp, sc⟩
  · -- R0 = (α, S^{iB} b)
    have a1 : pl.R0.a = (pl.G pl.iB).a := by rw [pl.R0a, pl.hGa _ pl.hiB, eA, fr.cA.run]
    have eR : pl.R0 = pl.G pl.iB := vframe_eq a1 (pl.R0b.trans (pl.hGb _ pl.hiB).symm)
    rw [eR] at r0
    have h := chain_count wG dG sc (r0.weaken sp le_rfl) pl.iB le_rfl
    rw [Nat.sub_self] at h
    have link : pl.G 0 = F pl.iA := by
      rw [eA]
      exact Fr _ le_rfl _ ((pl.hGa 0 (Nat.zero_le _)).trans fr.cA.run.symm)
        (by rw [pl.hGb 0 (Nat.zero_le _), Leaf_runarith.sj_zero])
    rw [link] at h
    have hc : pl.ca pl.iA ≤ max (pl.cs 0) (pl.c1 + pl.iB) := by
      rw [eA]; exact pl.aTop.2.trans (le_max_left _ _)
    have h2 := finish _ hc (h.weaken (by rw [eA]; exact pl.aTop.1) le_rfl)
    exact h2.weaken le_rfl (max_le_max le_rfl (by
      have := le_max_right (pl.cs 0) (pl.c1 + pl.iB); omega))
  · -- R0 = (S^{iA} a, b)
    have eR : pl.R0 = F pl.iA :=
      Fr _ pl.hiA _ pl.R0a (by rw [pl.R0b, eB, Leaf_runarith.sj_zero])
    rw [eR] at r0
    have h2 := finish _ sc (r0.weaken sp le_rfl)
    rw [eB]
    exact h2.weaken le_rfl (by simp)

/-! ## 6. PlanRowsK and the plug-ins -/

/-- **Named input `PlanRowsK`**: a corrected plan whose final
precision `pa 0` meets the rows at count `max (ca 0) (c1 + iB + iA)`. The count part
(one per retained step, resets included) is proved by `planK_reach`; what is left
is the plan itself (entry, lowering, the alternative and precision of each step)
and the precision rows. -/
def PlanRowsK : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ pl : WalkPlanK fr n, Rows fr n D e (pl.pa 0) ((max (pl.ca 0) (pl.c1 + pl.iB + pl.iA) : ℕ) : ℤ)

/-- **`PlanRowsK` asks no more than `PlanRowsJ`.** -/
theorem planRowsK_of_planRowsJ (h : PlanRowsJ) : PlanRowsK := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨pl, rows⟩ := h data hk fr e he hY
  exact ⟨planK_of_planJ pl, rows.mono le_rfl (by exact_mod_cast le_max_left _ _)⟩

/-- **Plug-in:** the corrected plan gives `LeafWalkJump`'s `JAlignRows` (the walk is closed by a reset
carrying the counted reach, `planK_reach`). -/
theorem jAlignRows_of_planK (h : PlanRowsK) : JAlignRows := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨pl, rows⟩ := h data hk fr e he hY
  exact ⟨pl.x, pl.g, pl.E, pl.p0, pl.d0, pl.pa 0, max (pl.ca 0) (pl.c1 + pl.iB + pl.iA), pl.fx,
    pl.x1, pl.xv, pl.gx, pl.gM, pl.chain, .reset (g := toV fr)
    (planK_reach data hk fr pl : Reach v n (toV fr).Y _ _) (.nil _ _ _), rows⟩

/-- **Plug-in:** MovedRows from the corrected plan. -/
theorem movedRows_of_planK (h : PlanRowsK) : MovedRows :=
  movedRows_of_jalign (jAlignRows_of_planK h)

/-- **Plug-in:** HeadWalk from HeadRow and the corrected plan. -/
theorem headWalk_of_planK (hr : HeadRow) (h : PlanRowsK) : HeadWalk :=
  headWalk_of_jalign hr (jAlignRows_of_planK h)

/-- **Plug-in:** `ColumnWalk2`'s walk with the corrected plan. -/
theorem walk_of_planK (hr : HeadRow) (h : PlanRowsK) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : CWDouble.OneMove) (joint : CWDouble.JointMove)
    (hl : ColumnWalk2.HeadLimit) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  walk_of_jalign hr (jAlignRows_of_planK h) succ lim one joint hl hd atL

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.trace_desc
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.cellR_lt_cellR
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.reach_later
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.reset_keeps_count
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.reach_le_head
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.chain_count
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.vframe_eq
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.smaller_desc
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.larger_desc
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.planJ_top_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.planJ_top_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.no_planJ_of_top_above
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.planK_of_planJ_pa
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.planK_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.planRowsK_of_planRowsJ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.jAlignRows_of_planK
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.movedRows_of_planK
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.headWalk_of_planK
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsj.walk_of_planK
