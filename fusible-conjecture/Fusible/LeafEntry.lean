-- `LeafEntry`: Col33T field 1 (the entry and the lowering γ → β to R0 = (α, β)).
module

public import Fusible.LeafCol33E

@[expose] public section

/-! **Col33T field 1.**

Field 1 of `Leaf_col33e.Col33T` asks for an entry x ≤ v, a chain to a frame E, and a `JWalk`
`lower` from E to `R0 = (α, β)` at a tracked precision `q1 ≥ M`. This module:

* `reach_le_v`: a `Reach` from the head cell over v lands at or below v (the walk descends and no
  fusible point lies in `(v, Sv)`; the argument of `Leaf_headwalk.proj_le_head`).
* `field1_reach`, `field1_top_le`, `col33T_top_le`: field 1 is a reach of `R0.Y` at `q1`, so it
  forces `Y(α, β) ≤ v`. **MISMATCH**: the argument allows `Y_*` above v with `γ = β`
  (`Y_* = Z_run v`), where `R0 = Y_*` is a
  position only, never a visit. `col33T_none_above` shows `Col33T` is empty there.
* Corrected consumer: `RowCasesTV` asks for `Col33T` only when `Y(α, β) ≤ v`, and above v for
  the `PlanSteps` branch (entered at the first position at or below v, which `PlanSteps`' `iA`,
  `iB` already allow). `rowCasesT_of_tv : RowCasesTV → RowCasesT`, `tv_of_rowCasesT` back.
* Field 1 at or below v: `Lowering` is the γ → β lowering at the fixed larger core α, as a
  sequence of frames in any order (the order is chosen per pair, walk-data Q3), entered at its
  first point at or below v by grid visit. Each step is an aligned
  one-bit erasure of the smaller core at fixed lag, or a reset (a lag rise is paid by its reset). `field1_of_lowering` builds field 1; `q1 ≥ M` because a one-bit step loses no
  precision and every reset is at precision at least M. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
noncomputable section

/-! ## 1. A reach stays at or below v -/

/-- **A reach from the head cell over v lands at or below v**. -/
theorem reach_le_v {v y : ℚ} {n p d : ℕ} (fv : IsFusible v) (fy : IsFusible y)
    (h : Reach v n y p d) : y ≤ v := by
  obtain ⟨d', m, t, -, -⟩ := h
  have h1 := trace_le2 t
  have h2 := BottomTransport.cellR_lt v n
  have h3 := CWStart.cell_ge y m
  by_contra hle
  have hlt : v < y := not_le.mp hle
  have g : gapOf v = 1 / 2 ^ (hmax v + 1) := rfl
  exact (succ_eq fv).2 y fy ⟨hlt, by rw [← g]; linarith⟩

section Field1
variable {P v X V : ℚ} {H k : ℕ}

/-! ## 2. Field 1, its reach, and the mismatch above v -/

/-- **Field 1 of `Col33T`**, verbatim: the entry, the chain and
the lowering `lower` to `R0 = (α, β)` at `q1 ≥ M`. -/
structure Field1 (fr : Frame P v X V H k) (n : ℕ) where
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

/-- Field 1 of a `Col33T`. -/
def Field1.ofCol33T {n D : ℕ} {e : ℤ} {fr : Frame P v X V H k} (c : Col33T fr n D e) :
    Field1 fr n :=
  ⟨c.x, c.g, c.E, c.p0, c.d0, c.fx, c.x1, c.xv, c.gx, c.gM, c.chain, c.R0, c.R0a, c.R0b,
    c.q1, c.c1, c.lower, c.hq1⟩

/-- **Field 1 is a reach of the top**: grid visit, chain, then the lowering. -/
theorem field1_reach (fv : IsFusible v) {n : ℕ} {fr : Frame P v X V H k} (f : Field1 fr n) :
    Reach v n f.R0.Y f.q1 f.c1 :=
  jwalk_reach f.lower (reach_entry fv n f.fx f.x1 f.xv f.gx f.gM f.chain)

/-- **Field 1 forces `Y(α, β) ≤ v`.** -/
theorem field1_top_le (fv : IsFusible v) {n : ℕ} {fr : Frame P v X V H k} (f : Field1 fr n) :
    f.R0.Y ≤ v :=
  reach_le_v fv f.R0.fusY (field1_reach fv f)

/-- **Every `Col33T` has its top `(α, β)` at or below v.** -/
theorem col33T_top_le (fv : IsFusible v) {n D : ℕ} {e : ℤ} {fr : Frame P v X V H k}
    (c : Col33T fr n D e) : c.R0.Y ≤ v :=
  field1_top_le fv (Field1.ofCol33T c)

/-- **MISMATCH.** If the projection of
`(α, β)` lies above v (the `Y_* = Z_run v` with `γ = β`), no `Col33T` exists: field 1
cannot be met. -/
theorem col33T_none_above (fv : IsFusible v) {n D : ℕ} {e : ℤ} {fr : Frame P v X V H k}
    (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (above : v < R0.Y) :
    ¬ Nonempty (Col33T fr n D e) := by
  rintro ⟨c⟩
  have h : c.R0 = R0 := vframe_eq (c.R0a.trans R0a.symm) (c.R0b.trans R0b.symm)
  have := col33T_top_le fv c
  rw [h] at this
  linarith

/-- **The top frame `(α, β)` exists** (IH P, `smaller_frames_free` at `i = j_B`). -/
theorem top_frame {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) :
    ∃ R0 : VFrame, R0.a = Splits.sj fr.cA.core fr.cA.j ∧
      R0.b.val = Splits.sj fr.cB.core fr.cB.j := by
  obtain ⟨G, hG⟩ := smaller_frames_free data hk fr
  obtain ⟨ha, hb⟩ := hG fr.cB.j le_rfl
  exact ⟨G fr.cB.j, ha.trans fr.cA.run.symm, hb⟩

/-! ## 3. Field 1 at or below v: the lowering γ → β -/

/-- **One aligned lowering step**: from f to g at the fixed larger
core, the smaller core loses one bit `bit e` at an unchanged lag; the bit is aligned (depth, or
`e + s + 1 ≤ M`, the visit bound at the floor), it is the last digit of f's projection, and (10)
gains it. -/
def LowStep (v : ℚ) (n : ℕ) (f g : VFrame) (e : ℕ) : Prop :=
  f.a = g.a ∧ f.s = g.s ∧ f.b.val - g.b.val = bit e ∧
    (e ≤ hmax f.b.val + 1 ∨ e + g.s + 1 ≤ M v n) ∧
    EraseAt f.Y (e + g.s + 1) ∧ e + g.s + 1 ≤ hmax g.Y + 1

/-- **The lowering γ → β**. Frames `L m, …, L 0 = R0`
at the larger core α, in any order chosen for the pair (walk-data Q3). `L m` is the first
lowering position at or below v (positions above v are positions only), reached
by grid visit on a grid at most M (`Y_* ∈ G_M`). Each step is an aligned
one-bit step (`LowStep`) or a reset at precision at least M (a lag rise is paid by its reset). -/
structure Lowering (v : ℚ) (n : ℕ) (R0 : VFrame) where
  m : ℕ
  L : ℕ → VFrame
  L0 : L 0 = R0
  g : ℕ
  entV : (L m).Y ≤ v
  entG : EnxLimit.Grid (L m).Y g
  entM : g ≤ M v n
  cut : ℕ → ℕ
  r : ℕ → ℕ
  rc : ℕ → ℕ
  step : ∀ i < m, LowStep v n (L (i + 1)) (L i) (cut i) ∨
    (Reach v n (L i).Y (r i) (rc i) ∧ M v n ≤ r i)

namespace Lowering
variable {n : ℕ} {R0 : VFrame}

/-- Step i is a one-bit step. -/
def One (lw : Lowering v n R0) (i : ℕ) : Prop := LowStep v n (lw.L (i + 1)) (lw.L i) (lw.cut i)

/-- Precision update: one-bit as in `JWalk.smaller`, else the reset precision. -/
def fP (lw : Lowering v n R0) (i p : ℕ) : ℕ :=
  open Classical in
  if lw.One i then hmax (lw.L i).Y + 1 + (p - (lw.cut i + (lw.L i).s + 1)) else lw.r i

/-- Count update: one more step, else the reset count. -/
def fC (lw : Lowering v n R0) (i c : ℕ) : ℕ :=
  open Classical in
  if lw.One i then c + 1 else lw.rc i

/-- Tracked precision (entry at M) and count (entry at 0). -/
def prec (lw : Lowering v n R0) : ℕ → ℕ := posPrec lw.m (M v n) lw.fP
def cnt (lw : Lowering v n R0) : ℕ → ℕ := posPrec lw.m 0 lw.fC

/-- **No precision is lost**: a one-bit step's gain covers its cut, and
each reset is at least M. -/
theorem prec_floor (lw : Lowering v n R0) : ∀ i, M v n ≤ lw.prec i := by
  refine posPrec_floor le_rfl (fun i hi p hp => ?_)
  unfold fP
  split_ifs with h
  · have := h.2.2.2.2.2
    omega
  · rcases lw.step i hi with h' | h'
    · exact absurd h' h
    · exact h'.2

/-- **The lowering is a walk with jumps** from the entry to R0. -/
theorem walk (lw : Lowering v n R0) :
    JWalk v n (lw.L lw.m) (M v n) 0 R0 (lw.prec 0) (lw.cnt 0) := by
  have st : ∀ i < lw.m, JWalk v n (lw.L (i + 1)) (lw.prec (i + 1)) (lw.cnt (i + 1))
      (lw.L i) (lw.prec i) (lw.cnt i) := by
    intro i hi
    have ep : lw.prec i = lw.fP i (lw.prec (i + 1)) := posPrec_step hi
    have ec : lw.cnt i = lw.fC i (lw.cnt (i + 1)) := posPrec_step hi
    have fl := lw.prec_floor (i + 1)
    rw [ep, ec]
    unfold fP fC
    by_cases h : lw.One i
    · rw [if_pos h, if_pos h]
      obtain ⟨ha, hs, hb, al, er, gain⟩ := h
      refine .smaller ha hs hb ?_ ⟨er.1, er.2, gain⟩ (.nil _ _ _)
      rcases al with a | a
      · exact Or.inl a
      · exact Or.inr (by omega)
    · rw [if_neg h, if_neg h]
      rcases lw.step i hi with h' | ⟨re, -⟩
      · exact absurd h' h
      · exact .reset re (.nil _ _ _)
  have w := jwalk_chain (v := v) (n := n) (Fr := lw.L) (ps := lw.prec) (cs := lw.cnt) st
    lw.m le_rfl
  have p0 : lw.prec lw.m = M v n := posPrec_above le_rfl
  have c0 : lw.cnt lw.m = 0 := posPrec_above le_rfl
  rw [p0, c0, lw.L0] at w
  exact w

end Lowering

/-- **Field 1 from the lowering**: x is the lowering's first
position at or below v, the chain is empty, and `lower` is the lowering walk; `q1 ≥ M`. -/
def field1_of_lowering {n : ℕ} {fr : Frame P v X V H k} (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (lw : Lowering v n R0) : Field1 fr n :=
  { x := (lw.L lw.m).Y, g := lw.g, E := lw.L lw.m, p0 := M v n, d0 := 0,
    fx := (lw.L lw.m).fusY, x1 := (lw.L lw.m).one_lt.le, xv := lw.entV, gx := lw.entG,
    gM := lw.entM, chain := Chain.nil _ _, R0 := R0, R0a := R0a, R0b := R0b,
    q1 := lw.prec 0, c1 := lw.cnt 0, lower := lw.walk, hq1 := lw.prec_floor 0 }

/-- `field1_of_lowering` has the lowering's precision and count. -/
theorem field1_of_lowering_q1 {n : ℕ} {fr : Frame P v X V H k} (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (lw : Lowering v n R0) :
    (field1_of_lowering R0 R0a R0b lw : Field1 fr n).q1 = lw.prec 0 ∧
      (field1_of_lowering R0 R0a R0b lw : Field1 fr n).c1 = lw.cnt 0 ∧
      M v n ≤ lw.prec 0 :=
  ⟨rfl, rfl, lw.prec_floor 0⟩

/-- **A lowering forces its target at or below v**: so `Lowering` is asked only there. -/
theorem lowering_top_le (fv : IsFusible v) {n : ℕ} {R0 : VFrame} (lw : Lowering v n R0) :
    R0.Y ≤ v := by
  have re := jwalk_reach lw.walk
    (reach_entry fv n (lw.L lw.m).fusY (lw.L lw.m).one_lt.le lw.entV lw.entG lw.entM
      (Chain.nil _ _))
  exact reach_le_v fv R0.fusY re

end Field1

/-! ## 4. The corrected consumer -/

/-- **Named input `RowCasesTV`**: `RowCasesT`
split at v. When the top `(α, β)` is at or below v, `Col33T` (or the plan branch); when it is
above v, the plan branch, entered at the first position at or below v (`PlanSteps`' `iA`, `iB`),
since there field 1 cannot hold (`col33T_none_above`). -/
def RowCasesTV : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
    ∀ R0 : VFrame, R0.a = Splits.sj fr.cA.core fr.cA.j →
      R0.b.val = Splits.sj fr.cB.core fr.cB.j →
      (R0.Y ≤ v → Nonempty (Col33T fr n D e) ∨
        ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)) ∧
      (v < R0.Y →
        ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ))

/-- **`RowCasesTV` gives `RowCasesT`** (and so `JAlignRows`, `MovedRows`, `HeadWalk`). -/
theorem rowCasesT_of_tv (h : RowCasesTV) : RowCasesT := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨R0, R0a, R0b⟩ := top_frame data hk fr
  obtain ⟨lo, hi⟩ := h data hk fr e he hY R0 R0a R0b
  rcases le_or_gt R0.Y v with hv | hv
  · exact lo hv
  · exact Or.inr (hi hv)

/-- **`RowCasesT` gives `RowCasesTV`**: the split asks no more than `RowCasesT`; above v its
Col33T branch is empty. -/
theorem tv_of_rowCasesT (h : RowCasesT) : RowCasesTV := by
  intro P v X V r n D l H data k hk fr e he hY R0 R0a R0b
  refine ⟨fun _ => h data hk fr e he hY, fun hv => ?_⟩
  rcases h data hk fr e he hY with hc | hp
  · exact absurd hc (col33T_none_above data.fv R0 R0a R0b hv)
  · exact hp

theorem jAlignRows_of_tv (h : RowCasesTV) : JAlignRows :=
  jAlignRows_of_rowCasesT (rowCasesT_of_tv h)

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry.reach_le_v
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry.field1_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry.field1_top_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry.col33T_top_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry.col33T_none_above
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry.top_frame
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry.Lowering.prec_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry.Lowering.walk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry.field1_of_lowering
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry.field1_of_lowering_q1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry.lowering_top_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry.rowCasesT_of_tv
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry.tv_of_rowCasesT
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entry.jAlignRows_of_tv
