-- `LeafLowering`: the γ → β lowering of Col33T field 1, built as Leaf_toplag's LWalk.
module

public import Fusible.LeafEntry
public import Fusible.LeafTopLag
public import Fusible.LeafSmallEdge

@[expose] public section

/-! **The lowering γ → β.**

The entry lemma's witness `(γ, Z, s₀)` (`entry_core`) gives the frame `E = (α, γ)` with `Y_* = (α+Z)/2` on
grid `k+1 ≤ M` ("Y_* ∈ G_M"). The lowering to `R0 = (α, β)` is **one change** of the
smaller argument ("First lower γ to β"), not a chain of one-bit
erasures: `γ − β` need not be a power of two. Since `β ≤ γ` the lag can only rise (`lag_mono`).

* **Fixed lag**: `Y(α,β) = Y_* − (γ−β)/2^{s₀+1}`. γ is aligned by
  (10) at E (`s₀+1+h(γ) ≤ h(Y_*)`, the visit bound "K − s₀ ≥ h(γ)+2"), and β lies on grid
  `m_B − 1 ≤ M − s₀ − 1` by its clock. So the target lies on the current grid and a grid visit
  reaches it with no loss (`fixed_seg`).
* **Lag rise**: the smaller reset (`rise_seg`, the variant of
  `LeafResetReach`'s `lagRise_seg` that reads β's alignment from its clock instead of `h(β) ≤ h(γ)`).
  It lands at `M − s₀ + 4 + s'`, on the lag floor.
* **Entry**: at `E` when `Y_* ≤ v`. Above v the
  two steps are the named input `AboveV`.

The output `LowerOut` is an `LWalk` with its start floor `h0`, so it gives Col33T's `lower`,
`hq1` and `topLag` (`LowerOut.field1`, `LowerOut.topLag`) and Leaf_entry's `Lowering`
(`LowerOut.lowering`, one reset step). -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowering
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
open Leaf_entry Leaf_toplag
noncomputable section

/-! ## 1. Grids of the ceiling stages -/

/-- **A ceiling stage lies on the grid one below its clock** (`depth`; "smaller stages
have depth below their clock"). -/
theorem stage_grid {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) :
    EnxLimit.Grid c.stage (S3Core.clock k c.p c.i - 1) ∧ 0 < S3Core.clock k c.p c.i := by
  obtain ⟨e, le⟩ := StrictCharts.least_exists c.lag.1
  have d := c.depth e le
  exact ⟨gUp le.1 (by omega), by omega⟩

/-! ## 2. The two segments -/

/-- **Fixed-lag lowering is a grid visit**. Same larger argument
and lag, a smaller base `b' ≤ b` on grid ν with `ν + s + 1 ≤ p`: the target is on the grid of
the current precision (b by (10) at f, b' by ν), so it is reached at precision p. -/
theorem fixed_seg {f g : VFrame} {p ν : ℕ} (ha : g.a = f.a) (hs : g.s = f.s)
    (hb : g.b.val ≤ f.b.val) (gb : EnxLimit.Grid g.b.val ν) (hν : ν + f.s + 1 ≤ p) :
    Seg f.Y p g.Y p 0 := by
  intro n hn
  have hB := frame_hB f
  have m2 := le_max_right (hmax (T^[f.s] f.a)) (hmax f.b.val)
  set G := max (hmax f.Y) (ν + f.s + 1) with hG
  have G1 : hmax f.Y ≤ G := le_max_left _ _
  have G2 : ν + f.s + 1 ≤ G := le_max_right _ _
  have Gc : G ≤ hmax f.Y + n + 1 := max_le (by omega) (by omega)
  have gfb : EnxLimit.Grid f.b.val (G - f.s - 1) := Splits.gridF f.b.2.1 (by omega)
  have ggb : EnxLimit.Grid g.b.val (G - f.s - 1) := gUp gb (by omega)
  have q := Leaf_smalledge.grid_div (gSub gfb ggb) (f.s + 1)
  rw [show G - f.s - 1 + (f.s + 1) = G by omega] at q
  have gfY : EnxLimit.Grid f.Y G := Splits.gridF f.fusY G1
  have eY : g.Y = f.Y - (f.b.val - g.b.val) / 2 ^ (f.s + 1) := by
    rw [disp_formula f, disp_formula g, ha, hs]; ring
  have gg : EnxLimit.Grid g.Y G := by rw [eY]; exact gSub gfY q
  have le : g.Y ≤ f.Y := by
    have : (0:ℚ) ≤ (f.b.val - g.b.val) / 2 ^ (f.s + 1) :=
      div_nonneg (by linarith) (by positivity)
    rw [eY]; linarith
  have g1 := g.one_lt
  obtain ⟨d, m, tr, prec, -⟩ := grid_visit_trace g.fusY f.fusY (by linarith) le n G gg Gc
  exact ⟨d, m, tr.lower (by linarith), Nat.zero_le _, by omega⟩

/-- **A lag rise is the smaller reset**. As
`LeafResetReach`'s `lagRise_seg`, but the new base's alignment is a grid ν with `ν + s ≤ p` (its
clock, "ν(b') ≤ m_B ≤ K − s + 1") instead of `h(b') ≤ h(b)`. -/
theorem rise_seg {P : ℚ} (ih : IH P) {f g : VFrame} {p ν : ℕ} (fa : IsFusible f.a)
    (aP : f.a + 1 ≤ P) (ha : g.a = f.a) (lt : f.s < g.s) (gb : EnxLimit.Grid g.b.val ν)
    (hν : ν + f.s ≤ p) : Seg f.Y p g.Y (p - f.s + 4 + g.s) 0 := by
  intro n hn
  have NP : f.N ≤ P := by have := Leaf_rowcases.vN_le f; linarith
  have pr₁ : S3Project.Projection g.b f.a g.s g.N := by rw [← ha]; exact g.proj
  obtain ⟨E, bp, xE, EY, gE, gap⟩ := Leaf_smalledge.next_edge_gap ih fa f.proj NP aP pr₁ lt n
  have L := S3Link.markLift ih fa f.proj NP
  have gm := Leaf_smalledge.new_mid_grid ih fa (by linarith) pr₁ gb
  have sa := Leaf_smalledge.lag_le_height ih fa (by linarith) pr₁.1
  have fnew : IsFusible ((f.a + g.N) / 2) := pr₁.2.2.2.2.2.1
  have hA := frame_hA f
  have hB := frame_hB f
  have e2 : hmax f.Y = hmax ((f.a + f.N) / 2) := rfl
  have sK : f.s ≤ hmax ((f.a + f.N) / 2) + 1 + n := by omega
  have lagK : g.s + 2 ≤ hmax ((f.a + f.N) / 2) + 1 + n := by omega
  have fit : max (hmax f.a + 1) (g.s + 1 + ν) + f.s ≤
      2 * (hmax ((f.a + f.N) / 2) + 1 + n) + 2 := by
    rcases le_total (hmax f.a + 1) (g.s + 1 + ν) with h | h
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

/-! ## 3. The lowering of a frame -/

section Main
variable {P v X V : ℚ} {H k : ℕ}

/-- **The lowering γ → β as an `LWalk`**: an entry frame E at or
below v on a grid at most M (grid visit), the walk to `R0 = (α, β)` with its lag, the start floor, and `q1 ≥ M`. -/
structure LowerOut (fr : Frame P v X V H k) (n : ℕ) (R0 : VFrame) where
  E : VFrame
  g : ℕ
  xv : E.Y ≤ v
  gx : EnxLimit.Grid E.Y g
  gM : g ≤ M v n
  q1 : ℕ
  c1 : ℕ
  lw : LWalk v n (S3Core.clock k fr.cB.p fr.cB.i) (k + 1) E (M v n) 0 R0 q1 c1
  h0 : LagFloor (S3Core.clock k fr.cB.p fr.cB.i) (k + 1) E (M v n)
  hq1 : M v n ≤ q1

/-- **Named input `AboveV`**: the lowering when the entry lemma's top
`Y_* = (α+Z)/2` lies above v but `Y(α, β)` does not. Positions above v are positions only, so neither case can start at E.
* `align`: at fixed lag, `Y_*` is a successor, the descent of α is
  strict, and `T^{s₀} α` lies on grid `k − s₀`.
* `rise`: at a lag rise, the edge lift visited from v (an entry
  frame on a grid at most M, with its floor) and the reset to `R0` at precision at least
  `2M − s₀ + 2`, with `s' ≤ h(α) ≤ M − 1`. -/
structure AboveV (fr : Frame P v X V H k) (n : ℕ) (R0 : VFrame) : Prop where
  align : ∀ (γ : OmegaBase) (Zw : ℚ) (s0 : ℕ), fr.cB.stage ≤ γ.val → γ.val ≤ fr.cA.stage →
    S3Project.Projection γ fr.cA.stage s0 Zw → Zw ≤ fr.B → EnxLimit.Grid Zw k →
    s0 + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1 →
    v < (fr.cA.stage + Zw) / 2 → R0.Y ≤ v → R0.s = s0 →
    EnxLimit.Grid (T^[s0] fr.cA.stage) (k - s0)
  rise : ∀ (γ : OmegaBase) (Zw : ℚ) (s0 : ℕ), fr.cB.stage ≤ γ.val → γ.val ≤ fr.cA.stage →
    S3Project.Projection γ fr.cA.stage s0 Zw → Zw ≤ fr.B → EnxLimit.Grid Zw k →
    s0 + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1 →
    v < (fr.cA.stage + Zw) / 2 → R0.Y ≤ v → s0 < R0.s →
    ∃ (E : VFrame) (g q c : ℕ), E.Y ≤ v ∧ EnxLimit.Grid E.Y g ∧ g ≤ M v n ∧
      LagFloor (S3Core.clock k fr.cB.p fr.cB.i) (k + 1) E (M v n) ∧
      Seg E.Y (M v n) R0.Y q c ∧ 2 * M v n + 2 ≤ q + s0 ∧ R0.s + 1 ≤ M v n

/-- **The entry lemma's top frame**: `E = (α, γ)` with lag s₀, on grid `k+1 ≤ M`,
`β ≤ γ`, the lag only rising to R0 (`s₀ ≤ s(α,β)`), and the floor `s₀ + m_B ≤ k+1`. -/
theorem entry_frame {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) :
    ∃ (γ : OmegaBase) (Zw : ℚ) (s0 : ℕ) (E : VFrame),
      fr.cB.stage ≤ γ.val ∧ γ.val ≤ fr.cA.stage ∧ S3Project.Projection γ fr.cA.stage s0 Zw ∧
      Zw ≤ fr.B ∧ EnxLimit.Grid Zw k ∧ s0 + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1 ∧
      E.a = fr.cA.stage ∧ E.b = γ ∧ E.s = s0 ∧ E.Y = (fr.cA.stage + Zw) / 2 ∧
      EnxLimit.Grid E.Y (k + 1) ∧ k + 1 ≤ M v n ∧ s0 ≤ R0.s := by
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  obtain ⟨-, -, -, Bv⟩ := Leaf_headrow.frame_le data hk fr
  have BP : fr.B ≤ P := Bv.trans data.cut
  obtain ⟨-, αB⟩ := Leaf_headrow.core_order data hk fr
  have gB : EnxLimit.Grid fr.B k := by
    rcases fr.sides with ⟨-, hB⟩ | ⟨-, hB⟩ <;> rw [hB] <;> exact (roof_spec _ k).1
  obtain ⟨γ, Zw, s0, βγ, γα, pr0, ZB, gZ, -, sm⟩ :=
    Leaf_entrywitness.entry_core data.ih fr.cA fr.cB fr.order αB BP gB
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  have hβ : R0.b.val = fr.cB.stage := R0b.trans fr.cB.run
  obtain ⟨gα0, -⟩ := stage_grid fr.cA
  have gα : EnxLimit.Grid fr.cA.stage k :=
    gUp gα0 (by unfold S3Core.clock; split_ifs <;> omega)
  have a1 : 1 ≤ fr.cA.stage := by rw [← hα]; exact R0.a1
  have lagR : S3Project.Lag R0.b fr.cA.stage R0.s := by have := R0.proj.1; rwa [hα] at this
  have sle : s0 ≤ R0.s := lag_mono (by rw [hβ]; exact βγ) lagR pr0.1
  exact ⟨γ, Zw, s0, ⟨fr.cA.stage, γ, a1, s0, Zw, pr0⟩, βγ, γα, pr0, ZB, gZ, sm, rfl, rfl, rfl,
    rfl, plan_half_grid (gAdd gα gZ), kM, sle⟩

/-- **The lowering exists** for every frame whose top
`R0 = (α, β)` is at or below v (above v there is no Col33T, `col33T_none_above`), under
`AboveV` (used only when the entry lemma's `Y_*` is above v). -/
theorem lowerOut_exists {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (hv : R0.Y ≤ v) (ab : AboveV fr n R0) : Nonempty (LowerOut fr n R0) := by
  obtain ⟨γ, Zw, s0, E, βγ, γα, pr0, ZB, gZ, sm, Ea, Eb, Es, EY, gE, kM, sle⟩ :=
    entry_frame data hk fr R0 R0a R0b
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  have hβ : R0.b.val = fr.cB.stage := R0b.trans fr.cB.run
  obtain ⟨-, -, Av, -⟩ := Leaf_headrow.frame_le data hk fr
  have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.above; linarith [data.cut]
  have fα : IsFusible fr.cA.stage := fr.cA.lag.1
  obtain ⟨gβ, mB0⟩ := stage_grid fr.cB
  have gβ' : EnxLimit.Grid R0.b.val (S3Core.clock k fr.cB.p fr.cB.i - 1) := by rw [hβ]; exact gβ
  have bγ : R0.b.val ≤ E.b.val := by rw [hβ, Eb]; exact βγ
  have haE : R0.a = E.a := hα.trans Ea.symm
  have h0E : LagFloor (S3Core.clock k fr.cB.p fr.cB.i) (k + 1) E (M v n) :=
    fixed_floor (by rw [Es]; exact sm)
  rcases le_or_gt E.Y v with ev | ev
  · rcases sle.eq_or_lt with eq | lt
    · -- fixed lag: a grid visit from E
      have sg : Seg E.Y (M v n) R0.Y (M v n) 0 :=
        fixed_seg haE (by rw [Es]; exact eq.symm) bγ gβ' (by rw [Es]; omega)
      exact ⟨⟨E, k + 1, ev, gE, kM, M v n, 0 + 0,
        .jump sg (fixed_floor (by rw [← eq]; exact sm)) (.nil _ _ _), h0E, le_rfl⟩⟩
    · -- lag rise: the smaller reset from E
      have sg := rise_seg (p := M v n) data.ih (f := E) (g := R0) (by rw [Ea]; exact fα)
        (by rw [Ea]; exact αP) haE (by rw [Es]; exact lt) gβ' (by rw [Es]; omega)
      refine ⟨⟨E, k + 1, ev, gE, kM, M v n - E.s + 4 + R0.s, 0 + 0, .jump sg ?_ (.nil _ _ _),
        h0E, by rw [Es]; omega⟩⟩
      unfold LagFloor; left; rw [Es]; omega
  · rcases sle.eq_or_lt with eq | lt
    · -- fixed lag above v: R0 is on grid k+1 and is the entry
      have gx := ab.align γ Zw s0 βγ γα pr0 ZB gZ sm (by rw [← EY]; exact ev) hv eq.symm
      obtain ⟨gα0, -⟩ := stage_grid fr.cA
      have gα : EnxLimit.Grid fr.cA.stage (k + 1) :=
        gUp gα0 (by unfold S3Core.clock; split_ifs <;> omega)
      have gβk : EnxLimit.Grid R0.b.val (k - s0) := gUp gβ' (by omega)
      have gd := Leaf_smalledge.grid_div (gSub (gAdd gβk (gOne _)) gx) (s0 + 1)
      rw [show k - s0 + (s0 + 1) = k + 1 by omega] at gd
      have gR : EnxLimit.Grid R0.Y (k + 1) := by
        rw [disp_formula R0, hα, ← eq]
        exact gAdd gα gd
      exact ⟨⟨R0, k + 1, hv, gR, kM, M v n, 0, .nil _ _ _,
        fixed_floor (by rw [← eq]; exact sm), le_rfl⟩⟩
    · -- lag rise above v: the edge lift visited from v, then the reset
      obtain ⟨E', g', q, c, ev', gE', gM', fl', sg, hq, hs'⟩ :=
        ab.rise γ Zw s0 βγ γα pr0 ZB gZ sm (by rw [← EY]; exact ev) hv lt
      refine ⟨⟨E', g', ev', gE', gM', q, 0 + c, .jump sg ?_ (.nil _ _ _), fl', by omega⟩⟩
      unfold LagFloor; left; omega

/-! ## 4. The consumers: Col33T's field 1 and topLag, Leaf_entry's `Lowering` -/

/-- **Col33T's field 1 from the lowering**: entry E, empty chain,
`lower = lw.toJWalk`, `q1 ≥ M`. -/
def LowerOut.field1 {n : ℕ} {fr : Frame P v X V H k} {R0 : VFrame}
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (o : LowerOut fr n R0) : Field1 fr n :=
  { x := o.E.Y, g := o.g, E := o.E, p0 := M v n, d0 := 0, fx := o.E.fusY,
    x1 := o.E.one_lt.le, xv := o.xv, gx := o.gx, gM := o.gM, chain := Chain.nil _ _,
    R0 := R0, R0a := R0a, R0b := R0b, q1 := o.q1, c1 := o.c1, lower := o.lw.toJWalk,
    hq1 := o.hq1 }

/-- **Col33T.topLag from the lowering**, via `col33T_topLag`. -/
theorem LowerOut.topLag {n D : ℕ} (hk : k = k0 v n D) {fr : Frame P v X V H k} {R0 : VFrame}
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (o : LowerOut fr n R0) {G : ℕ → VFrame} (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) :
    fr.N ≤ v → (G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ o.q1 :=
  col33T_topLag hk fr R0a R0b o.hq1 o.lw o.h0 hGa hGb

/-- **Leaf_entry's `Lowering`**: one step `E → R0`, its reset alternative (a reach
of R0 at `q1 ≥ M`). No `LowStep` is needed. -/
def LowerOut.lowering (fv : IsFusible v) {n : ℕ} {fr : Frame P v X V H k} {R0 : VFrame}
    (o : LowerOut fr n R0) : Lowering v n R0 where
  m := 1
  L := fun i => if i = 0 then R0 else o.E
  L0 := if_pos rfl
  g := o.g
  entV := by
    show (if (1:ℕ) = 0 then R0 else o.E).Y ≤ v
    rw [if_neg one_ne_zero]; exact o.xv
  entG := by
    show EnxLimit.Grid (if (1:ℕ) = 0 then R0 else o.E).Y o.g
    rw [if_neg one_ne_zero]; exact o.gx
  entM := o.gM
  cut := fun _ => 0
  r := fun _ => o.q1
  rc := fun _ => o.c1
  step := fun i hi => by
    obtain rfl : i = 0 := by omega
    refine Or.inr ⟨?_, o.hq1⟩
    show Reach v n (if (0:ℕ) = 0 then R0 else o.E).Y o.q1 o.c1
    rw [if_pos rfl]
    exact jwalk_reach o.lw.toJWalk
      (reach_entry fv n o.E.fusY o.E.one_lt.le o.xv o.gx o.gM (Chain.nil _ _))

/-- **Field 1 and topLag together** for every frame with `Y(α, β) ≤ v`, under `AboveV`. -/
theorem field1_topLag {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (hv : R0.Y ≤ v) (ab : AboveV fr n R0) :
    ∃ f : Field1 fr n, f.R0 = R0 ∧ M v n ≤ f.q1 ∧
      ∀ {G : ℕ → VFrame}, (∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage) →
        (∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) →
        fr.N ≤ v → (G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ f.q1 := by
  obtain ⟨o⟩ := lowerOut_exists data hk fr R0 R0a R0b hv ab
  exact ⟨o.field1 R0a R0b, rfl, o.hq1, fun hGa hGb => o.topLag hk R0a R0b hGa hGb⟩

/-- **Leaf_entry's `Lowering` exists** under the same inputs. -/
theorem lowering_exists {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (hv : R0.Y ≤ v) (ab : AboveV fr n R0) : Nonempty (Lowering v n R0) := by
  obtain ⟨o⟩ := lowerOut_exists data hk fr R0 R0a R0b hv ab
  exact ⟨o.lowering data.fv⟩

end Main

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowering

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowering.stage_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowering.fixed_seg
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowering.rise_seg
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowering.entry_frame
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowering.lowerOut_exists
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowering.LowerOut.field1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowering.LowerOut.topLag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowering.LowerOut.lowering
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowering.field1_topLag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowering.lowering_exists
