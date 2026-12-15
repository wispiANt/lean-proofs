-- CarryBelow reduced to `GeoIn` at k + 1 = M; the bottom column closed.
module

public import Fusible.Leaves19

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaves20
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
open Leaf_unit1t Leaf_resetreach Leaves15 Leaves16 Leaves17 Leaves18
noncomputable section

/-! ## 1. The lowering at carry one, with the bottom lag slack

the lowering (`Leaves16.lowerOut_low`, `rise_above`) with its actual landing precision: in the bottom
column (`k + 2 = M`) the top's lag fits one place below the landing, `s(α, β) + m_B + 1 ≤ q1` (the
`ordersV_lag1` slack on the constructed lowering: `s₀ + m_B ≤ k + 1 = M − 1`). -/

section Low
variable {P v X V : ℚ} {H k : ℕ}
open Leaf_lowering Leaf_entry Leaf_toplag

/-- **`lowerOut_low` with its landing precision** (the same three branches); at `k + 2 = M` the lag of the
top fits below the landing with one to spare. -/
theorem lowerOut_low1 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (γ : OmegaBase) (s0 : ℕ) (E : VFrame) (βγ : fr.cB.stage ≤ γ.val)
    (sm : s0 + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1) (Ea : E.a = fr.cA.stage) (Eb : E.b = γ)
    (Es : E.s = s0) (gE : EnxLimit.Grid E.Y (k + 1)) (sle : s0 ≤ R0.s)
    {e : ℤ} (he : (e : ℚ) = carry v X V r n H k) (Zw : ℚ)
    (pr0 : S3Project.Projection γ fr.cA.stage s0 Zw) (ZB : Zw ≤ fr.B)
    (EY : E.Y = (fr.cA.stage + Zw) / 2) (hv : R0.Y ≤ v) (ev : E.Y ≤ v ∨ s0 = R0.s) :
    ∃ o : LowerOut fr n R0, k + 2 = M v n → R0.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ o.q1 := by
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  rcases le_or_gt E.Y v with ev | above
  swap
  · -- fixed lag above v: R0 is on grid k+1 and is the entry (lowering's third branch, align proved)
    have eq : s0 = R0.s := ev.resolve_left (not_le.mpr above)
    have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
    have hβ : R0.b.val = fr.cB.stage := R0b.trans fr.cB.run
    obtain ⟨gβ, mB0⟩ := stage_grid fr.cB
    have gβ' : EnxLimit.Grid R0.b.val (S3Core.clock k fr.cB.p fr.cB.i - 1) := by rw [hβ]; exact gβ
    have gx := align_above data hk fr he R0 R0a R0b γ Zw s0 βγ pr0 ZB (by rw [← EY]; exact above) hv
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
      fixed_floor (by rw [← eq]; exact sm), le_rfl⟩, fun hb => by
        show R0.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ M v n
        omega⟩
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
  rcases sle.eq_or_lt with eq | lt
  · have sg : Seg E.Y (M v n) R0.Y (M v n) 0 :=
      fixed_seg haE (by rw [Es]; exact eq.symm) bγ gβ' (by rw [Es]; omega)
    exact ⟨⟨E, k + 1, ev, gE, kM, M v n, 0 + 0,
      .jump sg (fixed_floor (by rw [← eq]; exact sm)) (.nil _ _ _), h0E, le_rfl⟩, fun hb => by
        show R0.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ M v n
        omega⟩
  · have sg := rise_seg (p := M v n) data.ih (f := E) (g := R0) (by rw [Ea]; exact fα)
      (by rw [Ea]; exact αP) haE (by rw [Es]; exact lt) gβ' (by rw [Es]; omega)
    refine ⟨⟨E, k + 1, ev, gE, kM, M v n - E.s + 4 + R0.s, 0 + 0,
      .jump sg (by unfold LagFloor; left; rw [Es]; omega) (.nil _ _ _), h0E, by rw [Es]; omega⟩,
      fun hb => ?_⟩
    show R0.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ M v n - E.s + 4 + R0.s
    rw [Es]
    omega

/-- **The lag of a rising top fits below M** (`rise_above`'s own bounds: `s(α, β) ≤ h(α)`,
`h(α) + 1 ≤ h(Y_*) ≤ M`). -/
theorem rise_lag1 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (γ : OmegaBase) (Zw : ℚ) (s0 : ℕ)
    (βγ : fr.cB.stage ≤ γ.val) (pr0 : S3Project.Projection γ fr.cA.stage s0 Zw) (ZB : Zw ≤ fr.B)
    (gW : EnxLimit.Grid ((fr.cA.stage + Zw) / 2) (k + 1))
    (hY : v < (fr.cA.stage + Zw) / 2) (hv : R0.Y ≤ v) : R0.s + 1 ≤ M v n := by
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  have hMd : M v n = hmax v + 1 + n := rfl
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  obtain ⟨-, -, Av, Bv⟩ := Leaf_headrow.frame_le data hk fr
  have fα : IsFusible fr.cA.stage := fr.cA.lag.1
  have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.above; linarith [data.cut]
  have v0 : 0 < v := by linarith [data.band]
  have tZ := top_lt_Z data hk fr he R0 R0a R0b γ Zw s0 βγ pr0 ZB hY hv
  have fW : IsFusible ((fr.cA.stage + Zw) / 2) := pr0.2.2.2.2.2.1
  have hWM : hmax ((fr.cA.stage + Zw) / 2) ≤ M v n :=
    Leaf_abovev2.window_hmax data.fv v0 fW hY tZ.le (gUp gW kM) (by omega)
  have pr₁ : S3Project.Projection R0.b fr.cA.stage R0.s R0.N := by rw [← hα]; exact R0.proj
  have hαW : hmax fr.cA.stage + 1 ≤ hmax ((fr.cA.stage + Zw) / 2) := pr0.2.2.2.2.2.2.1
  have sα := Leaf_smalledge.lag_le_height data.ih fα (by linarith) pr₁.1
  omega

/-- **Field 1 at a top at or below v** (`trace_lowCase`'s four branches), with the lowering's topLag and
the bottom lag slack `s(α, β) + m_B + 1 ≤ q1` at `k + 2 = M`. -/
theorem field1_below {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hv : R0.Y ≤ v) :
    ∃ f1 : Field1 fr n, f1.R0 = R0 ∧
      (∀ {G : ℕ → VFrame}, (∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage) →
        (∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) →
        fr.N ≤ v → (G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ f1.q1) ∧
      (k + 2 = M v n → R0.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ f1.q1) := by
  obtain ⟨γ, Zw, s0, E, βγ, -, pr0, ZB, -, sm, Ea, Eb, Es, EY, gE, -, sle⟩ :=
    entry_frame data hk fr R0 R0a R0b
  by_cases easy : E.Y ≤ v ∨ s0 = R0.s
  · obtain ⟨o, lag1⟩ := lowerOut_low1 data hk fr R0 R0a R0b γ s0 E βγ sm Ea Eb Es gE sle he Zw
      pr0 ZB EY hv easy
    exact ⟨o.field1 R0a R0b, rfl, o.topLag hk R0a R0b, lag1⟩
  · push Not at easy
    obtain ⟨above, ne⟩ := easy
    have hY : v < (fr.cA.stage + Zw) / 2 := by rw [← EY]; exact above
    have gW : EnxLimit.Grid ((fr.cA.stage + Zw) / 2) (k + 1) := by rw [← EY]; exact gE
    obtain ⟨q, c, re, hq, fl⟩ := rise_above data hk fr he R0 R0a R0b γ Zw s0 βγ pr0 ZB sm gW hY hv
      (lt_of_le_of_ne sle ne)
    have s1 := rise_lag1 data hk fr he R0 R0a R0b γ Zw s0 βγ pr0 ZB gW hY hv
    have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
    obtain ⟨K', d', qK, -, ch⟩ := chain_of_reach data.fv (by linarith [data.band]) R0.fusY
      R0.one_lt.le re
    have hMK : M v n ≤ K' := (show M v n ≤ q by omega).trans qK
    let f1 : Field1 fr n :=
      { x := v, g := M v n, E := R0, p0 := K', d0 := d', fx := data.fv,
        x1 := by linarith [data.band], xv := le_rfl,
        gx := Splits.gridF data.fv (by unfold M; omega), gM := le_rfl, chain := ch,
        R0 := R0, R0a := R0a, R0b := R0b, q1 := K', c1 := d', lower := JWalk.nil _ _ _,
        hq1 := hMK }
    refine ⟨f1, rfl, fun hGa hGb =>
      col33T_topLag hk fr R0a R0b hMK (LWalk.nil R0 K' d') (Or.inl (by omega)) hGa hGb,
      fun hb => ?_⟩
    show R0.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ K'
    omega

end Low

/-! ## 2. Field 5 at carry one on the built data (`Leaves15.below_rows` with the lowering for `AboveV`) -/

section Below
variable {P v X V : ℚ} {H k : ℕ}
open Leaf_entry

/-- **Reach and rows at carry one from field 1, topLag and `GeoIn`** (`Leaves15.below_rows`, its two
orders, with `col33U_rows` at `e = 1`). `GeoIn` is asked only on the data built from this field 1. -/
theorem rows_e1_of_field1 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (e1 : e = 1) (f1 : Field1 fr n)
    (tl : ∀ {G : ℕ → VFrame}, (∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage) →
      (∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) →
      fr.N ≤ v → (G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ f1.q1)
    (geo : ∀ c : Col33C fr n D 0, c.R0 = f1.R0 → c.q1 = f1.q1 → GeoIn data hk fr c) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := by
  classical
  obtain ⟨G, hG⟩ := smaller_frames_free data hk fr
  have hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage := fun i hi => (hG i hi).1
  have hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i := fun i hi => (hG i hi).2
  by_cases hc : f1.R0.b.val ≤ fr.cA.core
  · let q : Leaves14.Col33Q fr n :=
      ⟨f1, G, hGa, hGb, tl hGa hGb, PSum.inl (order1_larger data hk fr f1 hc)⟩
    have g := geoC_of_in data hk fr (Leaves14.col33C_of_Q data hk fr q)
      (fun _ => order1_larger_P1 data hk fr f1 hc)
      (fun h0 _ jb => by
        have : fr.cB.j = 0 := h0
        omega)
      (geo _ rfl rfl)
    exact col33U_rows data hk fr
      (⟨col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q),
        Or.inr ⟨e1, unit1_of_geoC data hk fr _ g⟩⟩ : Col33U fr n D e)
  · have cr : fr.cA.core < f1.R0.b.val := not_le.mp hc
    let q : Leaves14.Col33Q fr n := ⟨f1, G, hGa, hGb, tl hGa hGb,
      PSum.inl (order1_cross data fr f1 cr)⟩
    have g : Unit1GeoC fr (col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q)) := by
      refine geoC_of_in data hk fr (Leaves14.col33C_of_Q data hk fr q) (fun hj => ?_)
        (fun _ r2 jb => ?_) (geo _ rfl rfl)
      swap
      · have hP := (order1_cross_P1 data fr f1 cr).2 r2
        have hK1 : k1 (col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q)) ≤
            jointK (col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q)) := le_max_left _ _
        have e1' : k1 (col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q)) =
            (order1_cross data fr f1 cr).P1 := by
          show posPrec 0 (order1_cross data fr f1 cr).P1
            (fS fr (col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q)).Hm
              (col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q)).rS1) 0 = _
          exact posPrec_above (le_refl 0)
        have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
        have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
        have hq := f1.hq1
        show S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤
          jointK (col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q))
        omega
      exfalso
      apply hc
      rw [f1.R0b, ← Leaf_unit1geo.stage_core_of_j0 fr hj, fr.cB.run]
      exact fr.order
    exact col33U_rows data hk fr
      (⟨col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q),
        Or.inr ⟨e1, unit1_of_geoC data hk fr _ g⟩⟩ : Col33U fr n D e)

/-- **A top with both runs empty is the frame**: its lag is the frame's (`foot_lag`). -/
theorem top_s_of_j0 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (jb : fr.cB.j = 0) : R0.s = fr.s :=
  foot_lag data hk fr (G := fun _ => R0) (R0a.trans fr.cA.run)
    (by show R0.b.val = _; rw [R0b, jb])

/-- **`GeoIn` in the bottom column** (`k = D = M − 2`, bottom rows): `twoCore` is void (a clock is at
most `k + 1 < M`), `time` is void (`D < h(v) + n`), and the two lag fields hold from the lowering's slack
`s + m_B + 1 ≤ q1 ≤ P2 ≤ K`; the A side from `K ≥ M + j_B ≥ m_A + 1`. -/
theorem geoIn_bottom {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (kM2 : k + 2 = M v n) (hD : D + 2 = M v n)
    (c : Col33C fr n D 0)
    (lag1 : fr.cA.j = 0 → fr.cB.j = 0 → fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ c.q1) :
    GeoIn data hk fr c := by
  obtain ⟨-, p1, a2, fl, -, o1⟩ := col33T_facts data hk fr (col33T_of_C data hk fr c)
  have hK1 : k1 (col33T_of_C data hk fr c) ≤ jointK (col33T_of_C data hk fr c) := le_max_left _ _
  have hK2 : k2 (col33T_of_C data hk fr c) ≤ jointK (col33T_of_C data hk fr c) := le_max_right _ _
  have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
  have fl' : c.q1 ≤ p2 (col33T_of_C data hk fr c) := fl
  refine ⟨fun _ _ h _ _ => by exfalso; omega, fun ja jb _ => Or.inl ?_,
    fun ja jb _ => ⟨?_, Or.inl (by omega)⟩, fun _ _ h => by exfalso; unfold M at hD; omega⟩
  · have := lag1 ja jb
    omega
  · have := lag1 ja jb
    omega

/-- **What is left of `CarryBelow`** (positive runs, no runs, at `k = M − 1`): Leaves15's `GeoIn`
on the data of a top at or below v. -/
def GeoTop : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ} (hk : k = k0 v n D) (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v → e = 1 → k + 1 = M v n → ∀ R0 : VFrame,
    R0.a = Splits.sj fr.cA.core fr.cA.j → R0.b.val = Splits.sj fr.cB.core fr.cB.j → R0.Y ≤ v →
    ∀ c : Col33C fr n D 0, c.R0 = R0 → GeoIn data hk fr c

/-- **`CarryBelow` from `GeoTop`**: field 1 by the lowering (`field1_below`), field 5 by `GeoIn`; in the
bottom column `GeoIn` is proved (`geoIn_bottom`), off it `GeoTop` is asked. -/
theorem carryBelow_of_top (h : GeoTop) : CarryBelow := by
  intro P v X V r n D l H data k hk fr e he hY e1 R0 R0a R0b hv
  obtain ⟨f1, f1R, tl, lag1⟩ := field1_below data hk fr he R0 R0a R0b hv
  refine rows_e1_of_field1 data hk fr e1 f1 tl (fun c cR cq => ?_)
  rcases Leaf_headlevel.column data hk he with ⟨kM2, hD, -⟩ | ⟨kM1, -, -⟩
  · refine geoIn_bottom data hk fr kM2 hD c (fun _ jb => ?_)
    have s := top_s_of_j0 data hk fr R0 R0a R0b jb
    have := lag1 kM2
    rw [cq]
    omega
  · exact h data hk fr e he hY e1 kM1 R0 R0a R0b hv c (cR.trans f1R)

end Below

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaves20

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves20.lowerOut_low1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves20.rise_lag1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves20.field1_below
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves20.rows_e1_of_field1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves20.top_s_of_j0
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves20.geoIn_bottom
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves20.carryBelow_of_top
