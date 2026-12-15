-- `LeafUnit1Geo`: the open fields of Leaf_unit1t.Unit1Geo (Col33T field 5 geometry).
module

public import Fusible.LeafUnit1T
public import Fusible.LeafResetReach
public import Fusible.LeafHeadLevel

@[expose] public section

/-! **The geometry of field 5.**

`Leaf_unit1t.unit1_of_geo` proves the `e = 1` margins at the joined visit from `Unit1Geo`. This
module studies the remaining geometric hypotheses (`GeoRest`) on the data built by `col33T_of_C` in `LeafResetReach`.

* **the carry** `e ≤ 0 ∨ e = 1` (`carry01`), from `LeafHeadLevel`'s `column`;
* **`mateLag`** at `j_A = 0`: there `α = a`, so order 1's mate run is
  order 2's smaller run; its top `(a, β)` is order 2's top `(α, β)`, whose lag floor is
  `topLag_of_C`; `LeafResetReach`'s resets keep `K − s_current` and add one place per step
  (`mrun_lag`). `atZero` builds that order 1 from any `Col33C`;
* **`topIn` at `j_A = 0`** (`i1 = j_B` there);
* **`twoShort`** is proved unless A is a translate at the maximal
  clock `M` and `j_A ≤ j_B` (`GeoRest.twoCore`, the intermediate-limit argument): a non-maximal
  clock or `j_B < j_A` funds A's side outright (`K ≥ M + j_A`);
* **`noRuns`** is proved from the two displacement branches
  (`lamElig`, `rhoSide`) and the time unit (`time`): `λ > 0` makes A no translate
  (`clock_lt_of_lam_pos`), so A's side is funded by the clock and only b's eligibility is left.
* The consumer asks the geometry only at `e = 1` (`RowCasesG1`, `RowCasesR`); `Unit1Geo` is used
  nowhere else. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
open Leaf_unit1t Leaf_resetreach
noncomputable section

/-! ## 1. The carry is 0 or 1 -/

/-- **The carry of the initial column is 0 or 1**: in bottom it is 1 (`carry_at_D`), off the
bottom it is a digit (`carry_val`). From `LeafHeadLevel`'s `column`. -/
theorem carry01 {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ} (hk : k = k0 v n D) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k) :
    e ≤ 0 ∨ e = 1 := by
  rcases Leaf_headlevel.column data hk he with ⟨-, -, h⟩ | ⟨-, -, h | h⟩
  · exact Or.inr h
  · exact Or.inl h.le
  · exact Or.inr h

section Lag
variable {P v X V : ℚ} {H k : ℕ}

/-! ## 2. `mateLag` at `j_A = 0` -/

/-- With no larger run the stage is the core (`α = S^0 a = a`). -/
theorem stage_core_of_j0 (fr : Frame P v X V H k) (h : fr.cA.j = 0) :
    fr.cA.stage = fr.cA.core := by
  rw [← fr.cA.run, h, RunWords.sj_zero]

/-- **Order 1's mate run keeps `K − s_current` and gains one per step**
at `LeafResetReach`'s precisions `mPrec`: a one-bit step keeps the lag and gains (`mate_gain`), a lag
rise lands at `p − s + 4 + s'`, and a fixed-lag grid visit at the limit mate gains one. -/
theorem mrun_lag {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {Hm : ℕ → VFrame} {i1 P1 mB : ℕ}
    (hHa : ∀ i ≤ i1, (Hm i).a = fr.cA.core)
    (hHb : ∀ i ≤ i1, (Hm i).b.val = Splits.sj fr.cB.core i)
    (top : (Hm i1).s + mB ≤ P1) :
    ∀ i ≤ i1, (Hm i).s + mB + (i1 - i) ≤ mPrec fr Hm i1 P1 i := by
  intro i hi
  unfold mPrec
  refine posPrec_inv (fun i p => (Hm i).s + mB + (i1 - i) ≤ p)
    (show (Hm i1).s + mB + (i1 - i1) ≤ P1 by omega) (fun i hi p hp => ?_) i hi
  show (Hm i).s + mB + (i1 - i) ≤ updS fr Hm 1 i p
  have hp' : (Hm (i + 1)).s + mB + (i1 - (i + 1)) ≤ p := hp
  have mono := run_mono fr hHa hHb hi
  have cl := cutS_le fr hHb hi.le
  unfold updS
  by_cases h : OneS fr Hm i
  · rw [if_pos h]
    have g := mate_gain data fr hHa hHb hi h
    have e := h.1
    unfold gainS at g
    omega
  · rw [if_neg h]; unfold jumpS; split_ifs <;> omega

/-- **`mateLag` on `LeafResetReach`'s data**. At `j_A = 0` with order 1's top
at `(α, β)` (`i1 = j_B`) reached at `P1 ≥ q1`, the top is order 2's top, whose lag floor is
`topLag_of_C`; `mrun_lag` carries it down the mate run. -/
theorem mateLag_of_C {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (c : Col33C fr n D e)
    (hj : fr.cA.j = 0) (hi : c.i1 = fr.cB.j) (hP : c.q1 ≤ c.P1) :
    (c.Hm c.i1).s + S3Core.clock k fr.cB.p fr.cB.i ≤ c.P1 ∧
    ∀ i < c.i1, ¬ OneS fr c.Hm i →
      (c.Hm i).s + S3Core.clock k fr.cB.p fr.cB.i + (c.i1 - i) ≤ mPrec fr c.Hm c.i1 c.P1 i := by
  have eq : c.Hm c.i1 = c.G fr.cB.j :=
    vframe_eq (by rw [c.hHa _ le_rfl, c.hGa _ le_rfl, stage_core_of_j0 fr hj])
      (by rw [c.hHb _ le_rfl, c.hGb _ le_rfl, hi])
  have top : (c.Hm c.i1).s + S3Core.clock k fr.cB.p fr.cB.i ≤ c.P1 := by
    rw [eq]
    have := topLag_of_C data hk fr c
    omega
  exact ⟨top, fun i hi' _ => mrun_lag data fr c.hHa c.hHb top i hi'.le⟩

/-- **Order 1 at `j_A = 0`**: with no larger run, order 1 is order 2's
smaller run at the mate `α = a`, from the top `(α, β)` reached at `q1` (`top_of_C`). Any `Col33C`
gives one; it meets the `j_A = 0` input of `RowCasesR` (`atZero_top`). -/
def atZero {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {e : ℤ} (c : Col33C fr n D e) (hj : fr.cA.j = 0) :
    Col33C fr n D 0 :=
  { c with
    i1 := fr.cB.j
    hi1 := le_rfl
    Hm := c.G
    hHa := fun i hi => (c.hGa i hi).trans (stage_core_of_j0 fr hj)
    hHb := c.hGb
    P1 := c.q1
    leg1 := ⟨c.c1, top_of_C data fr c⟩
    o1 := by have := c.hq1; omega
    eCase := Or.inl le_rfl }

theorem atZero_top {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {e : ℤ} (c : Col33C fr n D e) (hj : fr.cA.j = 0) :
    (atZero data fr c hj).i1 = fr.cB.j ∧ (atZero data fr c hj).q1 ≤ (atZero data fr c hj).P1 :=
  ⟨rfl, le_rfl⟩

end Lag

/-! ## 3. What is left, and `Unit1Geo` from it -/

section Rest
variable {P v X V : ℚ} {H k : ℕ}

/-- **The remaining hypotheses for field 5.**
* `topIn` for `j_A ≥ 1`;
* `mateExtra` and `largerExtra` as in `Unit1Geo`;
* `twoCore`: both runs nonempty, `j_A ≤ j_B`, A a translate at the
  maximal clock `M` (`k = M − 1`), both mates eligible: at most one margin short (the
  intermediate limits `Y(β,a)`, `Y(b,α)`);
* `lamElig`: with no runs and `λ > 0`, B's margin is funded or b is eligible;
* `rhoSide`: no runs and `λ ≤ 0`: B's side is funded
  (`s + m_B < M`) and a is eligible (or the departure funds A's side);
* `time`: no runs in carry: `M + 1 ≤ q1 + c1`. -/
structure GeoRest (fr : Frame P v X V H k) {n D : ℕ} (c : Col33T fr n D 0) : Prop where
  topIn : 1 ≤ fr.cA.j → 1 ≤ fr.cB.j → 1 ≤ c.i1
  mateExtra : HasLeftRank 2 fr.cA.core →
    ∀ i < c.i1, ¬ OneS fr c.Hm i → c.P1 + (c.i1 - i) + 1 ≤ c.rS1 i
  largerExtra : HasLeftRank 2 fr.cB.core →
    ∀ i < fr.cA.j, ¬ OneA fr i → p2 c + (fr.cA.j - i) + 1 ≤ c.rA i
  twoCore : 1 ≤ fr.cA.j → fr.cA.j ≤ fr.cB.j → S3Core.clock k fr.cA.p fr.cA.i = M v n →
    ¬ HasLeftRank 2 fr.cA.core → ¬ HasLeftRank 2 fr.cB.core →
    S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ jointK c ∨
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ jointK c
  lamElig : fr.cA.j = 0 → fr.cB.j = 0 → 0 < fr.A - 1 - fr.cA.stage →
    fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ jointK c ∨ S3Core.Eligible fr.cB.core
  rhoSide : fr.cA.j = 0 → fr.cB.j = 0 → fr.A - 1 - fr.cA.stage ≤ 0 →
    fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ jointK c ∧
      (S3Core.clock k fr.cA.p fr.cA.i + 1 ≤ jointK c ∨ S3Core.Eligible fr.cA.core)
  time : fr.cA.j = 0 → fr.cB.j = 0 → hmax v + n < D → M v n + 1 ≤ c.q1 + c.c1

/-- **`twoShort` outside its core**: if A's clock is below `M` (bottom, or not a
translate) or the larger run is longer (`j_B < j_A`, so `K ≥ M + j_A`), A's margin holds. -/
theorem twoShort_of_core {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33T fr n D 0)
    (core : 1 ≤ fr.cA.j → fr.cA.j ≤ fr.cB.j → S3Core.clock k fr.cA.p fr.cA.i = M v n →
      ¬ HasLeftRank 2 fr.cA.core → ¬ HasLeftRank 2 fr.cB.core →
      S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ jointK c ∨
        fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ jointK c)
    (ja : 1 ≤ fr.cA.j) (_jb : 1 ≤ fr.cB.j) (ra : ¬ HasLeftRank 2 fr.cA.core)
    (rb : ¬ HasLeftRank 2 fr.cB.core) :
    S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ jointK c ∨
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ jointK c := by
  obtain ⟨-, p1, a2, fl, -, o1⟩ := col33T_facts data hk fr c
  have hK1 : k1 c ≤ jointK c := le_max_left _ _
  have hK2 : k2 c ≤ jointK c := le_max_right _ _
  have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  have hq := c.hq1
  by_cases h : S3Core.clock k fr.cA.p fr.cA.i + 1 ≤ M v n ∨ fr.cB.j < fr.cA.j
  · left
    rcases h with h | h <;> omega
  · rw [not_or, not_le, not_lt] at h
    exact core ja h.2 (by omega) ra rb

/-- **`noRuns` from the two displacement branches and the time unit**. `λ > 0`: A is no translate (`clock_lt_of_lam_pos`), so `m_A ≤ k < M ≤ K` funds
A's side and `lamElig` gives B's side or b's eligibility. `λ ≤ 0`: `rhoSide`. -/
theorem noRuns_of_sides {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33T fr n D 0)
    (ja : fr.cA.j = 0) (jb : fr.cB.j = 0)
    (lamElig : 0 < fr.A - 1 - fr.cA.stage →
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ jointK c ∨ S3Core.Eligible fr.cB.core)
    (rhoSide : fr.A - 1 - fr.cA.stage ≤ 0 →
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ jointK c ∧
        (S3Core.clock k fr.cA.p fr.cA.i + 1 ≤ jointK c ∨ S3Core.Eligible fr.cA.core))
    (time : hmax v + n < D → M v n + 1 ≤ c.q1 + c.c1) :
    Unit1T fr n D (jointK c) (jointK c - fr.cA.j) c.q1 c.c1 := by
  obtain ⟨-, -, a2, fl, -, -⟩ := col33T_facts data hk fr c
  have hK2 : k2 c ≤ jointK c := le_max_right _ _
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  have hq := c.hq1
  unfold Unit1T
  refine ⟨?_, fun _ _ hD => time hD⟩
  by_cases lam : 0 < fr.A - 1 - fr.cA.stage
  · have cl := Leaf_headlevel.clock_lt_of_lam_pos fr.cA lam
    have hA : S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ jointK c := by omega
    rcases lamElig lam with hB | el
    · exact Or.inl ⟨hA, by omega⟩
    · exact Or.inr (Or.inr ⟨hA, el⟩)
  · rcases rhoSide (not_lt.mp lam) with ⟨hB, hA | el⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, el⟩)

/-- **`Unit1Geo` from what is left**: `topIn` and `mateLag` at `j_A = 0` are inputs
(`unit1Geo_of_C` proves them on `LeafResetReach`'s data), `twoShort` and `noRuns` come from their
cores. -/
theorem unit1Geo_of_rest {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33T fr n D 0)
    (ml : fr.cA.j = 0 →
      (c.Hm c.i1).s + S3Core.clock k fr.cB.p fr.cB.i ≤ c.P1 ∧
      ∀ i < c.i1, ¬ OneS fr c.Hm i →
        (c.Hm i).s + S3Core.clock k fr.cB.p fr.cB.i + (c.i1 - i) ≤ c.rS1 i)
    (top0 : fr.cA.j = 0 → 1 ≤ fr.cB.j → 1 ≤ c.i1) (g : GeoRest fr c) : Unit1Geo fr c where
  topIn := fun jb => by
    rcases Nat.eq_zero_or_pos fr.cA.j with ja | ja
    · exact top0 ja jb
    · exact g.topIn ja jb
  mateExtra := g.mateExtra
  largerExtra := g.largerExtra
  mateLag := ml
  twoShort := twoShort_of_core data hk fr c g.twoCore
  noRuns := fun ja jb =>
    noRuns_of_sides data hk fr c ja jb (g.lamElig ja jb) (g.rhoSide ja jb) (g.time ja jb)

/-- **`Unit1Geo` on `LeafResetReach`'s data**: at `j_A = 0` order 1's top is
`(α, β)` at `P1 ≥ q1` (`atZero` builds it; `leg1_of_larger` gives it too), which proves `topIn`
and `mateLag` there (`mateLag_of_C`); the rest is `GeoRest`. -/
theorem unit1Geo_of_C {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33C fr n D 0)
    (z : fr.cA.j = 0 → c.i1 = fr.cB.j ∧ c.q1 ≤ c.P1)
    (g : GeoRest fr (col33T_of_C data hk fr c)) : Unit1Geo fr (col33T_of_C data hk fr c) :=
  unit1Geo_of_rest data hk fr _
    (fun hj => mateLag_of_C data hk fr c hj (z hj).1 (z hj).2)
    (fun hj jb => by
      have := (z hj).1
      show 1 ≤ c.i1
      omega) g

end Rest

/-! ## 4. The consumer asks the geometry only at `e = 1` -/

/-- **Named input `RowCasesG1`**: `RowCasesG` without its carry conjunct (`carry01` proves it),
and with `Unit1Geo` asked only at `e = 1`, the only carry at which `Col33U.eCase` uses it. -/
def RowCasesG1 : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
    (∃ c : Col33T fr n D 0, e = 1 → Unit1Geo fr c) ∨
      ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)

/-- `RowCasesG` (`LeafUnit1T`) gives `RowCasesG1`: the new input is weaker. -/
theorem rowCasesG1_of_rowCasesG (h : RowCasesG) : RowCasesG1 := by
  intro P v X V r n D l H data k hk fr e he hY
  rcases h data hk fr e he hY with ⟨-, c, g⟩ | hp
  · exact Or.inl ⟨c, fun _ => g⟩
  · exact Or.inr hp

/-- **`RowCasesG1` gives `LeafUnit1T`'s `RowCasesU`**, the carry from `carry01`. -/
theorem rowCasesU_of_rowCasesG1 (h : RowCasesG1) : RowCasesU := by
  intro P v X V r n D l H data k hk fr e he hY
  rcases h data hk fr e he hY with ⟨c, g⟩ | hp
  · refine Or.inl ⟨⟨c, ?_⟩⟩
    rcases carry01 data hk he with h0 | h1
    · exact Or.inl h0
    · exact Or.inr ⟨h1, unit1_of_geo data hk fr c (g h1)⟩
  · exact Or.inr hp

theorem jAlignRows_of_rowCasesG1 (h : RowCasesG1) : JAlignRows :=
  jAlignRows_of_rowCasesU (rowCasesU_of_rowCasesG1 h)

/-- **Named input `RowCasesR`**: every frame off v carries `LeafResetReach`'s `Col33C` (field 4
discharged) and, at `e = 1`, order 1's top at `(α, β)` when `j_A = 0` plus `GeoRest`; or a plan
meeting the rows directly. -/
def RowCasesR : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
  {k : ℕ} (hk : k = k0 v n D) (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
    (∃ c : Col33C fr n D 0, e = 1 →
        (fr.cA.j = 0 → c.i1 = fr.cB.j ∧ c.q1 ≤ c.P1) ∧ GeoRest fr (col33T_of_C data hk fr c)) ∨
      ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)

theorem rowCasesG1_of_rowCasesR (h : RowCasesR) : RowCasesG1 := by
  intro P v X V r n D l H data k hk fr e he hY
  rcases h data hk fr e he hY with ⟨c, g⟩ | hp
  · exact Or.inl ⟨col33T_of_C data hk fr c,
      fun h1 => unit1Geo_of_C data hk fr c (g h1).1 (g h1).2⟩
  · exact Or.inr hp

theorem jAlignRows_of_rowCasesR (h : RowCasesR) : JAlignRows :=
  jAlignRows_of_rowCasesG1 (rowCasesG1_of_rowCasesR h)

theorem movedRows_of_rowCasesR (h : RowCasesR) : MovedRows :=
  movedRows_of_jalign (jAlignRows_of_rowCasesR h)

theorem headWalk_of_rowCasesR (hr : HeadRow) (h : RowCasesR) : HeadWalk :=
  headWalk_of_jalign hr (jAlignRows_of_rowCasesR h)

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.carry01
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.stage_core_of_j0
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.mrun_lag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.mateLag_of_C
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.atZero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.atZero_top
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.twoShort_of_core
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.noRuns_of_sides
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.unit1Geo_of_rest
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.unit1Geo_of_C
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.rowCasesG1_of_rowCasesG
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.rowCasesU_of_rowCasesG1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.jAlignRows_of_rowCasesG1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.rowCasesG1_of_rowCasesR
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.jAlignRows_of_rowCasesR
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.movedRows_of_rowCasesR
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1geo.headWalk_of_rowCasesR
