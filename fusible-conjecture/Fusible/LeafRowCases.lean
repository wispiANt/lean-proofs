-- `LeafRowCases`: StepRows with resets, from column data carried on the frame.
module

public import Fusible.LeafStepRows

@[expose] public section

/-! **StepRows from the initial column.**

`LeafStepRows` reduced `StepRows` to `UnitRows`, which keeps the rows themselves as a hypothesis and
forbids resets. This module proves the rows.

* **Resets.** `prec_units`: the final precision is at least `M + iB + iA` when every one-bit
  step gains a place and every reset (a lag increase) carries at least the floor
  it replaces. The larger run's one-bit steps gain with no hypothesis (`gainA_pos`); a smaller
  one-bit step gains when its source is not a successor (`gainS_pos`).
* **The smaller source.** `src_of_limit`: with an empty larger run (α = a a limit) the source
  is never a successor (`smaller_not_succ`, the witness bounded by `N ≤ α+1 ≤ v+1 ≤ P`).
* **The rows are counting** (`rows_count`). With full runs, `K ≥ M + j_A + j_B` and count
  `j_A + j_B`: clocks are at most `k+1 ≤ M` and `M − k ≥ 1`, so the rows at `e ≤ 0` need only the
  entry lag bound `s + m_B ≤ k+1` (the entry lemma). At `e = 1` they need exactly the argument's
  summary of the row cases: both start margins at least one, with one loss of one
  allowed on an eligible core, and the time row at `D > h(v)+n`.
* ** data on the frame** (`Col33`): the stage point as first retained frame, its grid
  visit, the step alternatives with the reset floor, the smaller-source condition, the
  entry lag bound, and the `e = 1` margins. `stepRows_of_rowCases : RowCases → StepRows`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rowcases
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows
noncomputable section

/-! ## 1. Precision with resets -/

/-- A floor that rises by one per position, kept by every step, holds along the run. -/
theorem posPrec_unit {j q L : ℕ} {f : ℕ → ℕ → ℕ} (hq : L ≤ q)
    (hf : ∀ i < j, ∀ p, L + (j - (i + 1)) ≤ p → L + (j - i) ≤ f i p) :
    ∀ i ≤ j, L + (j - i) ≤ posPrec j q f i := by
  have key : ∀ m i, j - i = m → i ≤ j → L + (j - i) ≤ posPrec j q f i := by
    intro m
    induction m with
    | zero =>
      intro i e hi
      rw [posPrec_above (by omega), e]
      omega
    | succ m ih =>
      intro i e hi
      have hij : i < j := by omega
      rw [posPrec_step hij]
      exact hf i hij _ (ih (i + 1) (by omega) (by omega))
  exact fun i hi => key _ i rfl hi

/-- **Precision with resets**. If the start
precision is at least Q, every smaller one-bit step gains a place, every smaller reset carries
at least `Q + (iB − i)` and every larger reset at least `Q + iB + (iA − i)`, then the final
precision is at least `Q + iB + iA`. The larger one-bit steps gain by `gainA_pos`. -/
theorem prec_units {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (st : PlanSteps fr n) {Q : ℕ}
    (hq : Q ≤ st.q1)
    (hS : ∀ i < st.iB, (OneS fr st.G i → 1 ≤ gainS fr st.G i) ∧
      (¬ OneS fr st.G i → Q + (st.iB - i) ≤ st.rS i))
    (hA : ∀ i < st.iA, ¬ OneA fr i → Q + st.iB + (st.iA - i) ≤ st.rA i) :
    Q + st.iB + st.iA ≤ st.prec := by
  have s0 : Q + (st.iB - 0) ≤ st.ps 0 := by
    refine posPrec_unit hq (fun i hi p hp => ?_) 0 (Nat.zero_le _)
    unfold fS
    by_cases h : OneS fr st.G i
    · rw [if_pos h]
      have g := (hS i hi).1 h
      have c := onebit_ge (p := p) (stepS_cut st hi)
      unfold gainS at g
      omega
    · rw [if_neg h]; exact (hS i hi).2 h
  have a0 : (Q + st.iB) + (st.iA - 0) ≤ st.pa 0 := by
    refine posPrec_unit (by omega) (fun i hi p hp => ?_) 0 (Nat.zero_le _)
    have hiA := st.hiA
    unfold fA
    by_cases h : OneA fr i
    · rw [if_pos h]
      have g := gainA_pos data hk fr (i := i) (by omega)
      have c := onebit_ge (p := p) (stepA_cut data hk fr (i := i) (by omega))
      unfold gainA at g
      omega
    · rw [if_neg h]
      have := hA i hi h
      omega
  unfold PlanSteps.prec
  omega

/-! ## 2. The smaller source -/

/-- `S^0 x = x`. -/
theorem sj_zero (x : ℚ) : Splits.sj x 0 = x := by
  unfold Splits.sj; simp

/-- The witness of a virtual frame is at most one above its larger argument. -/
theorem vN_le (f : VFrame) : f.N ≤ f.a + 1 := by
  obtain ⟨⟨lt, -⟩, -, -, bx, hN, -⟩ := f.proj
  have p1 : (1:ℚ) ≤ 2 ^ f.s := one_le_pow₀ (by norm_num)
  have nn : (0:ℚ) ≤ f.b.val + 1 - T^[f.s] f.a := by linarith
  have q : (f.b.val + 1 - T^[f.s] f.a) / 2 ^ f.s ≤ f.b.val + 1 - T^[f.s] f.a :=
    div_le_self nn p1
  linarith

/-- **No successor source with an empty larger run**: if `j_A = 0`,
the mate α = a is a limit, and any virtual frame over α has a non-successor projection. -/
theorem src_of_limit {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) (h0 : fr.cA.j = 0) (f : VFrame) (ha : f.a = fr.cA.stage) :
    ¬ IsSucc f.Y := by
  have la : Limit f.a := by
    rw [ha, ← fr.cA.run, h0, sj_zero]; exact fr.cA.limit
  have NP : f.N ≤ P := by
    have h1 := vN_le f
    rw [ha] at h1
    linarith [fr.cA.stage_le, data.cut]
  exact smaller_not_succ data.ih f la NP

/-! ## 3. The rows by counting -/

theorem clock_le (k p i : ℕ) : S3Core.clock k p i ≤ k + 1 := by
  unfold S3Core.clock; split <;> omega

/-- **The `e = 1` margins** (summarised, time rows):
both start margins `M + j − m` are at least one, except one loss of one on an eligible core;
and at `D > h(v)+n` (so `k = M − 1`) at least one place is gained beyond `M − k`. -/
def Unit1 {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (n D : ℕ) : Prop :=
  ((S3Core.clock k fr.cA.p fr.cA.i + 1 ≤ M v n + fr.cA.j ∧
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ M v n + fr.cB.j) ∨
    (fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ M v n + fr.cB.j ∧
      S3Core.Eligible fr.cA.core) ∨
    (S3Core.clock k fr.cA.p fr.cA.i + 1 ≤ M v n + fr.cA.j ∧ S3Core.Eligible fr.cB.core)) ∧
  (hmax v + n < D → k + 2 ≤ M v n + fr.cA.j + fr.cB.j)

/-- **Both runs nonempty give the `e = 1` margins** ("below the run end neither
bound loses a unit"): each start margin gains its own run, and the time row gains both. -/
theorem unit1_of_runs {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) {n D : ℕ}
    (hk : k = k0 v n D) (lag : fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1)
    (ja : 0 < fr.cA.j) (jb : 0 < fr.cB.j) : Unit1 fr n D := by
  have cA := clock_le k fr.cA.p fr.cA.i
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  exact ⟨Or.inl ⟨by omega, by omega⟩, fun _ => by omega⟩

/-- **The rows are counting** (at full runs). At precision `K ≥ M + j_A + j_B` and
count at least `j_A + j_B`, the rows hold for `e ≤ 0` given the entry lag bound
`s + m_B ≤ k+1`, and for `e = 1` given `Unit1`. -/
theorem rows_count {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) {n D : ℕ} {e : ℤ} {K : ℕ}
    {d0 : ℤ} (hk : k = k0 v n D) (hK : M v n + fr.cA.j + fr.cB.j ≤ K)
    (hd : ((fr.cA.j + fr.cB.j : ℕ) : ℤ) ≤ d0)
    (lag : fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1)
    (he : e ≤ 0 ∨ (e = 1 ∧ Unit1 fr n D)) : Rows fr n D e K d0 := by
  have cA := clock_le k fr.cA.p fr.cA.i
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  have kD : hmax v + n < D → k + 1 = M v n := by
    intro h; rw [hk]; unfold k0 M; omega
  push_cast at hd
  unfold Rows
  rcases he with he | ⟨rfl, u⟩
  · refine ⟨Or.inl ⟨by omega, by omega⟩, fun _ => by omega, fun _ => ⟨fun _ => by omega, ?_⟩⟩
    intro h; omega
  · unfold Unit1 at u
    obtain ⟨mg, tm⟩ := u
    refine ⟨?_, fun _ => by omega, fun h => ⟨fun h1 => by omega, fun _ => ?_⟩⟩
    · rcases mg with ⟨m1, m2⟩ | ⟨m2, el⟩ | ⟨m1, el⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, el⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, el⟩)
    · have := tm h; have := kD h; omega

/-! ## 4. data on the frame, and StepRows -/

/-- **The initial-column data of a frame**. Full runs: the first
retained frame is the stage point `R0 = (α, β)`, entered by grid visit from v. Each
smaller step is one-bit with a non-successor source (`src_of_limit` fills it at
`j_A = 0`) or a reset at the precision floor; each larger step is one-bit (gains by
`gainA_pos`) or a reset at its floor. `lag` is the entry lemma's bound `s_0 ≤ k+1−m_B` read at the frame
(fixed lag). `eCase` is the carry range with the `e = 1` margins. -/
structure Col33 {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (n D : ℕ) (e : ℤ) where
  R0 : VFrame
  R0a : R0.a = Splits.sj fr.cA.core fr.cA.j
  R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j
  R0v : R0.Y ≤ v
  R0g : EnxLimit.Grid R0.Y (M v n)
  G : ℕ → VFrame
  hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage
  hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i
  rS : ℕ → ℕ
  rA : ℕ → ℕ
  sStep : ∀ i < fr.cB.j, (OneS fr G i → ¬ IsSucc (G (i + 1)).Y) ∧
    (¬ OneS fr G i → (∃ c, Reach v n (G i).Y (rS i) c) ∧ M v n + (fr.cB.j - i) ≤ rS i)
  aStep : ∀ i < fr.cA.j, ¬ OneA fr i →
    (∃ c, Reach v n (yA fr i) (rA i) c) ∧ M v n + fr.cB.j + (fr.cA.j - i) ≤ rA i
  lag : fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1
  eCase : e ≤ 0 ∨ (e = 1 ∧ ((0 < fr.cA.j ∧ 0 < fr.cB.j) ∨ Unit1 fr n D))

/-- **Named input `RowCases`**: every frame off v carries its initial-column data
`Col33` (full runs, fixed final lag), or else, for the frames outside it (steps above v ignored;
a lag increase), a plan meeting the rows directly. -/
def RowCases : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
    Nonempty (Col33 fr n D e) ∨
      ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)

/-- The plan of a frame's column data: entry by grid visit at R0, full runs. -/
def Col33.steps {P v X V : ℚ} {H k n D : ℕ} {e : ℤ} {fr : Frame P v X V H k}
    (c : Col33 fr n D e) : PlanSteps fr n :=
  have ge := grid_entry (v := v) (n := n) c.R0
  { x := c.R0.Y, g := M v n, E := c.R0, p0 := M v n, d0 := 0, fx := ge.1, x1 := ge.2.1,
    xv := c.R0v, gx := c.R0g, gM := le_rfl, chain := ge.2.2.1, iA := fr.cA.j, iB := fr.cB.j,
    hiA := le_rfl, hiB := le_rfl, side := Or.inl rfl, R0 := c.R0, R0a := c.R0a, R0b := c.R0b,
    q1 := M v n, c1 := 0, lower := ge.2.2.2, G := c.G, hGa := c.hGa, hGb := c.hGb,
    rS := c.rS, rA := c.rA,
    sAlt := fun i hi => by
      classical
      by_cases h : OneS fr c.G i
      · exact Or.inl h
      · exact Or.inr ((c.sStep i hi).2 h).1,
    aAlt := fun i hi => by
      classical
      by_cases h : OneA fr i
      · exact Or.inl h
      · exact Or.inr (c.aStep i hi h).1 }

/-- **The column data meets the rows**: the plan `c.steps` has precision at least
`M + j_B + j_A` (`prec_units`, `gainS_pos`) and the rows follow by counting (`rows_count`). -/
theorem col33_rows {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (c : Col33 fr n D e) :
    Rows fr n D e c.steps.prec ((c.steps.c1 + c.steps.iB + c.steps.iA : ℕ) : ℤ) := by
  have pr : M v n + c.steps.iB + c.steps.iA ≤ c.steps.prec := by
    refine prec_units data hk fr c.steps le_rfl (fun i hi => ⟨fun one => ?_, fun h => ?_⟩)
      (fun i hi h => (c.aStep i hi h).2)
    · exact gainS_pos c.steps hi one ((c.sStep i hi).1 one)
    · exact ((c.sStep i hi).2 h).2
  have e1 : c.steps.iB = fr.cB.j := rfl
  have e2 : c.steps.iA = fr.cA.j := rfl
  have e3 : c.steps.c1 = 0 := rfl
  have ec : e ≤ 0 ∨ (e = 1 ∧ Unit1 fr n D) := by
    rcases c.eCase with h | ⟨h1, ⟨ja, jb⟩ | u⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, unit1_of_runs fr hk c.lag ja jb⟩
    · exact Or.inr ⟨h1, u⟩
  exact rows_count fr hk (by omega) (by push_cast; omega) c.lag ec

/-- **`RowCases` gives `StepRows`.** -/
theorem stepRows_of_rowCases (h : RowCases) : StepRows := by
  intro P v X V r n D l H data k hk fr e he hY
  rcases h data hk fr e he hY with hc | other
  · obtain ⟨c⟩ := hc
    exact ⟨c.steps, col33_rows data hk fr c⟩
  · exact other

/-- **`RowCases` gives `PlanRowsK`.** -/
theorem planRowsK_of_rowCases (h : RowCases) : PlanRowsK :=
  planRowsK_of_stepRows (stepRows_of_rowCases h)

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rowcases

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rowcases.posPrec_unit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rowcases.prec_units
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rowcases.sj_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rowcases.vN_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rowcases.src_of_limit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rowcases.clock_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rowcases.unit1_of_runs
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rowcases.rows_count
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rowcases.col33_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rowcases.stepRows_of_rowCases
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rowcases.planRowsK_of_rowCases
