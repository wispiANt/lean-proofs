-- `LeafStepRows`: one gain per departure on the run with a fixed limit mate
-- and StepRows reduced to the row cases at unit gains.
module

public import Fusible.LeafPlanRowsK

@[expose] public section

/-! **StepRows: the gain per departure.**

`LeafPlanRowsK` left `StepRows` and named its first unproved sub-step: every
one-bit departure of the second run gains at least one place, `gain_i = h(Y_i)+1−c_i ≥ 1`
("the second run with fixed limit mate gains at least one per departure").

* **A zero gain is a successor landing** (`gain_pos_of_not_succ`: "a one-place
  precision gain at a limit means exactly such a successor landing"). The step erases `b_c`
  from `Y_{i+1}` and lands on `Y_i`; (10) already gives `c ≤ h(Y_i)+1`. If `c = h(Y_i)+1`, then
  `Y_{i+1} = Y_i + b_{h(Y_i)+1} = S Y_i`, a successor. So a step whose source is not a
  successor gains at least one place.
* **Larger run** (`gainA_pos`, no hypothesis): the source `Y_{i+1} = (S^{i+1}a+N)/2` has the
  fixed limit mate b (the smaller core), so it is a limit (`S3Link.limit_midpoint`).
* **Smaller run** (`gainS_pos`): the same holds at a one-bit step whose source is not a
  successor; `smaller_not_succ` supplies this when the larger argument is a limit (j_A = 0)
  through the descent of (10) (`S3Link.limit_descent`) and rank addition.
* **The reduction.** `UnitRows` is `GainRows` with the larger run's gains replaced by one per
  step: `gainRows_of_unitRows`, `stepRows_of_unitRows`, `planRowsK_of_unitRows`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk
noncomputable section

/-! ## 1. A zero gain is a successor landing -/

/-- **No zero gain off a successor**. If `Y' = Y + b_c` with Y fusible and
`c ≤ h(Y)+1` (the cut bound from (10)), and `Y'` is not a successor, then `c ≤ h(Y)`: the
step gains at least one place. -/
theorem gain_pos_of_not_succ {Y Y' : ℚ} {c : ℕ} (fY : IsFusible Y) (e : Y' = Y + bit c)
    (hc : c ≤ hmax Y + 1) (ns : ¬ IsSucc Y') : c ≤ hmax Y := by
  by_contra h
  have hc' : c = hmax Y + 1 := by omega
  apply ns
  refine ⟨Y, fY, ?_⟩
  rw [e, hc']
  rfl

/-- One run step: `S^{j+1} x = S^j x + b_{h(x)+j+1}`. -/
theorem sj_step (x : ℚ) (j : ℕ) :
    Splits.sj x (j + 1) = Splits.sj x j + bit (hmax x + j + 1) := by
  unfold Splits.sj
  show x + (2 - 2 / 2 ^ (j + 1)) / 2 ^ (hmax x + 1) =
    x + (2 - 2 / 2 ^ j) / 2 ^ (hmax x + 1) + 1 / 2 ^ (hmax x + j + 1)
  rw [show hmax x + j + 1 = (hmax x + 1) + j by omega, pow_add, pow_succ]
  field_simp
  ring

/-! ## 2. The larger run: one gain per departure, no hypothesis -/

/-- The larger run moves its Y by the cut: `Y_{i+1} = Y_i + b_{c_i}`. -/
theorem yA_step {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (i : ℕ) :
    yA fr (i + 1) = yA fr i + bit (cutA fr i) := by
  unfold yA cutA
  rw [sj_step]
  rw [show hmax fr.cA.core + i + 1 + 1 = (hmax fr.cA.core + i + 1) + 1 by omega,
    Theorem6.bit_succ]
  ring

/-- **The larger run's source is a limit** ("a fixed limit mate gives a limit midpoint"):
for `i ≤ j_A`, `Y_i = (S^i a + N)/2` has the fixed limit mate b. -/
theorem yA_limit {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {i : ℕ} (hi : i ≤ fr.cA.j) :
    Limit (yA fr i) := by
  obtain ⟨F, -, hF⟩ := larger_frames data hk fr
  obtain ⟨Fa, Fb, FN⟩ := hF i hi
  have pr := (F i).proj
  rw [Fa, Fb, FN] at pr
  have fa : IsFusible (Splits.sj fr.cA.core i) := fus_sj fr.cA.limit.1 i
  exact S3Link.limit_midpoint data.ih fa pr (Leaf_rectlag.frame_N_le data fr) fr.cB.limit

/-- **One gain per departure on the larger run**: every larger step i < j_A gains
at least one place, `gainA i ≥ 1`. No hypothesis. -/
theorem gainA_pos {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {i : ℕ} (hi : i < fr.cA.j) :
    1 ≤ gainA fr i := by
  have fY : IsFusible (yA fr i) := (yA_limit data hk fr hi.le).1
  have ns : ¬ IsSucc (yA fr (i + 1)) := (yA_limit data hk fr (by omega)).2.2
  have hc := stepA_cut data hk fr hi.le
  have g := gain_pos_of_not_succ fY (yA_step fr i) hc ns
  unfold gainA
  omega

/-- The larger run's gains sum to at least its length. -/
theorem sumA_ge {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {iA : ℕ} (hiA : iA ≤ fr.cA.j) :
    iA ≤ ∑ i ∈ Finset.range iA, gainA fr i := by
  have h : ∑ _i ∈ Finset.range iA, (1 : ℕ) ≤ ∑ i ∈ Finset.range iA, gainA fr i :=
    Finset.sum_le_sum fun i hi => gainA_pos data hk fr (by rw [Finset.mem_range] at hi; omega)
  simpa using h

/-! ## 3. The smaller run: one gain at a limit landing -/

/-- At a fixed lag the smaller run moves its Y by the cut: `Y_{i+1} = Y_i + b_{c_i}`. -/
theorem yS_step {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) {G : ℕ → VFrame} {i : ℕ}
    (ha : (G (i + 1)).a = (G i).a) (hb : ∀ j, j = i ∨ j = i + 1 →
      (G j).b.val = Splits.sj fr.cB.core j)
    (hs : (G (i + 1)).s = (G i).s) :
    (G (i + 1)).Y = (G i).Y + bit (cutS fr G i) := by
  have e1 := (G (i + 1)).proj.2.2.2.2.1
  have e0 := (G i).proj.2.2.2.2.1
  rw [hb (i + 1) (Or.inr rfl), ha, hs] at e1
  rw [hb i (Or.inl rfl)] at e0
  have st := sj_step fr.cB.core i
  have hY1 : (G (i + 1)).Y = ((G i).a + (G (i + 1)).N) / 2 := by
    unfold VFrame.Y; rw [ha]
  have hY0 : (G i).Y = ((G i).a + (G i).N) / 2 := rfl
  have dN : (G (i + 1)).N - (G i).N = bit (hmax fr.cB.core + i + 1) / 2 ^ (G i).s := by
    have : (G (i + 1)).N - (G i).N =
        (Splits.sj fr.cB.core (i + 1) - Splits.sj fr.cB.core i) / 2 ^ (G i).s := by
      have d : (G (i + 1)).N - (G i).N =
          ((G (i + 1)).N - (G i).a) - ((G i).N - (G i).a) := by ring
      rw [d, e1, e0]; ring
    rw [this, st]; ring
  have bc : bit (cutS fr G i) = bit (hmax fr.cB.core + i + 1) / 2 ^ (G i).s / 2 := by
    unfold cutS
    show (1:ℚ) / 2 ^ (hmax fr.cB.core + i + 1 + (G i).s + 1) =
      1 / 2 ^ (hmax fr.cB.core + i + 1) / 2 ^ (G i).s / 2
    rw [pow_succ, pow_add]
    field_simp
  rw [hY1, hY0, bc]
  linarith

/-- **One gain per departure on the smaller run at a limit landing**: a one-bit
smaller step i whose source `Y_{i+1}` is not a successor gains at least one place. -/
theorem gainS_pos {P v X V : ℚ} {H k n : ℕ} {fr : Frame P v X V H k} (st : PlanSteps fr n)
    {i : ℕ} (hi : i < st.iB) (one : OneS fr st.G i) (ns : ¬ IsSucc (st.G (i + 1)).Y) :
    1 ≤ gainS fr st.G i := by
  have hiB := st.hiB
  have ha : (st.G (i + 1)).a = (st.G i).a := by
    rw [st.hGa (i + 1) (by omega), st.hGa i (by omega)]
  have hb : ∀ j, j = i ∨ j = i + 1 → (st.G j).b.val = Splits.sj fr.cB.core j := by
    rintro j (rfl | rfl)
    · exact st.hGb _ (by omega)
    · exact st.hGb _ (by omega)
  have e := yS_step fr ha hb one.1
  have hc := stepS_cut st hi
  have g := gain_pos_of_not_succ (st.G i).fusY e hc ns
  unfold gainS
  omega

/-- **A limit larger argument gives a limit landing** (descent keeps the limit,
then rank addition): if the virtual frame's larger argument is a limit and its witness is at
most P, its projection is not a successor. Applies to the smaller run when j_A = 0. -/
theorem smaller_not_succ {P : ℚ} (ih : IH P) (f : VFrame) (la : Limit f.a) (NP : f.N ≤ P) :
    ¬ IsSucc f.Y := by
  have lx := S3Link.limit_descent ih la.1 f.proj NP la
  have r := S3Link.midpoint_rank (k := 0) ih la.1 f.proj NP (Limit.hasLeftRank lx) f.b.2.1
  have r1 : HasLeftRank 1 ((f.a + f.N) / 2) := by simpa using r
  exact (S3Core.limit_of_rank_one r1).2.2

/-- The smaller run's gains sum to at least its length when every step is one-bit with a
non-successor source. -/
theorem sumS_ge {P v X V : ℚ} {H k n : ℕ} {fr : Frame P v X V H k} (st : PlanSteps fr n)
    (h : ∀ i < st.iB, OneS fr st.G i ∧ ¬ IsSucc (st.G (i + 1)).Y) :
    st.iB ≤ ∑ i ∈ Finset.range st.iB, gainS fr st.G i := by
  have h' : ∑ _i ∈ Finset.range st.iB, (1 : ℕ) ≤ ∑ i ∈ Finset.range st.iB, gainS fr st.G i :=
    Finset.sum_le_sum fun i hi => by
      rw [Finset.mem_range] at hi
      exact gainS_pos st hi (h i hi).1 (h i hi).2
  simpa using h'

/-! ## 4. The rows at unit gains -/

/-- **Named input `UnitRows`** (less on the larger run): exactly
`GainRows` with the larger run's gains counted as one per step. The precision is
`M + Σ gainS + iA`. -/
def UnitRows : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ (iA iB : ℕ) (R0 : VFrame) (G : ℕ → VFrame),
    iA ≤ fr.cA.j ∧ iB ≤ fr.cB.j ∧ (iA = fr.cA.j ∨ iB = 0) ∧
    R0.a = Splits.sj fr.cA.core iA ∧ R0.b.val = Splits.sj fr.cB.core iB ∧
    R0.Y ≤ v ∧ EnxLimit.Grid R0.Y (M v n) ∧
    (∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage) ∧
    (∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) ∧
    (∀ i < iB, OneS fr G i) ∧ (∀ i < iA, OneA fr i) ∧
    Rows fr n D e (M v n + ∑ i ∈ Finset.range iB, gainS fr G i + iA) ((iB + iA : ℕ) : ℤ)

/-- **`UnitRows` gives `GainRows`**: the larger run gains at least one per step (`sumA_ge`). -/
theorem gainRows_of_unitRows (h : UnitRows) : GainRows := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨iA, iB, R0, G, hiA, hiB, side, R0a, R0b, R0v, R0g, hGa, hGb, oS, oA, rows⟩ :=
    h data hk fr e he hY
  refine ⟨iA, iB, R0, G, hiA, hiB, side, R0a, R0b, R0v, R0g, hGa, hGb, oS, oA, ?_⟩
  have := sumA_ge data hk fr hiA
  exact rows.mono (by omega) le_rfl

theorem stepRows_of_unitRows (h : UnitRows) : StepRows :=
  stepRows_of_gainRows (gainRows_of_unitRows h)

theorem planRowsK_of_unitRows (h : UnitRows) : PlanRowsK :=
  planRowsK_of_gainRows (gainRows_of_unitRows h)

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows.gain_pos_of_not_succ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows.sj_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows.yA_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows.yA_limit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows.gainA_pos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows.sumA_ge
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows.yS_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows.gainS_pos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows.smaller_not_succ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows.sumS_ge
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows.gainRows_of_unitRows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows.stepRows_of_unitRows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_steprows.planRowsK_of_unitRows
