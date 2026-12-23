module

public import YS.Grid
public import YS.Certificate
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Basic

@[expose] public section

/-! # General random laws and finite random laws

The constant `c*` is defined by arbitrary random laws. Rounding down to a grid and a convexity
argument show that finite mixtures of finitely supported laws give the same infimum. -/

namespace YusterSharp

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

lemma measurableSet_low (e : ℝ) : MeasurableSet {z : ℝ × ℝ | z.2 - z.1 ≤ e} :=
  measurableSet_le (measurable_snd.sub measurable_fst) measurable_const

/-- A finite random law is a random law. -/
theorem AdmFin.admissible {c : ℝ} (h : AdmFin c) : Admissible c := by
  obtain ⟨I, S, _, _, q, p, φ, hq0, hq1, hp0, hp1, hφ, h⟩ := h
  let mI : MeasurableSpace I := ⊤
  let P : Measure I := ∑ i, ENNReal.ofReal (q i) • Measure.dirac i
  let κ : Kernel I ℝ := ⟨fun i => ∑ s, ENNReal.ofReal (p i s) • Measure.dirac (φ s),
    measurable_from_top⟩
  have hκ : ∀ i, κ i = ∑ s, ENNReal.ofReal (p i s) • Measure.dirac (φ s) := fun _ => rfl
  have hκl : ∀ i (f : ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ x, f x ∂(κ i) = ∑ s, ENNReal.ofReal (p i s) * f (φ s) := by
    intro i f hf
    rw [hκ, lintegral_finsetSum_measure]
    exact sum_congr rfl fun s _ => by rw [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]
  have hP : ∀ f : I → ℝ≥0∞, ∫⁻ i, f i ∂P = ∑ i, ENNReal.ofReal (q i) * f i := by
    intro f
    rw [lintegral_finsetSum_measure]
    exact sum_congr rfl fun s _ => by
      rw [lintegral_smul_measure, lintegral_dirac' _ measurable_from_top, smul_eq_mul]
  have hκa : ∀ i (A : Set ℝ), MeasurableSet A →
      κ i A = ∑ s, ENNReal.ofReal (p i s) * A.indicator 1 (φ s) := by
    intro i A hA
    rw [← lintegral_indicator_one hA, hκl i _ (measurable_one.indicator hA)]
  have hκp : ∀ i, IsProbabilityMeasure (κ i) := fun i => ⟨by
    rw [hκa i _ .univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => hp0 i s, hp1, ENNReal.ofReal_one]⟩
  refine ⟨I, mI, P, ⟨?_⟩, κ, ⟨hκp⟩, fun i => ?_, fun e he => ?_⟩
  · have := hP fun _ => 1
    rw [lintegral_one] at this
    rw [this]
    simp only [mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => hq0 s, hq1, ENNReal.ofReal_one]
  · rw [hκa i _ measurableSet_Ico]
    simp only [Set.indicator_of_mem (hφ _), Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => hp0 i s, hp1, ENNReal.ofReal_one]
  · have h1 : ∀ i, ((κ i).prod (κ i)) {z | z.2 - z.1 ≤ e} = ENNReal.ofReal (lowProb φ (p i) e) := by
      intro i
      have := hκp i
      rw [Measure.prod_apply (measurableSet_low e),
        hκl i _ (measurable_measure_prodMk_left (measurableSet_low e)), lowProb,
        ENNReal.ofReal_sum_of_nonneg fun s _ => sum_nonneg fun t _ =>
          mul_nonneg (mul_nonneg (hp0 _ _) (hp0 _ _)) (by split_ifs <;> norm_num)]
      refine sum_congr rfl fun s _ => ?_
      rw [hκa i _ (measurable_prodMk_left (measurableSet_low e)),
        ENNReal.ofReal_sum_of_nonneg fun t _ =>
          mul_nonneg (mul_nonneg (hp0 _ _) (hp0 _ _)) (by split_ifs <;> norm_num), mul_sum]
      refine sum_congr rfl fun t _ => ?_
      have h3 : (Prod.mk (φ s) ⁻¹' {z : ℝ × ℝ | z.2 - z.1 ≤ e}).indicator (1 : ℝ → ℝ≥0∞) (φ t) =
          if φ t - φ s ≤ e then 1 else 0 := by
        simp only [Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq, Pi.one_apply]
      rw [h3]
      by_cases h2 : φ t - φ s ≤ e
      · simp only [h2, ite_true, mul_one, ENNReal.ofReal_mul (hp0 i s)]
      · simp only [h2, ite_false, mul_zero, ENNReal.ofReal_zero]
    rw [hP]
    simp only [h1]
    rw [sum_congr rfl fun i _ => (ENNReal.ofReal_mul (hq0 i)).symm,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hq0 i) (lowProb_nonneg φ (hp0 i) e)]
    exact ENNReal.ofReal_le_ofReal (h e he)

section
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (κ : Kernel Ω ℝ) [IsMarkovKernel κ]

/-- Points that round down to `s / r`. -/
def cell (r s : ℕ) : Set ℝ := {x | ⌊r * x⌋₊ = s}

lemma measurableSet_cell (r s : ℕ) : MeasurableSet (cell r s) :=
  (Nat.measurable_floor.comp (measurable_id.const_mul (r : ℝ))) (measurableSet_singleton s)

/-- The rounded law. -/
noncomputable def cellProb (r : ℕ) (ω : Ω) (s : Fin (r + 1)) : ℝ := (κ ω (cell r s)).toReal

omit [IsMarkovKernel κ] in
lemma cellProb_nonneg (r : ℕ) (ω : Ω) (s : Fin (r + 1)) : 0 ≤ cellProb κ r ω s :=
  ENNReal.toReal_nonneg

omit [IsMarkovKernel κ] in
lemma measurable_cellProb (r : ℕ) (s : Fin (r + 1)) : Measurable fun ω => cellProb κ r ω s :=
  (κ.measurable_coe (measurableSet_cell r s)).ennreal_toReal

omit [IsMarkovKernel κ] in
lemma measurable_up (r t : ℕ) : Measurable fun ω => up r (cellProb κ r ω) t := by
  unfold up
  exact Finset.measurable_fun_sum _ fun s _ => Finset.measurable_fun_sum _ fun s' _ =>
    ((measurable_cellProb κ r s).mul (measurable_cellProb κ r s')).mul measurable_const

variable (hκ : ∀ ω, κ ω (Set.Ico 0 1) = 1)
include hκ

lemma cellProb_sum {r : ℕ} (hr : 0 < r) (ω : Ω) : ∑ s, cellProb κ r ω s = 1 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : κ ω (⋃ s : Fin (r + 1), cell r s) = 1 := by
    refine le_antisymm prob_le_one ((hκ ω).symm.le.trans (measure_mono fun x hx => ?_))
    have : ⌊r * x⌋₊ < r + 1 := by
      rw [Nat.lt_succ_iff]
      refine Nat.floor_le_of_le ?_
      nlinarith [hx.2]
    exact Set.mem_iUnion.2 ⟨⟨_, this⟩, rfl⟩
  rw [measure_iUnion (fun s t hst => Set.disjoint_left.2 fun x hx hx' =>
    hst (Fin.ext (hx.symm.trans hx'))) fun s => measurableSet_cell r s, tsum_fintype] at h1
  simp only [cellProb]
  rw [← ENNReal.toReal_sum fun s _ => measure_ne_top _ _, h1, ENNReal.toReal_one]

lemma square_eq_one (ω : Ω) : ((κ ω).prod (κ ω)) (Set.Ico 0 1 ×ˢ Set.Ico 0 1) = 1 := by
  rw [Measure.prod_prod, hκ, one_mul]

/-- Rounding down keeps large differences. -/
lemma one_le_low_add_up {r : ℕ} (hr : 0 < r) (ω : Ω) (t : ℕ) :
    1 ≤ ((κ ω).prod (κ ω)) {z | z.2 - z.1 ≤ (t : ℝ) / r - 1} +
      ENNReal.ofReal (up r (cellProb κ r ω) t) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  let J : Finset (Fin (r + 1) × Fin (r + 1)) := univ.filter fun z => z.1.1 + t ≤ z.2.1 + r
  have h1 : (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) ⊆ {z | z.2 - z.1 ≤ (t : ℝ) / r - 1} ∪
      ⋃ z ∈ J, cell r z.1.1 ×ˢ cell r z.2.1 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases h : y - x ≤ (t : ℝ) / r - 1
    · exact Or.inl h
    right
    have hb : ∀ x : ℝ, x ∈ Set.Ico (0 : ℝ) 1 → ⌊r * x⌋₊ < r + 1 := fun x hx => by
      rw [Nat.lt_succ_iff]
      refine Nat.floor_le_of_le ?_
      nlinarith [hx.2]
    have hx0 : 0 ≤ r * x := mul_nonneg hr0.le hx.1
    refine Set.mem_biUnion (x := ((⟨⌊r * x⌋₊, hb x hx⟩ : Fin (r + 1)),
      (⟨⌊r * y⌋₊, hb y hy⟩ : Fin (r + 1)))) (mem_filter.2 ⟨mem_univ _, ?_⟩)
      ⟨rfl, rfl⟩
    simp only
    rw [← Nat.floor_add_natCast hx0, ← Nat.floor_add_natCast (mul_nonneg hr0.le hy.1)]
    refine Nat.floor_le_floor ?_
    rw [not_le, sub_lt_iff_lt_add, div_lt_iff₀ hr0] at h
    linarith
  calc 1 = ((κ ω).prod (κ ω)) (Set.Ico 0 1 ×ˢ Set.Ico 0 1) := (square_eq_one κ hκ ω).symm
    _ ≤ _ := measure_mono h1
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := by
      gcongr
      refine (measure_biUnion_finset_le _ _).trans_eq ?_
      rw [up, ← Fintype.sum_prod_type' (f := fun s s' : Fin (r + 1) =>
        cellProb κ r ω s * cellProb κ r ω s' * if s.1 + t ≤ s'.1 + r then 1 else 0),
        ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (mul_nonneg (cellProb_nonneg _ _ _ _)
          (cellProb_nonneg _ _ _ _)) (by split_ifs <;> norm_num), sum_filter]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : z.1.1 + t ≤ z.2.1 + r
      · simp only [hz, ite_true, mul_one]
        rw [Measure.prod_prod, ENNReal.ofReal_mul (cellProb_nonneg _ _ _ _), cellProb, cellProb,
          ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
      · simp [hz]

end

/-- An admissible constant is at least `1/2`. -/
lemma Admissible.half_le {c : ℝ} (h : Admissible c) : 1 / 2 ≤ c := by
  obtain ⟨Ω, _, P, _, κ, _, hκ, h⟩ := h
  have h1 := h 1 (by norm_num)
  have h2 : ∀ ω, 1 ≤ ((κ ω).prod (κ ω)) {z | z.2 - z.1 ≤ 1} := fun ω => by
    rw [← square_eq_one κ hκ ω]
    exact measure_mono fun z hz => by
      have := hz.1.1; have := hz.2.2
      simp only [Set.mem_ofPred_eq]; linarith
  have h3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (c * (1 + 1)) := by
    refine le_trans ?_ h1
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂P := by simp
      _ ≤ _ := lintegral_mono h2
  have := ENNReal.one_le_ofReal.1 h3
  linarith

theorem Admissible.admGrid {c c' : ℝ} (h : Admissible c) (hcc : c < c') {r : ℕ} (hr : 0 < r) :
    AdmGrid r c' := by
  have hc := h.half_le
  obtain ⟨Ω, _, P, _, κ, _, hκ, h⟩ := h
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hmem : ∀ ω, cellProb κ r ω ∈ simplex r := fun ω =>
    ⟨cellProb_nonneg κ r ω, cellProb_sum κ hκ hr ω⟩
  have hint : ∀ t, Integrable (fun ω => up r (cellProb κ r ω) t) P := fun t =>
    Integrable.of_bound (measurable_up κ r t).aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (up_nonneg (hmem ω).1 t)]
      exact up_le_one (hmem ω).1 (hmem ω).2 t)
  have hint' : Integrable (fun ω => gridVec r (cellProb κ r ω)) P :=
    Integrable.of_eval fun t => hint _
  have hy := (convex_hull r).integral_mem isClosed_closure
    (.of_forall fun ω => gridVec_mem (hmem ω)) hint'
  refine admGrid_of_mem hr hcc hy fun t => ?_
  rw [eval_integral fun t => hint'.eval t]
  have he : (-1 : ℝ) ≤ ((t.1 + 1 : ℕ) : ℝ) / r - 1 := by
    have : (0 : ℝ) ≤ ((t.1 + 1 : ℕ) : ℝ) / r := by positivity
    linarith
  have h1 := h _ he
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (c * (1 + (((t.1 + 1 : ℕ) : ℝ) / r - 1))) +
      ENNReal.ofReal (∫ ω, up r (cellProb κ r ω) (t.1 + 1) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint _) (.of_forall fun ω => up_nonneg (hmem ω).1 _)]
    refine le_trans ?_ (add_le_add_left h1 _)
    rw [← lintegral_add_right _ (measurable_up κ r _).ennreal_ofReal]
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂P := by simp
      _ ≤ _ := lintegral_mono fun ω => one_le_low_add_up κ hκ hr ω _
  have h3 : 0 ≤ ∫ ω, up r (cellProb κ r ω) (t.1 + 1) ∂P :=
    integral_nonneg fun ω => up_nonneg (hmem ω).1 _
  rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) (by linarith)) h3, ENNReal.one_le_ofReal] at h2
  simp only [gridVec]
  linarith

lemma AdmFin.mono {c c' : ℝ} (h : AdmFin c) (hcc : c ≤ c') : AdmFin c' := by
  obtain ⟨I, S, _, _, q, p, φ, hq0, hq1, hp0, hp1, hφ, h⟩ := h
  exact ⟨I, S, _, _, q, p, φ, hq0, hq1, hp0, hp1, hφ, fun e he =>
    (h e he).trans (mul_le_mul_of_nonneg_right hcc (by linarith))⟩

lemma bddBelow_admissible : BddBelow {c | Admissible c} := ⟨1 / 2, fun _ h => h.half_le⟩

lemma nonempty_admissible : {c | Admissible c}.Nonempty := ⟨_, admFin_545.admissible⟩

lemma AdmFin.cStar_le {c : ℝ} (h : AdmFin c) : cStar ≤ c := csInf_le bddBelow_admissible h.admissible

/-- **Upper bound for `c*`.** -/
theorem cStar_le_545 : cStar ≤ 0.545 := admFin_545.cStar_le

lemma half_le_cStar : 1 / 2 ≤ cStar :=
  le_csInf nonempty_admissible fun _ h => h.half_le

/-- Every constant above `c*` is admissible for a finite random law. -/
theorem admFin_of_lt {c : ℝ} (h : cStar < c) : AdmFin c := by
  obtain ⟨a, ha, hac⟩ := exists_lt_of_csInf_lt nonempty_admissible h
  have h1 : a < (a + c) / 2 := by linarith
  obtain ⟨b, hb, h2⟩ := admFin_of_grid (c := (a + c) / 2) (c' := c)
    (by linarith [Admissible.half_le ha]) (by linarith) fun r hr => Admissible.admGrid ha h1 hr
  exact h2.mono hb

/-- Below `c*` the grid game is infeasible on some grid. -/
theorem exists_not_admGrid {c : ℝ} (hc : 1 / 2 ≤ c) (h : c < cStar) :
    ∃ r, 0 < r ∧ ¬ AdmGrid r c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb, h2⟩ := admFin_of_grid (c' := (c + cStar) / 2) hc (by linarith) hcon
  linarith [h2.cStar_le]

end YusterSharp
