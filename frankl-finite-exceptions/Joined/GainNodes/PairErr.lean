module

public import Joined.GainNodes.PairLimit
public import Joined.GainNodes.PairStep
public import Joined.GainNodes.Tools
public import Joined.WindowHomogeneous.LeafMean

@[expose] public section

/-! The gain and the error at a pair of single rows along a sequence. -/

open MeasureTheory WindowMerge Window Window.Location Set Filter Topology WindowHomogeneous
open WindowPair (trialSum trialU leafLaw leafGain PairWindow)
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace GainNodes
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton WindowPair.finsetMeasurable
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {s : HomogeneousSequence} {ε R η δ : ℝ} {B i : ℕ}

theorem leaf_rowTest (h : Good s i) (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ 1) :
    RowTest (s.coeff i) (leafRow s η δ i) := by
  have T := leafRow_test h hη hηδ hδ
  refine ⟨fun U => ⟨T.low U,T.high U⟩,fun θ U x y hx hy hxy hU => hU.trans ?_⟩
  by_cases hc : U.card = s.d i
  · exact leafRow_shift h U hc x hx y hy hxy
  · have hc' : (insert y (U.erase x)).card ≠ s.d i := by
      rw [Finset.card_insert_of_notMem fun h => hy (Finset.mem_of_mem_erase h),
        Finset.card_erase_of_mem hx]
      have := Finset.card_pos.mpr ⟨x,hx⟩; omega
    unfold leafRow
    rw [ite_eq_right hc,ite_eq_right hc']
    haveI : NeZero U.card := ⟨(Finset.card_pos.mpr ⟨x,hx⟩).ne'⟩
    exact threshold_shift (d := U.card) (s.coeff i) U rfl x hx y hy hxy

/-- The conditions at an index under which the two experiments are compared. -/
def PairOK (s : HomogeneousSequence) (R : ℝ) (i : ℕ) : Prop :=
  IsProbabilityMeasure (leafLaw s i) ∧
  PairWindow (s.d i) (s.N i-3*s.d i) (s.N i) (s.coeff i) 10 (s.tau i) (rowRate (s.d i))
    (winR 36 (s.tau i)) (⌈2*winR 36 (s.tau i)⌉₊:ℝ) ∧
  80*s.tau i*(⌈2*winR 36 (s.tau i)⌉₊:ℝ) ≤ 1 ∧
  (⌈2*winR 36 (s.tau i)⌉₊:ℝ) ≤ 2*clip s R i ∧ winR 36 (s.tau i) < clip s R i

theorem eventually_ok (hs : s.Valid ε) (hR : 96 ≤ R) : ∀ᶠ i in atTop, PairOK s R i := by
  filter_upwards [WindowPair.eventually_rows hs one_pos le_rfl le_rfl,WindowPair.pair_law s ε hs,
    eventually_scores hs,(tau_within hs).eventually
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1/10^32 by positivity))] with i h₁ h₂ hi hτ
  haveI : NeZero (s.d i) := ⟨by have := hi.1.d_pos; omega⟩
  have w := (WindowPair.small_window hτ.1 hτ.2.le).1
  have hL : 1 ≤ Real.sqrt (Real.log (1/s.tau i)) := by
    rw [Real.one_le_sqrt,Real.le_log_iff_exp_le (one_div_pos.mpr hτ.1),le_div_iff₀ hτ.1]
    have h₃ := Real.exp_one_lt_d9
    have h₄ : s.tau i ≤ 1/3 := hτ.2.le.trans (by norm_num)
    nlinarith [hτ.1]
  have hc : (⌈2*winR 36 (s.tau i)⌉₊:ℝ) ≤ 2*winR 36 (s.tau i)+1 :=
    (Nat.ceil_lt_add_one (by unfold winR; positivity)).le
  have hw : winR 36 (s.tau i) = 36*Real.sqrt (Real.log (1/s.tau i)) := rfl
  have hw' : clip s R i = R*Real.sqrt (Real.log (1/s.tau i)) := rfl
  have h₅ : 96*Real.sqrt (Real.log (1/s.tau i)) ≤ clip s R i := by rw [hw']; gcongr
  refine ⟨h₂,h₁.1.win,?_,by linarith,by linarith⟩
  norm_num at w
  linarith

/-- The gain at a pair of single rows. -/
def pairGain (s : HomogeneousSequence) (R η δ : ℝ) (i : ℕ) (z : ℝ) : ℝ :=
  open Classical in
  if h : PairOK s R i then
    haveI := h.1
    onClip (2*winR 36 (s.tau i)) (fineGain (trialSum (winR 36 (s.tau i)) (leafRow s η δ i))
      (trialU (winR 36 (s.tau i))) (leafLaw s i)) z
  else 0

theorem pairGain_ok (h : PairOK s R i) [IsProbabilityMeasure (leafLaw s i)] :
    pairGain s R η δ i = onClip (2*winR 36 (s.tau i)) (fineGain (trialSum (winR 36 (s.tau i))
      (leafRow s η δ i)) (trialU (winR 36 (s.tau i))) (leafLaw s i)) := by
  funext z; exact dif_pos h

theorem pairGain_not (h : ¬PairOK s R i) : pairGain s R η δ i = fun _ => 0 := by
  funext z; exact dif_neg h

theorem pairGain_nonneg (i : ℕ) (z : ℝ) : 0 ≤ pairGain s R η δ i z := by
  by_cases h : PairOK s R i
  · haveI := h.1
    rw [pairGain_ok h]; exact onClip_nonneg (fun z _ => fineGain_nonneg z) z
  · rw [pairGain_not h]

theorem pairGain_measurable (i : ℕ) : Measurable (pairGain s R η δ i) := by
  by_cases h : PairOK s R i
  · haveI := h.1
    rw [pairGain_ok h]
    exact (fineGain_measurable WindowPair.trialU_measurable).indicator measurableSet_Icc
  · rw [pairGain_not h]; exact measurable_const

theorem pairGain_integrable {p : ℝ} (hp : 0 ≤ p) (i : ℕ) :
    Integrable fun z => (1+|z|^p)*pairGain s R η δ i z := by
  by_cases h : PairOK s R i
  · haveI := h.1
    rw [pairGain_ok h,onClip_weight,integrable_indicator_iff measurableSet_Icc]
    refine Integrable.mul_bdd (c := 1) ((weight_continuous hp).integrableOn_Icc)
      (fineGain_measurable WindowPair.trialU_measurable).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (fineGain_nonneg z)]; exact fineGain_le_one z
  · rw [pairGain_not h]; simp

theorem leafGain_eq (h : PairOK s R i) [IsProbabilityMeasure (leafLaw s i)] :
    WindowPair.trialGain (trialSum (winR 36 (s.tau i)) (leafRow s η δ i))
      (trialU (winR 36 (s.tau i))) (leafLaw s i) = leafGain s η δ i := by
  classical
  have e : leafGain s η δ i = if _ : IsProbabilityMeasure (leafLaw s i) then
    WindowPair.trialGain (trialSum (winR 36 (s.tau i)) (leafRow s η δ i))
      (trialU (winR 36 (s.tau i))) (leafLaw s i) else 0 := by unfold leafGain; congr
  rw [e,dif_pos h.1]

/-- **The integral of the gain is `𝖦`.** -/
theorem pairGain_integral (h : PairOK s R i) {x : ℝ} (hx : 2*winR 36 (s.tau i) ≤ x) :
    ∫ z in Icc (-x) x, pairGain s R η δ i z = leafGain s η δ i := by
  haveI := h.1
  have hR := h.2.1.R0
  rw [pairGain_ok h]
  unfold onClip
  rw [setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr (Icc_subset_Icc (by linarith) hx),
    fineGain_integral (WindowPair.trialSum_measurable hR) WindowPair.trialU_measurable
      (WindowPair.trialSum_le hR),leafGain_eq h]

/-- **The cost of the gain at a pair tends to 0.** -/
theorem pairGain_cost (hs : s.Valid ε) (hR : 96 ≤ R) (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ 1)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 3) :
    Tendsto (fun i => ∫ z, (1+|z|^p)*pairGain s R η δ i z) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le
    (integral_nonneg fun z => mul_nonneg (weight_nonneg p z) (pairGain_nonneg i z)),fun ω hω => ?_⟩
  have h₁ : Tendsto (fun D : ℝ => 4*sumK*(D^(p-3)/(3-p))) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (show 0 < 3-p by linarith)
    rw [show -(3-p) = p-3 by ring] at h
    simpa using (h.div_const (3-p)).const_mul (4*sumK)
  obtain ⟨D,hD,hD'⟩ := ((eventually_ge_atTop 1).and
    (h₁.eventually (gt_mem_nhds (half_pos hω)))).exists
  have h₂ := (leafGain_tendsto hs hη hηδ hδ).const_mul (1+D^p)
  rw [mul_zero] at h₂
  filter_upwards [eventually_ok hs hR,h₂.eventually (gt_mem_nhds (half_pos hω)),
    WindowPair.eventually_rows hs hη hηδ hδ,eventually_scores hs] with i h h₃ h₄ hi
  haveI : NeZero (s.d i) := ⟨by have := hi.1.d_pos; omega⟩
  haveI := h.1
  rw [pairGain_ok h,onClip_integral]
  have h₅ := gain_cost (P := leafLaw s i) (u := trialU (winR 36 (s.tau i))) (WindowPair.trialSum_measurable h.2.1.R0)
    WindowPair.trialU_measurable (WindowPair.trialSum_le h.2.1.R0) sumK_nonneg
    (sum_fourth h₄.1) hp hp' hD
  rw [leafGain_eq h] at h₅
  linarith

end
end GainNodes
