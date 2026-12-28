module

import all Mathlib.Basic.Real.Basic
public import Joined.Recover.BoundedWidthLower
public import Joined.Recover.BoundedWidthPricing

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Diffuse
open scoped Topology NNReal

namespace Window.Recover

def SectionSpec.subseq {s : Sequence} (σ : SectionSpec s) (f : ℕ → ℕ) : SectionSpec (s.subseq f) :=
  ⟨σ.B ∘ f,σ.S ∘ f,σ.L₀ ∘ f,σ.C₀,σ.C₀_pos⟩

theorem SectionSpec.scale_subseq {s : Sequence} {σ : SectionSpec s} (h : σ.scale)
    {f : ℕ → ℕ} (hf : StrictMono f) : (σ.subseq f).scale := by
  exact ⟨h.1.comp hf.tendsto_atTop,fun i => h.2.1 (f i),h.2.2.1.comp hf.tendsto_atTop,
    h.2.2.2.1.comp hf.tendsto_atTop,h.2.2.2.2.comp hf.tendsto_atTop⟩

def SectionPricing.subseq {s : Sequence} {σ : SectionSpec s} (P : SectionPricing s σ)
    (f : ℕ → ℕ) : SectionPricing (s.subseq f) (σ.subseq f) :=
  ⟨fun i => P.pl (f i),fun i => P.pr (f i),fun i => P.v (f i),
    fun i => P.pl_nonneg (f i),fun i => P.pr_nonneg (f i),fun i => P.total (f i)⟩

theorem bounded_width_star_limit (s : Sequence) (hs : s.Base) {lam₀ : ℝ}
    (hCase : CaseS s lam₀) :
    Tendsto (fun i => sliceFamilyMass (s.params i) (block (s.params i) 0)) atTop
      (𝓝 (Real.exp (-lam₀))) := by
  have h := bounded_width_block_limit s hs hCase 0
  have hlam : 0 < lam₀ := by linarith only [hCase.1]
  let rate : ℝ≥0 := ⟨(0 : ℝ)+lam₀,by positivity⟩
  change Tendsto (fun i => sliceFamilyMass (s.params i) (block (s.params i) 0)) atTop
    (𝓝 ((poissonMeasure rate).real (Set.Iic 0))) at h
  rw [show Set.Iic (0 : ℕ) = {0} by ext x; simp,poissonMeasure_real_singleton rate 0] at h
  change Tendsto _ atTop
    (𝓝 (Real.exp (-(0+lam₀))*(0+lam₀)^0/((0 : ℕ).factorial : ℝ))) at h
  simpa only [zero_add,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one] using h

theorem bounded_width_star_dominated (s : Sequence) (hs : s.Base) (i : ℕ) :
    sliceFamilyMass (s.params i) (block (s.params i) 0) ≤ sliceFamilyMass (s.params i) (s.family i) := by
  obtain ⟨ha,_,_,_,_,hAdm,hDom⟩ := hs.1 i
  have hm : width (s.params i) 0 ≤ (s.params i).n := by
    simpa [width] using (Nat.le_add_right _ _).trans ha.2.2
  rw [slice_measure_card _ (block (s.params i) 0) (filter_subset _ _),slice_measure_card _ _
    (fun X hX => mem_slice.mpr (hAdm.1 X hX))]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hDom 0 hm) (Nat.cast_nonneg _)

/-- Apply §6.2 to any subsequence where the price variance diverges. -/
theorem bounded_width_diffuse_on (s : Sequence) (hs : s.Base) {lam₀ : ℝ} (hCase : CaseS s lam₀)
    {σ : SectionSpec s} (P : SectionPricing s σ) (hScale : σ.scale) (hB : Tendsto σ.B atTop atTop)
    (hPois : σ.poissonClose) (hCorrection : Tendsto P.correction atTop (𝓝 0))
    (hTail : ∀ᶠ i in atTop, σ.mass i (fun τ => σ.carrier i τ ∩
      {g | P.threshold i < P.score i τ g}) ≤ 1/(σ.B i : ℝ))
    (hTransfer : SectionTransferAt σ.C₀) {f : ℕ → ℕ} (hf : StrictMono f)
    (hP : Tendsto (P.scale ∘ f) atTop atTop) :
    (s.subseq f).Diffuse ∧ Real.log 2 ≤ lam₀ := by
  let t := s.subseq f
  let σ' := σ.subseq f
  let Q := P.subseq f
  have ht := recovery_base_subseq s hs hf
  have hCase' := recovery_caseS_subseq s hCase hf
  have hB' : Tendsto σ'.B atTop atTop := hB.comp hf.tendsto_atTop
  have hPois' : σ'.poissonClose := hPois.comp hf.tendsto_atTop
  have hP' : Tendsto Q.scale atTop atTop := hP
  let ε (i : ℕ) := Q.correction i+4/(σ'.B i : ℝ)/Q.scale i
  have hI : Tendsto (fun i => 4/(σ'.B i : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (4 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hB')
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hc : Tendsto Q.correction atTop (𝓝 0) := hCorrection.comp hf.tendsto_atTop
    simpa only [ε,zero_add] using hc.add (hI.div_atTop hP')
  have hTest : Tendsto (fun i => σ'.mass i (fun τ => σ'.carrier i τ ∩ {g |
      -(t.params i).lam+ε i*Q.scale i < Q.score i τ g})) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by unfold SectionSpec.mass; positivity)
      ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hB'))
    filter_upwards [hf.tendsto_atTop.eventually hTail,hP'.eventually (eventually_ge_atTop 1)] with i h hi
    change σ'.mass i (fun τ => σ'.carrier i τ ∩ {g | Q.threshold i < Q.score i τ g}) ≤ _ at h
    have hp : Q.scale i ≠ 0 := (zero_lt_one.trans_le hi).ne'
    have he : -(t.params i).lam+ε i*Q.scale i = Q.threshold i := by
      unfold ε SectionPricing.threshold
      rw [add_mul,div_mul_cancel₀ _ hp]
      ring
    rwa [he]
  have hLower := bounded_width_lower_benchmark t ht hCase'
  have hLo (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop,
      1/2-ε ≤ sliceFamilyMass (t.params i) (t.family i) :=
    (hLower ε hε).mono fun i hi => (sub_le_sub_right (le_max_right _ _) _).trans hi
  have h := bounded_width_diffuse_branch t ht σ' (SectionSpec.scale_subseq hScale hf)
    hB' hTransfer hPois' hLo Q.marks Q.v Q.marks_unit ε hP' hε hTest
  exact ⟨h.1,diffuse_phase_lower _ _ h.2 (bounded_width_star_limit t ht hCase')
    (Eventually.of_forall (bounded_width_star_dominated t ht))⟩

end Window.Recover
