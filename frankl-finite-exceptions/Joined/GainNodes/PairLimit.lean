module

public import Joined.GainNodes.GainCost
public import Joined.WindowPair.Statements

@[expose] public section

/-! `𝖦 → 0` along a valid sequence, and the fourth moment of the split sum. -/

open MeasureTheory Finset WindowMerge WindowHomogeneous WindowPair Filter Window Window.Location
open scoped BigOperators Topology

namespace GainNodes
noncomputable section
attribute [local instance] WindowPair.finsetMeasurable

variable {d k N n : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R : ℝ} {f : Finset (Fin N) → ℝ}

/-- The bound of `E S⁴`. -/
def sumK : ℝ := 8*(timeK+2*576^2*lastK)

theorem sum_fourth (h : PairRows d k N n v τ R f) :
    ∫ ω, trialSum R f ω^4 ∂WindowPair.pairLaw d k n v ≤ sumK := by
  have := h.prob
  have i₁ := h.int h.mT h.bT 4
  have i₂ := h.int h.mQ h.bQ 4
  have h₁ := h.T4
  have h₂ := h.Q4
  have i₃ : Integrable (fun ω => 8*(WindowPair.cutA R f ω^4+
      WindowPair.cutB R f ω (WindowPair.cutA R f ω)^4)) (WindowPair.pairLaw d k n v) :=
    (i₁.add i₂).const_mul 8
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity) i₃
    (ae_of_all _ fun ω => ?_)).trans ?_
  · change (WindowPair.cutA R f ω+WindowPair.cutB R f ω (WindowPair.cutA R f ω))^4 ≤ _
    have a₁ (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
      nlinarith [sq_nonneg (x-y),sq_nonneg (x+y),sq_nonneg (x^2-y^2),
        mul_nonneg (sq_nonneg (x-y)) (sq_nonneg (x+y)),mul_nonneg (sq_nonneg (x-y)) (sq_nonneg (x-y))]
    exact a₁ _ _
  · rw [integral_const_mul,integral_add i₁ i₂]
    unfold sumK; linarith

theorem sumK_nonneg : 0 ≤ sumK := by
  unfold sumK; have := momK_large.1; have := lastK_large; positivity

theorem three_bound {x z w K : ℝ} (hx : |x| ≤ 2*K) (hz : |z| ≤ K) (hw : |w| ≤ K) :
    |x-z-w| ≤ 4*K := by
  have h₁ := abs_sub (x-z) w
  have h₂ := abs_sub x z
  linarith

/-- `𝖦² ≤ 6E(T-V₀)²+Cτ`. -/
theorem gain_sq (h : PairRows d k N n v τ R f) [IsProbabilityMeasure (WindowPair.pairLaw d k n v)] :
    trialGain (trialSum R f) (trialU R) (WindowPair.pairLaw d k n v)^2 ≤
      6*(∫ ω, trialZ R f v ω^2 ∂WindowPair.pairLaw d k n v)+3*(pathK+2400*momK)*τ := by
  have hR := h.R1
  have hτ := h.win.τ0
  have hN : 0 ≤ N*τ := by positivity
  set P := WindowPair.pairLaw d k n v
  let Y (ω : Trial d k N (rowRate d)) : ℝ := trialSum R f ω-scoreU h.win.R0 v (trialU R ω)
  have mS : Measurable (trialSum (d := d) (k := k) (l := rowRate d) R f) := h.mT.add h.mQ
  have mg := scoreU_measurable (l := rowRate d) h.win.R0 (v := v)
  have mY : Measurable Y := mS.sub (mg.comp trialU_measurable)
  have mZ := trialZ_measurable (d := d) (k := k) (l := rowRate d) (f := f) (v := v) hR.le
  have mW := h.mZT
  have bS (ω : Trial d k N (rowRate d)) : |trialSum R f ω| ≤ 2*R+N*τ :=
    (abs_add_le _ _).trans (by linarith [h.bT ω,h.bQ ω])
  have bg (y : UData N (rowRate d) R) : |scoreU h.win.R0 v y| ≤ 2*R+N*τ := (h.bA _).trans (by linarith)
  have bY (ω) : |Y ω| ≤ 2*(2*R+N*τ) := (abs_sub _ _).trans (by linarith [bS ω,bg (trialU R ω)])
  have bZ (ω : Trial d k N (rowRate d)) : |trialZ R f v ω| ≤ 2*R+N*τ :=
    (h.bZ ω).trans (by linarith)
  have bW (ω : Trial d k N (rowRate d)) : |trialZB R f v ω (WindowPair.cutA R f ω)| ≤ 2*R+N*τ :=
    (h.bZB _ ω).trans (by linarith)
  have g₁ := trialGain_le (P := P) mS trialU_measurable mg bS bg
  have g₀ := trialGain_nonneg (trialSum R f) (trialU R) P
  have iY : Integrable (fun ω => Y ω^2) P := h.int mY bY 2
  have g₂ : (∫ ω, |Y ω| ∂P)^2 ≤ ∫ ω, Y ω^2 ∂P := by
    have := abs_integral_mul_le (P := P) (f := fun ω => |Y ω|) (g := fun _ => 1)
      (MemLp.of_bound (continuous_abs.measurable.comp mY).aestronglyMeasurable (2*(2*R+N*τ))
        (ae_of_all _ fun ω => by simpa using bY ω)) (memLp_const 1)
    simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one,sq_abs] at this
    rw [← sq_abs]
    exact (Real.le_sqrt (abs_nonneg _) (integral_nonneg fun _ => sq_nonneg _)).mp this
  let X (ω : Trial d k N (rowRate d)) : ℝ :=
    Y ω-trialZ R f v ω-trialZB R f v ω (WindowPair.cutA R f ω)
  have iX : Integrable (fun ω => X ω^2) P := h.int ((mY.sub mZ).sub mW) (B := 4*(2*R+N*τ)) (fun ω => three_bound (bY ω) (bZ ω) (bW ω)) 2
  have iZ : Integrable (fun ω => trialZ R f v ω^2) P := h.int mZ bZ 2
  have iW : Integrable (fun ω => trialZB R f v ω (WindowPair.cutA R f ω)^2) P := h.int mW bW 2
  have g₃ : ∫ ω, Y ω^2 ∂P ≤ 3*((∫ ω, X ω^2 ∂P)+(∫ ω, trialZ R f v ω^2 ∂P)+
      ∫ ω, trialZB R f v ω (WindowPair.cutA R f ω)^2 ∂P) := by
    have iXZ : Integrable (fun ω => X ω^2+trialZ R f v ω^2) P := iX.add iZ
    rw [← integral_add iX iZ,← integral_add iXZ iW,← integral_const_mul]
    refine integral_mono iY ((iXZ.add iW).const_mul 3) fun ω => ?_
    have a₁ (x z w : ℝ) : (x+z+w)^2 ≤ 3*(x^2+z^2+w^2) := by
      nlinarith [sq_nonneg (x-z),sq_nonneg (x-w),sq_nonneg (z-w)]
    have := a₁ (X ω) (trialZ R f v ω) (trialZB R f v ω (WindowPair.cutA R f ω))
    have e : X ω+trialZ R f v ω+trialZB R f v ω (WindowPair.cutA R f ω) = Y ω := by
      simp only [X]; ring
    rw [e] at this; exact this
  have g₄ : ∫ ω, X ω^2 ∂P ≤ pathK*τ := h.split
  have g₅ := h.claim_sq
  have g₆ : trialGain (trialSum R f) (trialU R) P^2 ≤ (∫ ω, |Y ω| ∂P)^2 :=
    pow_le_pow_left₀ g₀ g₁ 2
  change (∫ ω, trialZB R f v ω (WindowPair.cutA R f ω)^2 ∂P) ≤ _ at g₅
  linarith

/-- **`𝖦 → 0`.** -/
theorem leafGain_tendsto {s : HomogeneousSequence} {ε η δ : ℝ} (hs : s.Valid ε) (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : δ ≤ 1) : Tendsto (leafGain s η δ) atTop (𝓝 0) := by
  obtain ⟨C,hC,k⟩ := leaf_square
  set K := 6*(2*C)+3*(pathK+2400*momK) with hK
  have h₁ : Tendsto (fun i => Real.sqrt (K*s.xi i)) atTop (𝓝 0) := by
    have := ((xi_tendsto hs).const_mul K).sqrt
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun i => leafGain_nonneg s η δ i) ?_ h₁
  filter_upwards [eventually_rows hs hη hηδ hδ,k hs hη hηδ hδ 1 one_pos,eventually_scores hs]
    with i h₂ h₃ hi
  haveI : NeZero (s.d i) := ⟨by have := hi.1.d_pos; omega⟩
  obtain ⟨h,e,-⟩ := h₂
  have hread : LeafRead s η δ i (WindowPair.pairLaw (s.d i) (s.N i-3*s.d i)
      ⌈2*winR 36 (s.tau i)⌉₊ (s.coeff i)) (fun ω => ω.1.1.1.val) (fun ω => stateA ω.1 0)
        (WindowPair.cutA (winR 36 (s.tau i)) (leafRow s η δ i)) := by
    unfold LeafRead; rw [e]; exact h.read
  have hprob := h.prob
  have h₄ := (h₃ hread).2
  change (∫ ω, trialZ _ _ _ ω^2 ∂_) ≤ _ at h₄
  have h₅ := gain_sq h
  have h₆ : leafGain s η δ i = trialGain (trialSum (winR 36 (s.tau i)) (leafRow s η δ i))
      (trialU (winR 36 (s.tau i))) (WindowPair.pairLaw (s.d i) (s.N i-3*s.d i)
        ⌈2*winR 36 (s.tau i)⌉₊ (s.coeff i)) := by unfold leafGain; exact dif_pos hprob
  rw [h₆]
  refine Real.le_sqrt_of_sq_le (h₅.trans ?_)
  have h₇ := (leafDiscrepancy_le (s := s) (i := i) hη hηδ hδ).trans discrepancy_le_xi
  have h₈ : s.tau i ≤ s.xi i := tau_le_xi
  have h₉ : 0 ≤ 3*(pathK+2400*momK) := by
    have := pathK_large; have := momK_large.2.2.2.2; linarith
  have a₁ := mul_le_mul_of_nonneg_left h₈ h₉
  have a₂ := mul_le_mul_of_nonneg_left (add_le_add h₇ h₈) (by linarith : 0 ≤ C)
  rw [hK]
  linarith

end
end GainNodes
