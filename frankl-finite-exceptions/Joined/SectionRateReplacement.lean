module

public import Joined.BridgeGaussianBlock
public import Joined.G4PrefixScores
public import Joined.SamplingRate

@[expose] public section

/-! Gaussian bridge control of the conditional-to-unconditional scale
replacement in §6.1(c). -/

open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace Diffuse

theorem bridgeBlockGaussian_full_prefix {M : ℕ} (g : Vec M) (y : ℕ) (hy : y ≤ M) :
    bridgeBlockGaussian g 0 M y = ⟪prefixVec M y,g⟫ := by
  let x := (∑ k : Fin M, g k)/(M:ℝ)
  have he (s : ℕ) : bridgeBlockPartial g 0 s = ∑ i ∈ range s, g4ExtendFin g.ofLp i := by
    unfold bridgeBlockPartial
    apply sum_congr rfl
    intro i _
    simp only [zero_add,ext0,g4ExtendFin]
  have hc : ∑ i ∈ range y, g4ExtendFin (fun j => (1:ℝ)*(g j-x)) i =
      (∑ i ∈ range y,g4ExtendFin g.ofLp i)-(y:ℝ)*x := by
    have hh : (∑ i ∈ range y, g4ExtendFin (fun j => (1:ℝ)*(g j-x)) i) =
        ∑ i ∈ range y, (g4ExtendFin g.ofLp i-x) := by
      apply sum_congr rfl
      intro i hi
      simp only [one_mul,g4ExtendFin,dite_eq_left ((mem_range.mp hi).trans_le hy)]
    rw [hh,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  have h := g4_prefix_centered_gaussian g 1 y hy
  change (∑ i ∈ range y, g4ExtendFin (fun j => (1:ℝ)*(g j-x)) i) = _ at h
  rw [hc,one_mul] at h
  rw [bridgeBlockGaussian,he y,he M,g4_sum_range_prefix _ M le_rfl,filter_true_of_mem (fun i _ => i.isLt)]
  rw [← h]
  unfold x
  ring

theorem bridge_prefix_rate_failure (M : ℕ) (hM : 0 < M) (δ C : ℝ) (hC : 0 < C) :
    (stdGaussian (Vec M)).real {g | ∃ y ≤ M, C < |δ*⟪prefixVec M y,g⟫|} ≤
      16*(δ^2*(M:ℝ))/C^2 := by
  let A := {g : Vec M | ∃ y ≤ M, C < |δ*⟪prefixVec M y,g⟫|}
  by_cases hδ : δ = 0
  · have h : A = ∅ := by ext g; simp [A,hδ,not_lt.mpr hC.le]
    simp [A,hδ,not_lt.mpr hC.le] at h ⊢
  have hδ' : 0 < |δ| := abs_pos.mpr hδ
  have hN : 0 < (M:ℝ) := by exact_mod_cast hM
  let v := C/(2*Real.sqrt (M:ℝ)*|δ|)
  have hv : 0 < v := by unfold v; positivity
  have he : 2*Real.sqrt (M:ℝ)*v = C/|δ| := by
    unfold v
    field_simp [hδ'.ne',(Real.sqrt_pos.mpr hN).ne']
  have hsub : A ⊆ {g : Vec M | ∃ y ≤ M, 2*Real.sqrt (M:ℝ)*v ≤ |bridgeBlockGaussian g 0 M y|} := by
    rintro g ⟨y,hy,h⟩
    refine ⟨y,hy,?_⟩
    rw [bridgeBlockGaussian_full_prefix _ _ hy,he,div_le_iff₀ hδ',mul_comm]
    exact (abs_mul δ _ ▸ h.le)
  have hb := (measure_mono hsub).trans (bridge_gaussian_block_max M 0 M hM (Nat.zero_add _).le v hv)
  have hbb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity)] at hbb
  have hExp : Real.exp (-(v^2/2)) ≤ 1/(v^2/2) := by
    rw [Real.exp_neg,one_div]
    apply inv_anti₀ (by positivity)
    linarith [Real.add_one_le_exp (v^2/2)]
  refine hbb.trans ((mul_le_mul_of_nonneg_left hExp (by norm_num)).trans_eq ?_)
  unfold v
  rw [div_pow,mul_pow,mul_pow,sq_abs,Real.sq_sqrt hN.le]
  field_simp [hC.ne',hδ,hN.ne']
  ring

end Diffuse
