module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.Recover.SectionInputs

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

/-- The middle boundary layer specified in §7. -/
noncomputable def sectionS (B : ℕ) : ℕ := 1+⌈Real.log (B : ℝ)⌉₊

noncomputable def sectionH (C : ℝ) (B : ℕ) : ℝ :=
  C*(Real.log (2+sectionS B)+1+Real.log (2+(B : ℝ)))+2*Real.sqrt (sectionS B)+1

theorem sectionS_lower (B : ℕ) : Real.log (B : ℝ) ≤ (sectionS B : ℝ) := by
  exact (Nat.le_ceil _).trans (by unfold sectionS; push_cast; linarith)

theorem sectionS_tendsto : Tendsto sectionS atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  exact tendsto_atTop_mono sectionS_lower (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem sectionH_nonneg {C : ℝ} (hC : 0 ≤ C) (B : ℕ) : 0 ≤ sectionH C B := by
  have h₁ : 0 ≤ Real.log (2+(sectionS B : ℝ)) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (sectionS B)])
  have h₂ : 0 ≤ Real.log (2+(B : ℝ)) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) B])
  unfold sectionH
  positivity

theorem sectionH_bound {C : ℝ} (hC : 0 ≤ C) {B : ℕ} (hB : 1 ≤ B) :
    sectionH C B ≤ (C*(Real.log 4+1+Real.log 3)+5)+(2*C+2)*Real.log B := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB₀ := zero_lt_one.trans_le hB'
  have hLog := Real.log_nonneg hB'
  have hS₁ : (1 : ℝ) ≤ sectionS B := by unfold sectionS; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) ⌈Real.log (B : ℝ)⌉₊]
  have hS₂ : (sectionS B : ℝ) ≤ 2+Real.log B := by
    have h := Nat.ceil_lt_add_one hLog
    unfold sectionS
    push_cast
    linarith only [h]
  have hS₃ : Real.sqrt (sectionS B : ℝ) ≤ sectionS B :=
    Real.sqrt_le_self_iff.mpr (Or.inr hS₁)
  have hL₁ : Real.log (2+(sectionS B : ℝ)) ≤ Real.log 4+Real.log B := by
    rw [← Real.log_mul (by norm_num) hB₀.ne']
    apply Real.log_le_log (by positivity)
    linarith only [hS₂,Real.log_le_sub_one_of_pos hB₀,hB']
  have hL₂ : Real.log (2+(B : ℝ)) ≤ Real.log 3+Real.log B := by
    rw [← Real.log_mul (by norm_num) hB₀.ne']
    apply Real.log_le_log (by positivity)
    linarith only [hB']
  have he := mul_le_mul_of_nonneg_left
    (show Real.log (2+(sectionS B : ℝ))+1+Real.log (2+(B : ℝ)) ≤
      Real.log 4+1+Real.log 3+2*Real.log B by linarith only [hL₁,hL₂]) hC
  unfold sectionH
  linarith only [he,hS₃,hS₂]

theorem sectionH_correction_limit {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun B : ℕ => sectionH C B * Real.sqrt (2/(B : ℝ))) atTop (𝓝 0) := by
  let c := C*(Real.log 4+1+Real.log 3)+5
  let d := 2*C+2
  have hB : Tendsto (fun B : ℕ => (B : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun B : ℕ => (B : ℝ)^(-(1/2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<1/2)).comp hB
  have hLogAux : Tendsto (fun x : ℝ => Real.log x/x^(1/2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ)<1/2)).tendsto_div_nhds_zero
  have hLog : Tendsto (fun B : ℕ => Real.log B*(B : ℝ)^(-(1/2) : ℝ)) atTop (𝓝 0) := by
    refine (hLogAux.comp hB).congr ?_
    intro B
    rw [Real.rpow_neg (Nat.cast_nonneg B),div_eq_mul_inv]
    rfl
  have hHi : Tendsto (fun B : ℕ => (c+d*Real.log B)*Real.sqrt (2/(B : ℝ))) atTop (𝓝 0) := by
    have h := ((hPow.const_mul c).add (hLog.const_mul d)).const_mul (Real.sqrt 2)
    simp only [mul_zero,add_zero] at h
    refine h.congr ?_
    intro B
    rw [Real.sqrt_div (by norm_num),Real.sqrt_eq_rpow (x := (B : ℝ))]
    simp only [Real.rpow_neg (Nat.cast_nonneg B),div_eq_mul_inv]
    ring
  refine squeeze_zero' (Eventually.of_forall fun B => mul_nonneg (sectionH_nonneg hC B) (Real.sqrt_nonneg _))
    ?_ hHi
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with B hB
  exact mul_le_mul_of_nonneg_right (sectionH_bound hC hB) (Real.sqrt_nonneg _)

end Window.Recover
