module

public import Chord.LowerEOriginError

@[expose] public section

/-! Order-four approximation errors for the upper E and C tests
on origin rectangles. -/

open Set

namespace Chord.AnalyticKernel

theorem upperENumerator_origin_error {a m ν V A B δ σ U : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) (1/16)) (hm : m ∈ Icc (0 : ℝ) 1)
    (hν : |ν| ≤ 1) (hV : |V| ≤ 3) (hA : |A| ≤ 1/10) (hB : |B| ≤ 1/10)
    (hδ : |δ| ≤ 2) (hσ : |σ| ≤ 1) (hU : |U| ≤ 1) :
    |upperENumerator a (psi 1 a) (normalizedMoment 0 m a) (kernelEtaCore m a)
        (Real.exp (-(m*a))) ν V A B δ σ U -
      upperENumerator a (normalizedPsiTaylor 4 a) (normalizedMomentTaylor 0 4 m a)
        (kernelEtaCoreTaylor 4 m a) (expTaylor 4 (-(m*a))) ν V A B δ σ U| ≤
      1/10000 := by
  have h (P K E q : ℝ) :
      upperENumerator a P K E q ν V A B δ σ U =
        lowerENumerator a P K E q ν V A B δ (-σ) (-U) := by
    unfold upperENumerator lowerENumerator
    ring
  simp_rw [h]
  exact lowerENumerator_origin_error ha hm hν hV hA hB hδ
    (by simpa only [abs_neg] using hσ) (by simpa only [abs_neg] using hU)

theorem cNumerator_origin_error {a m ν V A B δ S κ : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) (1/16)) (hm : m ∈ Icc (0 : ℝ) 1)
    (hν : |ν| ≤ 1) (hV : |V| ≤ 3) (hA : |A| ≤ 1) (hB : |B| ≤ 1/8)
    (hδ : |δ| ≤ 2) (hS : |S-κ| ≤ 3) :
    |cNumerator a (psi 1 a) (normalizedMoment 0 m a) (Real.exp (-(m*a))) ν V A B δ S κ -
      cNumerator a (normalizedPsiTaylor 4 a) (normalizedMomentTaylor 0 4 m a)
        (expTaylor 4 (-(m*a))) ν V A B δ S κ| ≤ 1/10000 := by
  obtain ⟨hP, hK, _, hq⟩ := normalized_kernel_small_errors ha hm
  have ha_abs : |a| ≤ (1/16 : ℝ) := by rw [abs_of_pos ha.1]; exact ha.2
  have hA' : |2-A| ≤ 3 := (abs_sub _ _).trans (by norm_num; linarith only [hA])
  have ra := RationalError.exactInput 1 a (1/16) (by norm_num [Rat.cast_div]; exact ha_abs)
  have rν := RationalError.exactInput 1 ν 1 (by exact_mod_cast hν)
  have rV := RationalError.exactInput 1 V 3 (by exact_mod_cast hV)
  have rA := RationalError.exactInput 1 A 1 (by exact_mod_cast hA)
  have rA' := RationalError.exactInput 1 (2-A) 3 (by exact_mod_cast hA')
  have rB := RationalError.exactInput 1 B (1/8) (by norm_num [Rat.cast_div]; exact hB)
  have rδ := RationalError.exactInput 1 δ 2 (by exact_mod_cast hδ)
  have rS := RationalError.exactInput 1 (S-κ) 3 (by exact_mod_cast hS)
  have rP := hP.unitFactor (r := 1/100000000) ha.2 (by norm_num)
  have rK := hK.unitFactor (r := 1/100000000) ha.2 (by norm_num)
  have rq := hq.unitFactor (r := 1/50000000) ha.2 (by norm_num)
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  have h1 : (1 : ℝ) ≤ 1 := le_rfl
  have rone := RationalError.constant 1 1
  have ra₂ := ra.mul ra h0 h1
  have rP₂ := rP.mul rP h0 h1
  have rW := rone.add (((rδ.mul ra h0 h1).mul rP h0 h1).neg)
  have rFirst := rA'.mul ((rP₂.add (rK.mul rW h0 h1).neg).add (rK.mul rP h0 h1)) h0 h1
  have rSecond := (((rB.mul ra h0 h1).mul rK h0 h1).mul rP h0 h1).neg
  have rThird := rS.mul rP₂ h0 h1
  have rLeft := (rFirst.add rSecond).add rThird
  have rRight := rq.add ((rν.mul ra₂ h0 h1).mul rK h0 h1)
  have rLast := ((((rA.mul rV h0 h1).mul ra₂ h0 h1).mul rK h0 h1).mul rP₂ h0 h1)
  have r := (rLeft.mul rRight h0 h1).add rLast
  convert r.error_bound.trans (show _ ≤ (1/10000 : ℝ) by norm_num) using 2 <;>
    unfold cNumerator <;> ring

end Chord.AnalyticKernel
