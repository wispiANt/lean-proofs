module

public import Chord.KernelSmallError
public import Chord.KernelECCertificates

@[expose] public section

/-! Error propagation for the lower E numerator on an origin rectangle. -/

open Set

namespace Chord.AnalyticKernel

theorem lowerENumerator_origin_error {a m ν V A B δ σ L : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) (1/16)) (hm : m ∈ Icc (0 : ℝ) 1)
    (hν : |ν| ≤ 1) (hV : |V| ≤ 3) (hA : |A| ≤ 1/10) (hB : |B| ≤ 1/10)
    (hδ : |δ| ≤ 2) (hσ : |σ| ≤ 1) (hL : |L| ≤ 1) :
    |lowerENumerator a (psi 1 a) (normalizedMoment 0 m a) (kernelEtaCore m a)
        (Real.exp (-(m*a))) ν V A B δ σ L -
      lowerENumerator a (normalizedPsiTaylor 4 a) (normalizedMomentTaylor 0 4 m a)
        (kernelEtaCoreTaylor 4 m a) (expTaylor 4 (-(m*a))) ν V A B δ σ L| ≤
      1/10000 := by
  obtain ⟨hP, hK, hE, hq⟩ := normalized_kernel_small_errors ha hm
  have ha_abs : |a| ≤ (1/16 : ℝ) := by rw [abs_of_pos ha.1]; exact ha.2
  have ra := RationalError.exactInput 1 a (1/16) (by norm_num [Rat.cast_div]; exact ha_abs)
  have rν := RationalError.exactInput 1 ν 1 (by exact_mod_cast hν)
  have rV := RationalError.exactInput 1 V 3 (by exact_mod_cast hV)
  have rA := RationalError.exactInput 1 A (1/10) (by norm_num [Rat.cast_div]; exact hA)
  have rB := RationalError.exactInput 1 B (1/10) (by norm_num [Rat.cast_div]; exact hB)
  have rδ := RationalError.exactInput 1 δ 2 (by exact_mod_cast hδ)
  have rσ := RationalError.exactInput 1 σ 1 (by exact_mod_cast hσ)
  have rL := RationalError.exactInput 1 L 1 (by exact_mod_cast hL)
  have rP := hP.unitFactor (r := 1/100000000) ha.2 (by norm_num)
  have rK := hK.unitFactor (r := 1/100000000) ha.2 (by norm_num)
  have rq := hq.unitFactor (r := 1/50000000) ha.2 (by norm_num)
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  have h1 : (1 : ℝ) ≤ 1 := le_rfl
  have rone := RationalError.constant 1 1
  have ra₂ := ra.mul ra h0 h1
  have rP₂ := rP.mul rP h0 h1
  have rW := rone.add (((rδ.mul ra h0 h1).mul rP h0 h1).neg)
  have rFirst := rσ.mul (hE.add (((rδ.mul rK h0 h1).mul rP h0 h1).neg)) h0 h1
  have rSecond := (rL.mul rP₂ h0 h1).neg
  have rThird := rA.mul (((rK.mul rW h0 h1).add rP₂.neg).add (rK.mul rP h0 h1).neg) h0 h1
  have rFourth := (((rB.mul ra h0 h1).mul rK h0 h1).mul rP h0 h1).neg
  have rLeft := ((rFirst.add rSecond).add rThird).add rFourth
  have rRight := rq.add ((rν.mul ra₂ h0 h1).mul rK h0 h1)
  have rLast := ((((rA.mul rV h0 h1).mul ra₂ h0 h1).mul rK h0 h1).mul rP₂ h0 h1)
  have r := (rLeft.mul rRight h0 h1).add rLast
  convert r.error_bound.trans (show _ ≤ (1/10000 : ℝ) by norm_num) using 2 <;>
    unfold lowerENumerator <;> ring

end Chord.AnalyticKernel
