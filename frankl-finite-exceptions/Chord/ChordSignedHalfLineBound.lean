module

public import Chord.ChordSignedMomentLinear

@[expose] public section

/-! Combining the positive half-line bounds for a signed moment. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

private theorem signedHalfLine_algebra (P₀ N₀ P₁ N₁ L E sign : ℝ) :
    sign*(P₁-L*N₁-E*(P₀+L*N₀)) = sign*(P₁-E*P₀)+L*(sign*(-N₁-E*N₀)) := by ring

set_option maxHeartbeats 60000 in
theorem signedMoment_bound_of_halfLines {d : ℕ} {p : CurveParameters} {f : ℝ → ℝ}
    {L E sign : ℝ} (hL : 0 ≤ L)
    (h : ∀ pos : Bool,
      let σ : ℝ := if pos then 1 else -1
      0 ≤ sign*((∫ a in Ioi 0, curveWeight d p.1 p.2.1 p.2.2 (σ*a)*(σ*f (σ*a)))-
        E*(∫ a in Ioi 0, a*curveWeight d p.1 p.2.1 p.2.2 (σ*a)))) :
    0 ≤ sign*(curveSignedIntegral d p L f-E*curveSignedIntegral d p L id) := by
  let T := curveWeight d p.1 p.2.1 p.2.2
  let P₀ := ∫ a in Ioi 0, a*T a
  let N₀ := ∫ a in Ioi 0, a*T (-a)
  let P₁ := ∫ a in Ioi 0, T a*f a
  let N₁ := ∫ a in Ioi 0, T (-a)*f (-a)
  have hP := h true
  have hN := h false
  simp only [ite_true,one_mul] at hP
  simp only [Bool.false_eq_true,ite_false,neg_one_mul,mul_neg,integral_neg] at hN
  change 0 ≤ sign*(P₁-E*P₀) at hP
  change 0 ≤ sign*(-N₁-E*N₀) at hN
  have hp := add_nonneg hP (mul_nonneg hL hN)
  have hf : curveSignedIntegral d p L f = P₁-L*N₁ := rfl
  have hi : curveSignedIntegral d p L id = P₀+L*N₀ := by
    unfold curveSignedIntegral
    change (∫ a in Ioi 0, T a*a)-L*(∫ a in Ioi 0, T (-a)*(-a)) = P₀+L*N₀
    simp only [mul_neg,integral_neg,mul_neg,sub_neg_eq_add]
    unfold P₀ N₀
    simp only [mul_comm (T _)]
  calc
    0 ≤ sign*(P₁-E*P₀)+L*(sign*(-N₁-E*N₀)) := hp
    _ = sign*(P₁-L*N₁-E*(P₀+L*N₀)) := (signedHalfLine_algebra P₀ N₀ P₁ N₁ L E sign).symm
    _ = sign*(curveSignedIntegral d p L f-E*curveSignedIntegral d p L id) := by rw [hf,hi]

theorem signedMoment_scaled_bound_of_halfLines {d : ℕ} {p : CurveParameters} {F G : ℝ → ℝ}
    {L E sign β : ℝ} (hL : 0 ≤ L)
    (hF : CurveMomentIntegrable d p F) (hG : CurveMomentIntegrable d p G)
    (hG₀ : curveSignedIntegral d p L G = 0)
    (h : ∀ pos : Bool,
      let σ : ℝ := if pos then 1 else -1
      0 ≤ sign*((∫ a in Ioi 0, curveWeight d p.1 p.2.1 p.2.2 (σ*a)*(σ*(F (σ*a)+β*G (σ*a))))-
        E*(∫ a in Ioi 0, a*curveWeight d p.1 p.2.1 p.2.2 (σ*a)))) :
    0 ≤ sign*(curveSignedIntegral d p L F-E*curveSignedIntegral d p L id) := by
  have he := signedMoment_bound_of_halfLines (f := fun s => F s+β*G s) hL h
  have hE : curveSignedIntegral d p L (fun s => F s+β*G s) = curveSignedIntegral d p L F := by
    rw [curveSignedIntegral_add L hF (hG.smul β),curveSignedIntegral_smul,hG₀,mul_zero,add_zero]
  rw [hE] at he
  exact he

end Chord.AnalyticKernel
