module

public import Joined.NodeGeometricPrice
public import Joined.NodeSmallPrice

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_price_envelope (q b J R : ℕ) (hq : 1 ≤ q) (hb : 1 ≤ b) (hJ : 1 ≤ J)
    (P S A B C₁ D₀ θ L Z tail tilt Y cost bot : ℝ)
    (hP : 1 ≤ P) (hS : 1 ≤ S) (hA : 0 ≤ A) (hc : 0 ≤ C₁) (hd : 0 ≤ D₀)
    (hl : 0 ≤ L) (hz : 0 ≤ Z) (ht : 0 ≤ tail) (hy : 0 ≤ Y)
    (hbot : bot ≤ 1/P^4/(2:ℝ)^b)
    (hbig : R ≤ b → cost ≤ bot+1/P^4/(2:ℝ)^b)
    (hsmall : b < R → tilt ≤ Y ∧ cost ≤ bot +
      (2*(((8*(b:ℝ)^2+16*b*C₁)*(A/P*Real.exp (100*(B+1)+1)*D₀^θ) +
        16*(b:ℝ)^2/(b:ℝ)^(J+1)*(A/P*Real.exp (B+1)))*(2*P+1) +
        2*b*(A/P*Real.exp 1)*(2*S+1)) + 2*L*(2*(2*b*Z+tail)+tilt))) :
    let E := 6*(8*(R:ℝ)^2+16*R*C₁)*(A*Real.exp (100*(B+1)+1)*D₀^θ) +
      12*R*A*Real.exp 1*(S/P) + 2*L*(2*(2*R*Z+tail)+Y)
    cost ≤ 96*A*Real.exp (B+1)/(b:ℝ)^(J-1) + (16/P^4+(R:ℝ)^3*E)*((q:ℝ)/b)^3 := by
  intro E
  have he : 0 ≤ E := by unfold E;positivity
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hgeo : 2*(1/P^4/(2:ℝ)^b) ≤ 16/P^4*((q:ℝ)/b)^3 := by
    rw [div_pow]
    field_simp
    nlinarith [node_geometric_price b,mul_le_mul_of_nonneg_right
      (one_le_pow₀ hq' (n := 3)) (show 0 ≤ (2:ℝ)^b by positivity)]
  rw [add_mul]
  rcases le_or_gt R b with h|h
  · have h₁ : 0 ≤ 96*A*Real.exp (B+1)/(b:ℝ)^(J-1) := by positivity
    have h₂ : 0 ≤ (R:ℝ)^3*E*((q:ℝ)/b)^3 := by positivity
    linarith only [h₁,h₂,hgeo,hbot,hbig h]
  obtain ⟨hu,hs⟩ := hsmall h
  have hr : (b:ℝ) ≤ R := by exact_mod_cast h.le
  have he' : E ≤ (R:ℝ)^3*E*((q:ℝ)/b)^3 := by
    have h₁ : 1 ≤ (R:ℝ)*(q/b) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith
    have h₂ := mul_le_mul_of_nonneg_left (one_le_pow₀ h₁ (n := 3)) he
    rw [mul_pow] at h₂
    linarith
  have h₁ := node_small_price b J hb hJ P S A B C₁ D₀ θ L Z tail tilt R hP hS hA hc hd hl hz ht hr
  have h₂ : 0 ≤ 1/P^4/(2:ℝ)^b := by positivity
  unfold E at he'
  linarith only [h₁,he',hbot,hgeo,h₂,hs,mul_le_mul_of_nonneg_left hu hl]

end Window.Pairs
