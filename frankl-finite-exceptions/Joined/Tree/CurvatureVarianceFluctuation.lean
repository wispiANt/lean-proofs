module

public import Joined.FourthMoment
public import Joined.Tree.CurvatureVarianceMeans

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 650000 in
/-- Fluctuation of the two terms in a conditional slice variance:
the sampled square sum and the square of the sampled score. The
fourth moment bound has the square of the sampling fraction in its
quadratic contribution. -/
theorem conditional_variance_fluctuation {n k : ℕ} (hk : k ≤ n)
    (c : Fin n → ℝ) (hc : ∑ x,c x = 0) (M : ℝ) (hM : 0 ≤ M)
    (hC : ∀ x, |c x| ≤ M) (a γ ζ : ℝ) :
    let A := (univ : Finset (Fin n))
    let X (U : Finset (Fin n)) := ∑ x ∈ U, (c x)^2
    let Y (U : Finset (Fin n)) := (∑ x ∈ U, c x)^2
    let F U := a+γ*X U+ζ*Y U
    let V := (k : ℝ)/n*(∑ x, (c x)^2)
    smean A k (fun U => (F U-smean A k F)^2) ≤
      2*γ^2*(((k : ℝ)/n)*M*(∑ x, |c x|^3))+
        2*ζ^2*(M^2*V+3*V^2) := by
  intro A X Y F V
  have hka : k ≤ A.card := by simpa only [A,card_univ,Fintype.card_fin] using hk
  let x₀ := smean A k X
  let y₀ := smean A k Y
  have hm : smean A k F = a+γ*x₀+ζ*y₀ := by
    simp only [F,smean_add,smean_mul_left,smean_const hka,x₀,y₀]
  have hY₀ : smean A k (fun U => (Y U-y₀)^2) ≤ smean A k (fun U => (Y U)^2) := by
    have hh (U : Finset (Fin n)) : (Y U-y₀)^2 = (Y U)^2-2*y₀*Y U+y₀^2 := by ring
    simp only [hh,smean_add,smean_sub,smean_mul_left,smean_const hka,y₀]
    nlinarith only [sq_nonneg y₀]
  have hX : smean A k (fun U => (X U-x₀)^2) ≤
      ((k : ℝ)/n)*M*(∑ x, |c x|^3) := by
    have hmean : x₀ = (k : ℝ)/A.card*(∑ x ∈ A, (c x)^2) := smean_linear hka _
    rw [hmean]
    simpa only [A,card_univ,Fintype.card_fin,X] using
      conditional_square_sum_fluctuation A k hka c M hM (fun x _ => hC x)
  have hY : smean A k (fun U => (Y U)^2) ≤ M^2*V+3*V^2 := by
    have hrow (U : Finset (Fin n)) : (Y U)^2 = (∑ x ∈ U, c x)^4 := by dsimp only [Y]; ring
    simp only [hrow]
    exact WindowSlices.score_fourth_moment hk c hc hC
  rw [hm]
  calc
    _ ≤ smean A k (fun U => (2*γ^2)*(X U-x₀)^2+(2*ζ^2)*(Y U-y₀)^2) := by
      refine smean_mono fun U _ _ => ?_
      have hsq := sq_nonneg (γ*(X U-x₀)-ζ*(Y U-y₀))
      dsimp only [F]
      nlinarith only [hsq]
    _ = (2*γ^2)*smean A k (fun U => (X U-x₀)^2)+(2*ζ^2)*smean A k (fun U => (Y U-y₀)^2) := by
      simp only [smean_add,smean_mul_left]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hX (by positivity))
      (mul_le_mul_of_nonneg_left (hY₀.trans hY) (by positivity))

end WindowTree
