module

public import Joined.LastTools.Moments
public import Joined.NodeEmbeddedSum

@[expose] public section

open LastTools
open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_uniform_exp {m N n k l : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I : Row n) (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (c : Fin n → ℝ) (t C Z : ℝ) (hk : k ≤ m) (hl : l ≤ N)
    (h₁ : ∑ x, c (σ x) = 0) (h₂ : ∑ x, c (τ x) = 0) (hc : ∀ x, |c x| ≤ C)
    (hz : ((k:ℝ)/m)*(∑ x, c (σ x)^2)+((l:ℝ)/N)*(∑ x, c (τ x)^2) ≤ Z) :
    (𝔼 X ∈ productSlice m N k l, (Real.exp (t*∑ x ∈ embedParts σ τ X, c x))^2) ≤
      Real.exp ((2*t)^2*Z*Real.exp (|2*t| * C)) := by
  have h (a b : ℕ) (e : Fin a ↪ Fin n) (hb : b ≤ a) (he : ∑ x, c (e x) = 0) :
      (𝔼 X ∈ slice a b, Real.exp (2*t*∑ x ∈ X, c (e x))) ≤
        Real.exp ((2*t)^2*(b/a*(∑ x, c (e x)^2))*Real.exp (|2*t| * C)) := by
    simpa only [slice,smean,card_univ,Fintype.card_fin] using
      smean_exp_linear (show b ≤ (univ : Row a).card by simpa) he (fun x _ => hc (e x)) (2*t)
  have eq (x y : ℝ) : Real.exp (t*(x+y))^2 = Real.exp (2*t*x)*Real.exp (2*t*y) := by
    rw [sq,← Real.exp_add,← Real.exp_add]; congr 1;ring
  simp only [node_embedded_sum σ τ I hin hout c,eq,productSlice,expect_product,← mul_expect,← expect_mul]
  refine (mul_le_mul (h m k σ hk h₁) (h N l τ hl h₂)
    (expect_nonneg fun _ _ => (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← add_mul,← mul_add]
  gcongr

end Window.Pairs
