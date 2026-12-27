module
public import Norms.Dominance

@[expose] public section
namespace UI4

theorem bernstein (a b c z : ℝ) (hz : 1 ≤ z) (hu : z ≤ 4/3)
    (h₀ : 0 ≤ 36*a + 36*b + 36*c)
    (h₁ : 0 ≤ 36*a + 42*b + 48*c)
    (h₂ : 0 ≤ 36*a + 48*b + 64*c) :
    0 ≤ a + b*z + c*z^2 ∧
    (a + b*z + c*z^2 = 0 → 36*a + 36*b + 36*c = 0 ∨ 36*a + 48*b + 64*c = 0) := by
  let t := 3*(z-1)
  have ht : 0 ≤ t := by unfold t; linarith
  have hs : 0 ≤ 1-t := by unfold t; linarith
  have e : 36*(a + b*z + c*z^2) =
      (1-t)^2*(36*a + 36*b + 36*c) + 2*t*(1-t)*(36*a + 42*b + 48*c) +
      t^2*(36*a + 48*b + 64*c) := by unfold t; ring
  have u := mul_nonneg (sq_nonneg (1-t)) h₀
  have v := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht) hs) h₁
  have w := mul_nonneg (sq_nonneg t) h₂
  refine ⟨by linarith only [e,u,v,w], fun h => ?_⟩
  by_cases h' : t = 0
  · left; rw [h',h] at e; linarith
  right
  exact (mul_eq_zero.mp (show t^2*(36*a + 48*b + 64*c) = 0 by
    linarith only [h,e,u,v,w])).resolve_left (pow_ne_zero _ h')

theorem parameter {n : ℕ} (hn : 8 ≤ n) :
    1 ≤ (n:ℝ)/(n-2) ∧ (n:ℝ)/(n-2) ≤ 4/3 := by
  have h : (8:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ) < n-2 := by linarith
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith

theorem below (x : ℝ) (hx : 0 ≤ x) (hu : x < 1) :
    20*x^4 + x*(78*(1-x)-46*(1-x)^2+16*(1-x)^3) + 8*(1-x)^2 < 20 := by
  have h := sub_pos.mpr hu
  have p : 0 < (1-x)*(12*(1-x)^3+16*x*(1-x)^2+2*x^2*(1-x)+2*x^3) := by positivity
  linarith only [p]

theorem above (x : ℝ) (hx : 1 < x) :
    x*(20*(x-1)^3+55*(x-1)^2+60*(x-1)) + 8*((x-1)^2+2*(x-1)) < 20*(x^4-1) := by
  have p := mul_pos (sub_pos.mpr hx) (show 0 < 5*(x-1)^2-3*(x-1)+4 by
    nlinarith [sq_nonneg (10*(x-1)-3)])
  linarith only [p]

theorem difference (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a-b)^2 ≤ max (1-a) 0 ^ 2 + max (1-b) 0 ^ 2 +
      max (a-1) 0 ^ 2 + max (b-1) 0 ^ 2 + 2*max (a-1) 0 + 2*max (b-1) 0 := by
  rcases le_total a 1 with h|h <;> rcases le_total b 1 with k|k <;>
    simp only [max_def] <;> split_ifs <;> nlinarith

end UI4
