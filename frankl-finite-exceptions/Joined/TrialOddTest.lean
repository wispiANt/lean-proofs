module

public import Joined.ContrastGaussianDerivatives
public import Joined.GaussianAbsorption
public import Joined.PairDefinitions
public import Joined.SmoothParts

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_odd_test (q : ℝ) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ≥0, q*(v:ℝ) ≤ 1/32 →
    let f (x : ℝ) := x*normalizedTilt q v x/C
    SmoothTest f ∧ LipschitzWith 1 f ∧ Function.Odd f := by
  let a := q/2
  have ha : 0 < a := by unfold a; positivity
  let g (x : ℝ) := Real.exp (-(a*x^2))
  let T := ((4:ℕ).factorial : ℝ)*(1+2*a)^4
  let K := T*((4:ℕ).factorial : ℝ)*Real.exp (1+1/(2*a))
  have hT : 0 < T := by unfold T; positivity
  have hK : 0 < K := by unfold K; positivity
  have hjet (i : ℕ) (hi : i ≤ 4) (x : ℝ) : |iteratedDeriv i g x| ≤ K := by
    rw [← Real.norm_eq_abs,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (gaussian_factor_derivative_bound a a a ha.le le_rfl le_rfl i x).trans ?_
    have h₁ : 1 ≤ (1+2*a)*(1+|x|) := by nlinarith [mul_nonneg ha.le (abs_nonneg x)]
    have h₂ : 1+2*a*(1+|x|) ≤ (1+2*a)*(1+|x|) := by linarith [abs_nonneg x]
    have hp := (pow_le_pow_left₀ (by positivity) h₂ i).trans (pow_le_pow_right₀ h₁ hi)
    rw [mul_pow] at hp
    have hfac : (i.factorial : ℝ) ≤ ((4:ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
    have he := gaussian_absorbs_polynomial_exp a 0 x ha 4
    simp only [zero_mul,add_zero,one_pow,neg_mul] at he
    calc
      _ ≤ ((4:ℕ).factorial : ℝ)*Real.exp (-(a*x^2))*((1+2*a)^4*(1+|x|)^4) := by gcongr
      _ = T*((1+|x|)^4*Real.exp (-(a*x^2))) := by unfold T; ring
      _ ≤ K*Real.exp (-(a/2*x^2)) := by
        simpa only [K,mul_assoc] using mul_le_mul_of_nonneg_left he hT.le
      _ ≤ _ := mul_le_of_le_one_right hK.le (Real.exp_le_one_iff.mpr (by simp; positivity))
  let C := 2*K/q
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro v hv f
  let b := Real.sqrt (1+q*(v:ℝ))
  have hb : b ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  let D (n : ℕ) (x : ℝ) := (-b/q)*iteratedDeriv n g x/C
  have hd (n : ℕ) (x : ℝ) : HasDerivAt (D n) (D (n+1) x) x := by
    have hg : ContDiff ℝ (n+1 : ℕ) g := by unfold g; fun_prop
    unfold D
    rw [iteratedDeriv_succ]
    exact (((hg.differentiable_iteratedDeriv' n) x).hasDerivAt.const_mul _).div_const _
  have bd (n : ℕ) (hn : n ≤ 4) (x : ℝ) : |D n x| ≤ 1 := by
    unfold D
    rw [abs_div,abs_mul,abs_div,abs_neg,abs_of_nonneg (show 0 ≤ b from Real.sqrt_nonneg _),
      abs_of_pos hq,abs_of_pos hC,div_le_one hC]
    exact (mul_le_mul (div_le_div_of_nonneg_right hb hq.le) (hjet n hn x)
      (abs_nonneg _) (by positivity)).trans_eq (by unfold C; ring)
  have he : f = D 1 := by
    funext x
    have hx : HasDerivAt g (g x * (-(a*(2*x)))) x := by
      unfold g
      simpa using (((((hasDerivAt_id' x).pow 2).const_mul a).neg).exp)
    unfold D
    rw [iteratedDeriv_one,hx.deriv]
    unfold f normalizedTilt g a b
    rw [show -(q*x^2)/2 = -(q/2*x^2) by ring]
    field_simp
  refine ⟨?_,?_,?_⟩
  · rw [he]
    exact ⟨D 2,D 3,D 4,fun x => ⟨hd 1 x,hd 2 x,hd 3 x,bd 3 (by decide) x,bd 4 le_rfl x⟩⟩
  · rw [he]
    apply lipschitzWith_of_nnNorm_deriv_le (𝕜 := ℝ) (fun x => (hd 1 x).differentiableAt)
    intro x
    change ‖deriv (D 1) x‖ ≤ (1:ℝ)
    rw [(hd 1 x).deriv,Real.norm_eq_abs]
    exact bd 2 (by decide) x
  · intro x
    simp [f,normalizedTilt,neg_div]

end Window.Pairs
