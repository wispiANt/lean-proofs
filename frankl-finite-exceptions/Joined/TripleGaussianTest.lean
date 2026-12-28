module

public import Joined.TrialDerivativeTest
public import Joined.TripleJetAbsorption

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_gaussian_test (B N : ℝ) (hB : 0 ≤ B) (hN : 1 ≤ N)
    (p h : ℝ≥0) (C r s x y : ℝ) (hc : 0 ≤ C) (hcN : C ≤ N)
    (hb : p*r^2 + h*s^2 ≤ B) :
    let K := N*((1+3*B)*(1+8*B^2))
    let f (t : ℝ) := C * Real.exp (-((p : ℝ)*(x+t*r)^2+(h : ℝ)*(y+t*s)^2)/2) / K
    SmoothTest f ∧ LipschitzWith 1 f := by
  intro K f
  let A := (p:ℝ)*r^2+(h:ℝ)*s^2
  let R (t : ℝ) := ((p:ℝ)*(x+t*r)^2+(h:ℝ)*(y+t*s)^2)/2
  let D (t : ℝ) := -((p:ℝ)*r*(x+t*r)+(h:ℝ)*s*(y+t*s))
  let F (t : ℝ) := D t*f t
  let G (t : ℝ) := (D t^2-A)*f t
  let H (t : ℝ) := (D t^3-3*A*D t)*f t
  have hn : 0 < N := by linarith
  have hk : 0 < K := by unfold K; positivity
  have hd (t) : HasDerivAt D (-A) t := by
    unfold D A
    convert (HasDerivAt.neg (((((hasDerivAt_id' t).mul_const r).const_add x).const_mul ((p:ℝ)*r)).add
      ((((hasDerivAt_id' t).mul_const s).const_add y).const_mul ((h:ℝ)*s)))) using 1
    ring
  have hf (t) : HasDerivAt f (F t) t := by
    have hx := ((((hasDerivAt_id' t).mul_const r).const_add x).pow 2).const_mul (p:ℝ)
    have hy := ((((hasDerivAt_id' t).mul_const s).const_add y).pow 2).const_mul (h:ℝ)
    convert (((((hx.add hy).neg.div_const 2).exp).const_mul C).div_const K) using 1
    unfold F f D
    simp only [Pi.pow_apply,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,Pi.div_apply,Pi.ofNat_apply]
    ring
  have hg (t) : HasDerivAt F (G t) t := by
    convert (hd t).mul (hf t) using 1
    unfold G F
    ring
  have hh (t) : HasDerivAt G (H t) t := by
    convert (((hd t).pow 2).sub_const A).mul (hf t) using 1
    unfold H F
    simp only [Pi.pow_apply]
    ring
  have bounds (t) : |F t| ≤ 1 ∧ |G t| ≤ 1 ∧ |H t| ≤ 1 := by
    have hr : 0 ≤ R t := by unfold R; positivity
    have ht : D t^2 ≤ 2*B*R t := by
      calc
        _ ≤ 2*A*R t := by
          unfold D A R
          nlinarith only [mul_nonneg (mul_nonneg p.coe_nonneg h.coe_nonneg)
            (sq_nonneg (r*(y+t*s)-s*(x+t*r)))]
        _ ≤ _ := by gcongr
    obtain ⟨h₁,h₂,h₃⟩ := triple_jet_absorption B A (D t) (R t) (by unfold A; positivity) hb hr ht
    have aux (w : ℝ) (hw : |w| * Real.exp (-(R t)) ≤ (1+3*B)*(1+8*B^2)) :
        |w*f t| ≤ 1 := by
      have he : f t = C * Real.exp (-(R t))/K := by unfold f R; rw [neg_div]
      rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ C*Real.exp (-(R t))/K),
        ← mul_div_assoc,div_le_one hk,mul_left_comm]
      exact mul_le_mul hcN hw (by positivity) hn.le
    exact ⟨aux _ h₁,aux _ h₂,aux _ h₃⟩
  refine ⟨⟨F,G,H,fun t => ⟨hf t,hg t,hh t,(bounds t).2⟩⟩,?_⟩
  apply lipschitzWith_of_nnNorm_deriv_le (𝕜 := ℝ) (f := f) (fun t => (hf t).differentiableAt)
  intro t
  change ‖deriv f t‖ ≤ (1:ℝ)
  rw [(hf t).deriv,Real.norm_eq_abs]
  exact (bounds t).1

end Window.Pairs
