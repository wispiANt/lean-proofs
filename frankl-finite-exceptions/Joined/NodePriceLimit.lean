module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open Filter Topology in
theorem node_price_limit {ι : Type*} (f : Filter ι) (P S L A B u : ι → ℝ)
    (C C₁ θ D R : ℝ) (hθ : 0 < θ) (hP : Tendsto P f atTop)
    (hS : Tendsto (fun i => S i/P i) f (𝓝 0))
    (hL : Tendsto (fun i => L i/P i^4) f (𝓝 0))
    (hu : Tendsto (fun i => L i*u i) f (𝓝 0))
    (hB : ∀ᶠ i in f, 1 ≤ B i ∧ A i = C*B i) :
    let E (i : ι) := 6*(8*R^2+16*R*C₁)*(A i*Real.exp (100*(D+1)+1)*
      (Real.exp (-(Real.log (P i))/2))^θ) + 12*R*A i*Real.exp 1*(S i/P i) +
      2*L i*(2*(2*R*(2/P i^4)+1/P i^4)+2*R*u i)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, |16/P i^4+R^3*E i| ≤ ε*|B i| := by
  intro E
  have hd : Tendsto (fun i => (Real.exp (-(Real.log (P i))/2))^θ) f (𝓝 0) := by
    simp_rw [← Real.exp_mul]
    exact Real.tendsto_exp_atBot.comp
      (((tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp hP)).atBot_div_const (by norm_num : (0:ℝ) < 2)).atBot_mul_const hθ)
  have hp : Tendsto (fun i => 16/P i^4) f (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hP.atTop_pow₀ (by decide : (4:ℕ) ≠ 0))
  let a := 6*(8*R^2+16*R*C₁)*C*Real.exp (100*(D+1)+1)
  let b := 12*R*C*Real.exp 1
  let z i := R^3*(a*Real.exp (-(Real.log (P i))/2)^θ+b*(S i/P i))
  let y i := 16/P i^4+R^3*((16*R+4)*(L i/P i^4)+4*R*(L i*u i))
  have hz : Tendsto z f (𝓝 0) := by
    simpa using ((hd.const_mul a).add (hS.const_mul b)).const_mul (R^3)
  have hy : Tendsto y f (𝓝 0) := by
    simpa using hp.add (((hL.const_mul (16*R+4)).add (hu.const_mul (4*R))).const_mul (R^3))
  intro ε hε
  have h := (hz.abs.add hy.abs).eventually (gt_mem_nhds (show |(0:ℝ)|+|0| < ε by simpa))
  filter_upwards [hB,h] with i hi hi'
  have he : 16/P i^4+R^3*E i = z i*B i+y i := by
    unfold E z y a b
    rw [hi.2]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hb : 1 ≤ |B i| := hi.1.trans (le_abs_self _)
  change |z i| + |y i| < ε at hi'
  nlinarith [mul_le_mul_of_nonneg_right hi'.le (abs_nonneg (B i)),abs_nonneg (y i)]

end Window.Pairs
