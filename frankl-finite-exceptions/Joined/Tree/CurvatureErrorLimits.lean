module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Joined.Tree.CurvatureScale
public import Joined.Window.Defs

@[expose] public section

open Filter Window
open scoped Topology

namespace WindowTree

/-- The scalar conditional-normal error vanishes after pairing
against the residual at its prescribed scale. -/
theorem curvature_conditional_error_limit (M P D Q A : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hscale : Tendsto (fun i => M i/P i) atTop (𝓝 0))
    (hQ : Tendsto (fun i => Q i/D i) atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, 0 ≤ M i ∧ 1 ≤ P i ∧ 1 ≤ D i ∧ 0 ≤ Q i ∧
      0 ≤ A i ∧ A i ≤ 2/P i ∧ D i ≤ C*M i) :
    Tendsto (fun i =>
      (Real.sqrt (M i*Q i/(P i)^2)+Q i/P i+A i*M i/P i+1/(P i)^2)*
        Real.sqrt (M i*D i)/D i) atTop (𝓝 0) := by
  let f (i : ℕ) := (Real.sqrt (M i*Q i/(P i)^2)+Q i/P i+A i*M i/P i+1/(P i)^2)*
      Real.sqrt (M i*D i)/D i
  let L (i : ℕ) := (M i/P i)*Real.sqrt (Q i/D i)+Real.sqrt C*(M i/P i)*(Q i/D i)+
      2*(M i/P i)*Real.sqrt (M i/P i)+Real.sqrt (M i/P i)
  have hlim : Tendsto L atTop (𝓝 0) := by
    have hs := hscale.sqrt
    have hq := hQ.sqrt
    dsimp only [L]
    simpa only [Real.sqrt_zero,mul_zero,zero_mul,add_zero] using
      (((hscale.mul hq).add ((hscale.const_mul (Real.sqrt C)).mul hQ)).add
        ((hscale.const_mul 2).mul hs)).add hs
  have hf : ∀ᶠ i in atTop, 0 ≤ f i ∧ f i ≤ L i := by
    filter_upwards [h] with i ⟨hM,hP,hD,hq,hAn,hA,hCD⟩
    have hP' : 0 < P i := zero_lt_one.trans_le hP
    have hD' : 0 < D i := zero_lt_one.trans_le hD
    have hsP : 1 ≤ Real.sqrt (P i) := by simpa using Real.sqrt_le_sqrt hP
    have hu : 1 ≤ P i*Real.sqrt (P i) := (one_mul (1 : ℝ)).symm ▸
      mul_le_mul hP hsP (by norm_num) hP'.le
    refine ⟨by dsimp only [f]; positivity,?_⟩
    refine (curvature_gaussian_error_scale (M i) (P i) (D i) (Q i) (A i) C
      hM hP hD hq hA hC hCD).trans ?_
    have hb : 0 ≤ 2*(M i/P i)*Real.sqrt (M i/P i) := by positivity
    have h₁ := div_le_self hb hsP
    have h₂ := div_le_self (Real.sqrt_nonneg (M i/P i)) hu
    exact add_le_add (add_le_add_right h₁ _) h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hf.mono fun _ hx => hx.1) (hf.mono fun _ hx => hx.2)

/-- The normalized algebraic error scales from both weighted
residuals, the normal comparison and the cutoff removal. -/
theorem curvature_weighted_residual_limit (M P K D W E : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hscale : Tendsto (fun i => M i/P i) atTop (𝓝 0))
    (hshort : Tendsto (fun i => (M i)^2/K i/D i) atTop (𝓝 0))
    (hnormal : Tendsto E atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, 0 < P i ∧ K i = (P i)^2 ∧ 0 < D i ∧
      |W i| ≤ C*((M i)^2/K i+(M i/P i)*D i+(M i)^2/K i*D i+E i*D i)) :
    LittleO W D := by
  let B (i : ℕ) := C*((M i)^2/K i/D i+M i/P i+(M i/P i)^2+E i)
  have hB : Tendsto B atTop (𝓝 0) := by
    dsimp only [B]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,add_zero] using
      (((hshort.add hscale).add (hscale.pow 2)).add hnormal).const_mul C
  intro ε hε
  filter_upwards [h,(tendsto_order.mp hB).2 ε hε] with i ⟨hP,hK,hD,hw⟩ hsmall
  rw [abs_of_pos hD]
  have he : C*((M i)^2/K i+(M i/P i)*D i+(M i)^2/K i*D i+E i*D i) = B i*D i := by
    dsimp only [B]
    rw [hK]
    field_simp
    <;> ring
  exact hw.trans (he ▸ (mul_le_mul_of_nonneg_right hsmall.le hD.le))

end WindowTree
