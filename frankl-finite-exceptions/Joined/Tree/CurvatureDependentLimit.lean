module

public import Joined.Tree.CurvatureFinal
public import Joined.Window.Defs

@[expose] public section

open Finset Filter Window
open scoped BigOperators Topology

namespace WindowTree

variable {Ω : ℕ → Type*}

/-- The curvature Taylor error has the desired little-oh scale once
the normalized odd-score and projected residual errors vanish. -/
theorem curvature_dependent_limit_from_pairing_and_normal
    (S : (i : ℕ) → Finset (Ω i)) (w T Z : (i : ℕ) → Ω i → ℝ)
    (P M D m c eG eR : ℕ → ℝ) (C D₀ V₀ A₀ : ℝ)
    (hC : 0 ≤ C) (hD₀ : 0 ≤ D₀) (hV₀ : 0 ≤ V₀) (hA₀ : 0 ≤ A₀)
    (hscale : Tendsto (fun i => M i/P i) atTop (𝓝 0))
    (hG : Tendsto (fun i => eG i/D i) atTop (𝓝 0))
    (hR : Tendsto (fun i => eR i/D i) atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, 0 < P i ∧ 0 ≤ M i ∧ 0 < D i ∧
      |m i| ≤ D i ∧ D i ≤ D₀*M i ∧ 0 ≤ c i ∧ c i ≤ C ∧
      (∀ x ∈ S i, 0 ≤ w i x) ∧ (∑ x ∈ S i, w i x) = 1 ∧
      |P i*(∑ x ∈ S i, w i x*originPrimitive (curvaturePhi (c i)) (Z i x/P i))| ≤ eG i ∧
      |∑ x ∈ S i, w i x*((T i x-m i-Z i x)*curvaturePhi (c i) (Z i x/P i))| ≤ eR i ∧
      (∑ x ∈ S i, w i x*(Z i x/P i)^2) ≤ V₀*(M i/P i)^2 ∧
      (∑ x ∈ S i, w i x*(T i x-Z i x)^2) ≤ A₀*(M i*D i+(m i)^2)) :
    LittleO (fun i => P i*(∑ x ∈ S i,
      w i x*originPrimitive (curvaturePhi (c i)) (T i x/P i))-m i) D := by
  let E (i : ℕ) := eG i/D i + eR i/D i + (C*V₀/2)*(M i/P i)^2 +
    ((C+2)*A₀*(1+D₀))*(M i/P i)
  have hE : Tendsto E atTop (𝓝 0) := by
    dsimp [E]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,add_zero] using
      (((hG.add hR).add ((hscale.pow 2).const_mul (C*V₀/2))).add
        (hscale.const_mul ((C+2)*A₀*(1+D₀))))
  intro ε hε
  have hε' := (tendsto_order.mp hE).2 ε hε
  filter_upwards [h,hε'] with i ⟨hP,hM,hD,hm,hDi,hci,hc,hw,hn,hg,hr,hv,ha⟩ he
  rw [abs_of_nonneg hD.le]
  have ht := gaussian_curvature_mean_bound (S i) (w i) (T i) (Z i) (P i) (m i) (c i)
    (eG i) (eR i) (V₀*(M i/P i)^2) (A₀*(M i*D i+(m i)^2)) hP hci hw hn hg hr hv ha
  apply (div_le_iff₀ hD).mp
  refine (div_le_div_of_nonneg_right ht hD.le).trans ?_
  have ht₁ : |m i| *(c i*(V₀*(M i/P i)^2)/2)/D i ≤ (C*V₀/2)*(M i/P i)^2 := by
    have hh : 0 ≤ V₀*(M i/P i)^2/2 := by positivity
    have hcm := mul_le_mul hm hc hci hD.le
    apply (div_le_iff₀ hD).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hcm hh]
  have ht₂ : ((c i+2)/P i)*(A₀*(M i*D i+(m i)^2))/D i ≤
      ((C+2)*A₀*(1+D₀))*(M i/P i) := by
    have hz : m i^2 ≤ (D i)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hm 2
    have hb : (m i)^2 ≤ D₀*M i*D i := hz.trans (by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hDi hD.le)
    have hM' : M i*D i+(m i)^2 ≤ (1+D₀)*(M i*D i) := by linarith only [hb]
    apply (div_le_iff₀ hD).mpr
    calc
      _ ≤ ((C+2)/P i)*(A₀*((1+D₀)*(M i*D i))) :=
        mul_le_mul (div_le_div_of_nonneg_right (by linarith only [hc]) hP.le)
          (mul_le_mul_of_nonneg_left hM' hA₀) (by positivity) (by positivity)
      _ = _ := by ring
  simp only [add_div]
  simpa only [add_div] using (add_le_add (add_le_add_right ht₁ _) ht₂).trans he.le

end WindowTree
