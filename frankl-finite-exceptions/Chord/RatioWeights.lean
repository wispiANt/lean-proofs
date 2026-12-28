module

public import Chord.RatioSecant
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Set

namespace Chord

private noncomputable def normalizedWeight (m : ℕ) (a c t : ℝ) : ℝ :=
  ((1+c*t)/(1+a*t))^(m+1)

private noncomputable def normalizedWeightDerivative (m : ℕ) (a c t : ℝ) : ℝ :=
  (m+1 : ℕ)*(c-a)*(1+c*t)^m/(1+a*t)^(m+2)

private theorem normalizedWeight_hasDerivAt (m : ℕ) {a c t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) :
    HasDerivAt (normalizedWeight m a c) (normalizedWeightDerivative m a c t) t := by
  have H : 0 < 1+a*t := by positivity
  have h₁ : HasDerivAt (fun z : ℝ => 1+c*z) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add 1
  have h₂ : HasDerivAt (fun z : ℝ => 1+a*z) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).const_add 1
  convert ((h₁.div h₂ H.ne').pow (m+1)) using 1
  · rfl
  · simp only [normalizedWeightDerivative, Pi.div_apply,
      div_pow, pow_add (1+a*t) m 2]
    field_simp
    rw [Nat.add_sub_cancel]
    ring

private theorem normalizedWeight_derivative_ratio {m : ℕ} {a b c t : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (ht : 0 ≤ t) :
    normalizedWeightDerivative m a c t / normalizedWeightDerivative m b c t =
      ((c-a)/(c-b))*((1+b*t)/(1+a*t))^(m+2) := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hc : 0 ≤ c := hb.trans hbc.le
  have hA : 0 < 1+a*t := by positivity
  have hB : 0 < 1+b*t := by positivity
  have hC : 0 < 1+c*t := by positivity
  have hM : (0 : ℝ) < (m+1 : ℕ) := by positivity
  unfold normalizedWeightDerivative
  rw [div_pow]
  field_simp [hA.ne',hB.ne',hC.ne',hM.ne',(sub_pos.mpr hbc).ne']

theorem three_binomial_weight_coefficients (m : ℕ) {a b c l u : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hl : 0 ≤ l) (hlu : l < u) :
    ∃ c₁ > (0 : ℝ), ∃ c₃ > (0 : ℝ), ∀ t ≥ 0,
      0 ≤ ((t-l)*(t-u)) * (c₁/(1+a*t)^(m+1) + c₃/(1+c*t)^(m+1) - 1/(1+b*t)^(m+1)) := by
  let f := normalizedWeight m a c
  let g := normalizedWeight m b c
  let f' := normalizedWeightDerivative m a c
  let g' := normalizedWeightDerivative m b c
  have hb : 0 ≤ b := ha.trans hab.le
  have hc : 0 ≤ c := hb.trans hbc.le
  have hfd : ∀ t ∈ Ici 0, HasDerivAt f (f' t) t :=
    fun t ht => normalizedWeight_hasDerivAt m ha ht
  have hgd : ∀ t ∈ Ici 0, HasDerivAt g (g' t) t :=
    fun t ht => normalizedWeight_hasDerivAt m hb ht
  have hfp (t : ℝ) (ht : 0 ≤ t) : 0 < f' t := by
    unfold f' normalizedWeightDerivative
    have h : 0 < c-a := sub_pos.mpr (hab.trans hbc)
    positivity
  have hgp (t : ℝ) (ht : 0 ≤ t) : 0 < g' t := by
    unfold g' normalizedWeightDerivative
    have h : 0 < c-b := sub_pos.mpr hbc
    positivity
  have hratio : StrictMonoOn (fun t => f' t/g' t) (Ici 0) := by
    intro s hs t ht hst
    change 0 ≤ s at hs
    change 0 ≤ t at ht
    dsimp only [f',g']
    rw [normalizedWeight_derivative_ratio ha hab hbc hs,normalizedWeight_derivative_ratio ha hab hbc ht]
    have hS : 0 < 1+a*s := by positivity
    have hT : 0 < 1+a*t := by positivity
    have h : (1+b*s)/(1+a*s) < (1+b*t)/(1+a*t) := by
      apply (div_lt_div_iff₀ hS hT).mpr
      nlinarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hst)]
    have h₀ : 0 ≤ (1+b*s)/(1+a*s) := by positivity
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h h₀ (by omega))
      (div_pos (sub_pos.mpr (hab.trans hbc)) (sub_pos.mpr hbc))
  have hmono (j j' : ℝ → ℝ) (hD : ∀ t ∈ Ici 0, HasDerivAt j (j' t) t)
      (hJ : ∀ t, 0 ≤ t → 0 < j' t) : StrictMonoOn j (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t ht => (hD t ht).continuousAt.continuousWithinAt
    · intro t ht
      have h := interior_subset ht
      rw [(hD t h).deriv]
      exact hJ t h
  have hpos (t : ℝ) (ht : t ∈ Ici 0) : 0 < g t := by
    change 0 ≤ t at ht
    unfold g normalizedWeight
    positivity
  have hleft : f l/g l < f' l/g' l := by
    have hA : 0 < 1+a*l := by positivity
    have hB : 0 < 1+b*l := by positivity
    have hC : 0 < 1+c*l := by positivity
    have hR : 0 < (1+b*l)/(1+a*l) := by positivity
    have he : f l/g l = ((1+b*l)/(1+a*l))^(m+1) := by
      dsimp [f,g,normalizedWeight]
      simp only [div_pow]
      field_simp [hA.ne',hB.ne',hC.ne']
    rw [he, normalizedWeight_derivative_ratio ha hab hbc hl]
    conv_rhs => rw [show m+2 = (m+1)+1 by omega, pow_succ]
    have h₁ : 1 ≤ (1+b*l)/(1+a*l) := (le_div_iff₀ hA).mpr
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hab.le) hl])
    have h₂ : 1 < (c-a)/(c-b) := (lt_div_iff₀ (sub_pos.mpr hbc)).mpr (by linarith)
    have h : 1 < ((c-a)/(c-b))*((1+b*l)/(1+a*l)) := by
      exact h₂.trans_le (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans h₂.le))
    convert (mul_lt_mul_of_pos_left h (pow_pos hR (m+1))) using 1 <;> ring
  obtain ⟨c₁,hc₁,c₃,hc₃,h⟩ := three_weight_coefficients (convex_Ici 0) hfd hgd hratio hgp
    hpos (hmono f f' hfd hfp) (hmono g g' hgd hgp) hl (hl.trans hlu.le) hlu hleft
  refine ⟨c₁,hc₁,c₃,hc₃,fun t ht => ?_⟩
  have hA : 0 < 1+a*t := by positivity
  have hB : 0 < 1+b*t := by positivity
  have hC : 0 < 1+c*t := by positivity
  have he (j : ℝ) :
      normalizedWeight m j c t = (1+c*t)^(m+1)/(1+j*t)^(m+1) := by
    exact div_pow _ _ _
  have ht' := h t ht
  change 0 ≤ ((t-l)*(t-u)) * (c₁*normalizedWeight m a c t+c₃-normalizedWeight m b c t) at ht'
  rw [he,he] at ht'
  apply nonneg_of_mul_nonneg_right _ (pow_pos hC (m+1))
  convert ht' using 1
  simp only [div_eq_mul_inv]
  field_simp [hA.ne',hB.ne',hC.ne']

end Chord
