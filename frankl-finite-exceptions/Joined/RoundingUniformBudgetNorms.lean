module

public import Joined.RoundingFieldBudget

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- The sum of the actual maximal drift envelopes has norm at most
the sum of the hidden deviations divided by the central part size.
The square budget additionally charges the number of fields and
the corrected outside addition margin. -/
theorem rounding_uniform_budget_norms {Ω J : Type*} [Fintype Ω] [Fintype J] [Nonempty Ω]
    (B C : J → Ω → ℝ) (d : J → ℝ) (n K β A : ℝ)
    (hn : 0 < n) (hK : 0 < K) (hβ : 0 < β) (hA : 0 ≤ A)
    (hB : ∀ j, Real.sqrt (𝔼 o : Ω, (B j o)^2) ≤ A*n*d j)
    (hC : ∀ j, Real.sqrt (𝔼 o : Ω, (C j o)^2) ≤ A*n*d j) :
    let p (o : Ω) := (∑ j, B j o)/(K*n)
    let q (o : Ω) := (Fintype.card J : ℝ)*
      (2*(∑ j, C j o)/(K*n)+2*(Fintype.card J : ℝ)/(β*K))
    Real.sqrt (𝔼 o : Ω, (p o)^2) ≤ A*(∑ j, d j)/K ∧
    Real.sqrt (𝔼 o : Ω, (q o)^2) ≤ (Fintype.card J : ℝ)*
      (2*A*(∑ j, d j)/K+2*(Fintype.card J : ℝ)/(β*K)) := by
  intro p q
  have hDen := mul_pos hK hn
  have hScale (s : ℝ) (hs : 0 ≤ s) (f : Ω → ℝ) :
      Real.sqrt (𝔼 o : Ω, (s*f o)^2) = s*Real.sqrt (𝔼 o : Ω, (f o)^2) := by
    simp only [mul_pow,← mul_expect,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs]
  have hInv : 0 ≤ (K*n)⁻¹ := inv_nonneg.mpr hDen.le
  have hInv2 : 0 ≤ 2/(K*n) := by positivity
  have hBudget : 0 ≤ 2*(Fintype.card J : ℝ)/(β*K) := by positivity
  have hB' : Real.sqrt (𝔼 o : Ω, (∑ j, B j o)^2) ≤ (A*n)*(∑ j, d j) := by
    simpa only [zero_add] using finite_field_envelope_norm B d (A*n) 0 (by positivity) (le_refl _) hB
  constructor
  · change Real.sqrt (𝔼 o : Ω, (p o)^2) ≤ _
    simp only [p,div_eq_inv_mul]
    rw [hScale _ hInv]
    exact (mul_le_mul_of_nonneg_left hB' hInv).trans_eq (by field_simp <;> ring)
  · have hEq (o : Ω) : q o = (Fintype.card J : ℝ)*
        (2*(Fintype.card J : ℝ)/(β*K)+∑ j, (2/(K*n))*C j o) := by
      unfold q
      rw [← mul_sum]
      ring
    simp only [hEq]
    rw [hScale _ (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hOne (j : J) : Real.sqrt (𝔼 o : Ω, ((2/(K*n))*C j o)^2) ≤ (2*A/K)*d j := by
      rw [hScale _ hInv2]
      exact (mul_le_mul_of_nonneg_left (hC j) hInv2).trans_eq (by field_simp <;> ring)
    have H := finite_field_envelope_norm (fun j o => (2/(K*n))*C j o) d (2*A/K)
      (2*(Fintype.card J : ℝ)/(β*K)) (by positivity) hBudget hOne
    exact H.trans_eq (by ring)

end WindowRanks
