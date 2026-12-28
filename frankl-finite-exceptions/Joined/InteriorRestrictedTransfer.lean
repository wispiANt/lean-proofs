module

public import Joined.InteriorProjectionAverage

@[expose] public section

open Finset
open scoped BigOperators InnerProductSpace

namespace WindowSlices

/-- The restricted energy of a scalar eigenspace is controlled by the
restricted energy of its conditional projections. Cauchy–Schwarz is
taken over the entire experiment, including the random block choice. -/
theorem restricted_energy_transfer {G X : Type*} [Fintype G] [Fintype X]
    (f g : G → X → ℝ) {M ρ B : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hf : (𝔼 e, 𝔼 x, (f e x)^2) = M)
    (hg : (𝔼 e, 𝔼 x, (g e x)^2) ≤ B)
    (hpair : ρ * M = (𝔼 e, 𝔼 x, f e x * g e x)) :
    M ≤ B / ρ^2 := by
  classical
  have hp (v : G × X → ℝ) : (𝔼 y, v y) = 𝔼 e, 𝔼 x, v (e,x) := by
    simp only [expect_eq_sum_div_card,card_univ,Fintype.card_prod,Nat.cast_mul,
      Fintype.sum_prod_type,sum_div,div_div]
    rw [mul_comm]
  have h := expect_mul_sq_le_sq_mul_sq (univ : Finset (G × X))
    (fun z => f z.1 z.2) (fun z => g z.1 z.2)
  rw [hp,hp,hp,hf,← hpair] at h
  have hh : (ρ * M)^2 ≤ M * B := h.trans (mul_le_mul_of_nonneg_left hg hM)
  apply (le_div_iff₀ (sq_pos_of_pos hρ)).2
  rcases hM.eq_or_lt with hzero | hpos
  · have hB : 0 ≤ B :=
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _).trans hg
    simpa [← hzero] using hB
  · apply le_of_mul_le_mul_right _ hpos
    convert hh using 1 <;> ring

theorem uniform_power_jensen {G : Type*} [Fintype G] [Nonempty G]
    (f : G → ℝ) (hf : ∀ g, 0 ≤ f g) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (𝔼 g, (f g)^c) ≤ (𝔼 g, f g)^c := by
  let w (_ : G) : ℝ := 1 / Fintype.card G
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hw : ∑ g, w g = 1 := by simp [w,hcard]
  have he (u : G → ℝ) : (𝔼 g, u g) = ∑ g, w g * u g := by
    simp [w,expect_eq_sum_div_card,← mul_sum,div_eq_inv_mul]
  rw [he,he]
  exact weighted_conditional_power w f (fun _ => by positivity) hf hw hc hc'

end WindowSlices
