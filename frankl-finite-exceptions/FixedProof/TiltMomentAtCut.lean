module

public import FixedProof.TiltDensityMoment
public import FixedProof.Greedy.TiltB

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last
open LastTools

private theorem abs_log_of_lower {x ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : ε ≤ x) :
    |Real.log x| ≤ |x - 1| / ε := by
  have xp := hε.trans_le hx
  rcases le_total x 1 with h | h
  · rw [abs_of_nonpos (Real.log_nonpos xp.le h), abs_of_nonpos (sub_nonpos.mpr h)]
    have le : -Real.log x ≤ (1 - x) / x := by
      have e := Real.one_sub_inv_le_log_of_pos xp
      have eq : (1 - x) / x = x⁻¹ - 1 := by field_simp
      rw [eq]
      linarith
    exact le.trans (by rw [neg_sub]; exact div_le_div_of_nonneg_left (sub_nonneg.mpr h) hε hx)
  · rw [abs_of_nonneg (Real.log_nonneg h), abs_of_nonneg (sub_nonneg.mpr h)]
    exact (Real.log_le_sub_one_of_pos xp).trans
      (le_div_iff₀ hε |>.2 (mul_le_of_le_one_right (sub_nonneg.mpr h) hε1))

private theorem side_density_second {n m : ℕ} (I : Finset (Fin n)) (hI : I.Nonempty)
    {k : ℕ} (hk : k ≤ I.card) (φ : Fin n → ℝ) {ε C : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (weight : ∀ x ∈ I, ε ≤ wt m φ x)
    (cap : ∀ x ∈ I, |φ x| ≤ C) :
    smean I k (fun X => Greedy.dens I (wt m φ) k X ^ 2) ≤
      Real.exp (4 * ((k : ℝ) / I.card * (normSq φ / ε ^ 2)) * Real.exp (4 * C / ε)) := by
  let v := fun x => Real.log (wt m φ x)
  let μ := (∑ x ∈ I, v x) / (I.card : ℝ)
  let ℓ := fun x => v x - μ
  have hcard : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  have id : (I.card : ℝ) * μ = ∑ x ∈ I, v x := by
    dsimp [μ]
    field_simp
  have center : ∑ x ∈ I, ℓ x = 0 := by
    simp only [ℓ, sum_sub_distrib, sum_const, nsmul_eq_mul, id, sub_self]
  have vabs : ∀ x ∈ I, |v x| ≤ |φ x| / ε := by
    intro x hx
    have eq : |wt m φ x - 1| = |φ x| := by
      rw [← Real.sqrt_sq_eq_abs, wt_sq, Real.sqrt_sq_eq_abs]
    exact (abs_log_of_lower hε hε1 (weight x hx)).trans_eq (by rw [eq])
  have μcap : |μ| ≤ C / ε := by
    dsimp [μ]
    rw [abs_div, abs_of_pos hcard, div_le_iff₀ hcard]
    calc
      _ ≤ ∑ x ∈ I, |v x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ I, C / ε := sum_le_sum fun x hx =>
        (vabs x hx).trans (div_le_div_of_nonneg_right (cap x hx) hε.le)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have ℓcap : ∀ x ∈ I, |ℓ x| ≤ 2 * C / ε := by
    intro x hx
    have a := (vabs x hx).trans (div_le_div_of_nonneg_right (cap x hx) hε.le)
    exact (abs_sub_le (v x) 0 μ).trans (by rw [sub_zero, zero_sub, abs_neg, mul_div_assoc]; linarith only [a, μcap])
  have ss : ∑ x ∈ I, ℓ x ^ 2 ≤ normSq φ / ε ^ 2 := by
    have eq : ∑ x ∈ I, ℓ x ^ 2 = (∑ x ∈ I, v x ^ 2) - (I.card : ℝ) * μ ^ 2 := by
      calc
        _ = ∑ x ∈ I, (v x ^ 2 - v x * (2 * μ) + μ ^ 2) :=
          sum_congr rfl fun x _ => by dsimp [ℓ]; ring
        _ = _ := by
          rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, ← id]
          ring
    rw [eq]
    have a : ∑ x ∈ I, v x ^ 2 ≤ (∑ x ∈ I, φ x ^ 2) / ε ^ 2 := by
      rw [Finset.sum_div]
      apply sum_le_sum
      intro x hx
      have e := pow_le_pow_left₀ (abs_nonneg _) (vabs x hx) 2
      simpa only [sq_abs, div_pow] using e
    have b := div_le_div_of_nonneg_right
      (show ∑ x ∈ I, φ x ^ 2 ≤ normSq φ from
        sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (sq_nonneg ε)
    exact (sub_le_self _ (mul_nonneg hcard.le (sq_nonneg _))).trans (a.trans b)
  have H := Greedy.density_second_of_logs I hk (wt m φ) ℓ (μ := μ)
    (fun x hx => by dsimp [ℓ, v]; rw [sub_add_cancel, Real.exp_log (hε.trans_le (weight x hx))])
    center ℓcap
  refine H.trans (Real.exp_le_exp.mpr ?_)
  rw [show 2 * (2 * C / ε) = 4 * C / ε by ring]
  gcongr

/-- The full designation likelihood of the cut has bounded second moment
when both side samples fit and the tilt is bounded above and below.
The exponent is proportional to the sum of the two sample fractions. -/
theorem tilt_second_moment {n m t u : ℕ} (φ : Fin n → ℝ) {ε C : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (weight : ∀ x, ε ≤ wt m φ x)
    (cap : ∀ x, |φ x| ≤ C)
    (ip : (inside n m).Nonempty) (op : ((inside n m)ᶜ).Nonempty)
    (hi : holes n m t ⊆ inside n m) (ho : reps n (u + t - 1) ⊆ (inside n m)ᶜ)
    (ci : (holes n m t).card = t - 1) (co : (reps n (u + t - 1)).card = u + t - 1) :
    dmean n m t u (fun H R => tilt n m t u φ H R ^ 2) (fun _ => 1) ≤
      Real.exp (4 * (((t - 1 : ℕ) : ℝ) / (inside n m).card +
        ((u + t - 1 : ℕ) : ℝ) / ((inside n m)ᶜ).card) *
        (normSq φ / ε ^ 2) * Real.exp (4 * C / ε)) := by
  let f := fun X => Greedy.dens (inside n m) (wt m φ) (t - 1) X ^ 2
  let g := fun X => Greedy.dens (inside n m)ᶜ (wt m φ) (u + t - 1) X ^ 2
  unfold dmean tilt
  simp only [mul_one, mul_pow]
  change avg n m (fun σ => f (σ • holes n m t) * g (σ • reps n (u + t - 1))) ≤ _
  rw [avg_indep hi ho, avg_side (.inl rfl) hi f, avg_side (.inr rfl) ho g, ci, co]
  change smean (inside n m) (t - 1) f * smean (inside n m)ᶜ (u + t - 1) g ≤ _
  have ki : t - 1 ≤ (inside n m).card := ci ▸ card_le_card hi
  have ko : u + t - 1 ≤ ((inside n m)ᶜ).card := co ▸ card_le_card ho
  have a := side_density_second (m := m) (inside n m) ip ki φ hε hε1
    (fun x _ => weight x) (fun x _ => cap x)
  have b := side_density_second (m := m) (inside n m)ᶜ op ko φ hε hε1
    (fun x _ => weight x) (fun x _ => cap x)
  exact (mul_le_mul a b (expect_nonneg fun _ _ => sq_nonneg _) (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

end Last
