module

public import Threewise.Moments
import Mathlib.Tactic.Linarith

public section
namespace Threewise
open scoped BigOperators

variable {n p : ℕ}

private theorem marginal_mu_nonneg (B : Family n) (hb : 0 < dens B) (x : Cube n) :
    0 ≤ mu B x := by
  apply div_nonneg _ hb.le
  unfold ind
  split <;> norm_num

private theorem marginal_pow (he : Even p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ p ≤ 2 ^ p * (1 + (b - 1) ^ p) := by
  by_cases h : b ≤ 2
  · exact (pow_le_pow_left₀ ha (hab.trans h) p).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (he.pow_nonneg _)))
  · have h' : a ≤ 2 * (b - 1) := by linarith
    refine (pow_le_pow_left₀ ha h' p).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

private theorem marginal_upper (B : Family n) (hp : 100 ≤ p) (he : Even p)
    (fb : Flat p B) (hb : 0 < dens B) (f : Cube n → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hfb : ∀ x, f x ≤ mu B x) :
    moment p (conv f f) ≤ 4 ^ p := by
  let g := fun x => conv (mu B) (mu B) x - 1
  calc
    _ ≤ 𝔼 x, (2 : ℝ)^p * (1 + g x ^ p) := by
      apply Finset.expect_le_expect
      intro x _
      apply marginal_pow he
      · exact Finset.expect_nonneg fun y _ => mul_nonneg (hf y) (hf _)
      · exact Finset.expect_le_expect fun y _ =>
          mul_le_mul (hfb y) (hfb _) (hf _) (marginal_mu_nonneg B hb y)
    _ = 2^p * (1 + moment p g) := by
      rw [← Finset.mul_expect, Finset.expect_add_distrib, Fintype.expect_const]
      rfl
    _ ≤ 2^p * 2^p := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h : moment p g ≤ 1 :=
        le_trans fb (pow_le_one₀ (by norm_num) (by norm_num))
      have h2 : (2 : ℝ)^1 ≤ 2^p := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    _ = _ := by rw [← mul_pow]; norm_num

private theorem marginal_lower (C D : Family n) (he : Even p)
    (hd : (1/2:ℝ)^p ≤ dens D) (f : Cube n → ℝ) (hm : 1/2 ≤ 𝔼 y, f y)
    (hz : ∀ x ∈ D, ∀ y, f y * mu C (x+y) = 0) :
    (1/4:ℝ)^p ≤ moment p (conv f (fun x => mu C x - 1)) := by
  calc
    _ = (1/2:ℝ)^p * (1/2:ℝ)^p := by rw [← mul_pow]; norm_num
    _ ≤ dens D * (1/2:ℝ)^p := mul_le_mul_of_nonneg_right hd (by positivity)
    _ ≤ _ := by
      unfold dens
      rw [Finset.expect_mul]
      apply Finset.expect_le_expect
      intro x _
      by_cases hx : x ∈ D
      · have hc : conv f (fun x => mu C x - 1) x = -(𝔼 y, f y) := by
          unfold conv
          simp only [mul_sub, hz x hx, mul_one, zero_sub, Finset.expect_neg_distrib]
        rw [hc, he.neg_pow, ind, ite_eq_left hx, one_mul]
        exact pow_le_pow_left₀ (by norm_num) hm p
      · rw [ind, ite_eq_right hx, zero_mul]
        exact he.pow_nonneg _

theorem marginal {n p : ℕ}
    (B C D : Family n) (J : Finset (Fin n)) (t : Cube n) (hp : 100 ≤ p)
    (he : Even p) (fb : Flat p B) (fc : Flat p C) (hb : 0 < dens B)
    (hc : 0 < dens C) (hd : (1/2:ℝ)^p ≤ dens D) (herr : err (mu B) J t ≤ 1/10) :
    ∃ x ∈ D, ∃ y, fixBits J t y ∈ B ∧ x + y ∈ C := by
  let f := fun y => min (mu B y) (mu B (fixBits J t y))
  have hf : ∀ x, 0 ≤ f x := fun x =>
    le_min (marginal_mu_nonneg B hb x) (marginal_mu_nonneg B hb _)
  have hm : 1/2 ≤ 𝔼 y, f y := by
    calc
      _ ≤ (𝔼 y, mu B y) - err (mu B) J t := by rw [exp_mu_eq_one B hb]; linarith
      _ ≤ _ := by
        unfold err
        rw [← Finset.expect_sub_distrib]
        apply Finset.expect_le_expect
        intro y _
        exact le_min (sub_le_self _ (abs_nonneg _)) (by
          linarith [neg_le_abs (mu B (fixBits J t y) - mu B y)])
  by_contra h
  have hz : ∀ x ∈ D, ∀ y, f y * mu C (x+y) = 0 := by
    intro x hx y
    by_cases hy : fixBits J t y ∈ B
    · have hxy : x+y ∉ C := fun hxy => h ⟨x,hx,y,hy,hxy⟩
      simp [mu, ind, hxy]
    · have hzero : mu B (fixBits J t y) = 0 := by simp [mu, ind, hy]
      unfold f
      rw [hzero, min_eq_right (marginal_mu_nonneg B hb y), zero_mul]
  let w := fun x => mu C x - 1
  have hw : moment p (conv w w) ≤ (1/1024:ℝ)^p := by
    unfold w
    rw [conv_centered C hc]
    exact fc
  have hu := marginal_upper B hp he fb hb f hf (fun _ => min_le_left _ _)
  have hl := marginal_lower C D he hd f hm hz
  have bad : ((1/4:ℝ)^2)^p ≤ (4 * (1/1024:ℝ))^p := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hl 2).trans ((moment_conv_sq_le p f w).trans
      (mul_le_mul hu hw (Finset.expect_nonneg fun x _ => he.pow_nonneg _) (by positivity)))
  exact (not_lt_of_ge bad) (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))

end Threewise
