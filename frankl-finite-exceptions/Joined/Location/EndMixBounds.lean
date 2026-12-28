module

public import Mathlib.Analysis.MeanInequalities
public import Joined.LastTools.SliceNormal
public import Joined.Location.ProjectionRegression

@[expose] public section

namespace Location

open Finset LastTools

variable {α : Type*} [DecidableEq α]

private theorem abs_four (x : ℝ) : |x|^4 = x^4 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]


/-- Hölder bound for a mixture increment or an extreme-cell difference
with weights in the unit interval. -/
theorem slice_weighted_holder (M : Finset α) (k : ℕ) (w f : Finset α → ℝ)
    (p : ℝ) (hp : 1 ≤ p) (hw : ∀ X, 0 ≤ w X ∧ w X ≤ 1) :
    |smean M k (fun X => w X*f X)| ≤
      (smean M k w) ^ (1-p⁻¹) * (smean M k (fun X => |f X|^p)) ^ p⁻¹ := by
  have h : |smean M k (fun X => w X*f X)| ≤
      smean M k (fun X => w X*|f X|) := by
    have habs := abs_expect_le (M.powersetCard k) (fun X => w X*f X)
    change |smean M k (fun X => w X*f X)| ≤ smean M k (fun X => |w X*f X|) at habs
    simpa only [abs_mul,abs_of_nonneg (hw _).1] using habs
  have hH := Real.compact_inner_le_weight_mul_Lp_of_nonneg
    (M.powersetCard k) hp (fun X => (hw X).1) (fun X => abs_nonneg (f X))
  change smean M k _ ≤ (smean M k w) ^ (1-p⁻¹) *
    (smean M k (fun X => w X*|f X|^p)) ^ p⁻¹ at hH
  refine h.trans (hH.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (smean_nonneg fun X _ _ => (hw X).1) _)
  refine Real.rpow_le_rpow
    (smean_nonneg fun X _ _ => mul_nonneg (hw X).1 (Real.rpow_nonneg (abs_nonneg _) _))
    (smean_mono fun X _ _ => mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) (hw X).2)
    (inv_nonneg.mpr (zero_le_one.trans hp))

/-- A uniform fourth-moment bound on a centered slice statistic whose
variance is at most one and whose coefficients are bounded by D. -/
theorem slice_unit_fourth_bound (M : Finset α) (k : ℕ) (hk₀ : 0 < k) (hk : k < M.card)
    (w : α → ℝ) (hw : ∑ x ∈ M, w x = 0)
    (hw₂ : vfac M k * ∑ x ∈ M, w x^2 ≤ 1)
    (D : ℝ) (hD : 0 ≤ D) (hwB : ∀ x ∈ M, |w x| ≤ D) (hdense : 2*k ≤ M.card) :
    smean M k (fun X => (∑ x ∈ X, w x)^4) ≤ momC 4 * (4+2*D^2) := by
  let V := (k:ℝ)/M.card * ∑ x ∈ M, w x^2
  let p := (k:ℝ)/M.card
  have hp : 0 < p := div_pos (by positivity) (by exact_mod_cast (show 0 < M.card by omega))
  have hN : (0:ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
  have hp₁ : p ≤ 1/2 := by
    dsimp only [p]
    rw [div_le_div_iff₀ hN (by norm_num)]
    rw [one_mul]
    exact_mod_cast (show k*2 ≤ M.card by omega)
  have hV : 0 ≤ V := mul_nonneg hp.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hV₁ : V ≤ 2 := by
    have h := (mul_le_mul_of_nonneg_right (vfac_ge hk₀ hk)
      (sum_nonneg (s := M) (f := fun i => (w i)^2) fun _ _ => sq_nonneg _)).trans hw₂
    change p*(1-p)*(∑ x ∈ M, w x^2) ≤ 1 at h
    have hh := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-p by linarith)
      (mul_nonneg hp.le (sum_nonneg (s := M) (f := fun i => (w i)^2) fun _ _ => sq_nonneg _))
    dsimp only [V]
    nlinarith only [h,hh]
  have h := smean_abs_rpow hk.le hw hD hwB (s := 4) (by norm_num)
  rw [show (4:ℝ)-2 = (2:ℝ) by norm_num] at h
  simp only [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, abs_four] at h
  change _ ≤ momC 4 * ((√V)^4 + V*D^2) at h
  have hsq : (√V)^4 ≤ 4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hV]
    nlinarith only [sq_nonneg (V-2), mul_nonneg hV (sub_nonneg.mpr hV₁)]
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add hsq (mul_le_mul_of_nonneg_right hV₁ (sq_nonneg D))) (momC_pos 4).le)

/-- Finite mixture-projection comparison, with the fourth moment left
explicit. It gives the exponent `y^(3/2)` after squaring Hölder's estimate. -/
theorem mixture_orthogonal_pair_sq (M : Finset α) (k : ℕ) (f g H : Finset α → ℝ)
    (w : α → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (hdiff : ∀ X, 0 ≤ g X-f X ∧ g X-f X ≤ 1)
    (hF : smean M k (fun X => f X*∑ x ∈ X, w x) = 0)
    (hH : (smean M k (fun X => H X*∑ x ∈ X, w x))^2 ≤ E) :
    (smean M k (fun X => (g X-H X)*∑ x ∈ X, w x))^2 ≤
      2*E + 2*(smean M k (fun X => g X-f X))^(3/2 : ℝ) *
        (smean M k (fun X => (∑ x ∈ X, w x)^4))^(1/2 : ℝ) := by
  let S (X : Finset α) := ∑ x ∈ X, w x
  let Y := smean M k (fun X => g X-f X)
  let F := smean M k (fun X => (S X)^4)
  let a := smean M k (fun X => H X*S X)
  let b := smean M k (fun X => (g X-f X)*S X)
  have hY : 0 ≤ Y := smean_nonneg fun X _ _ => (hdiff X).1
  have hF₀ : 0 ≤ F := smean_nonneg fun _ _ _ => by positivity
  have hb := slice_weighted_holder M k (fun X => g X-f X) S 4 (by norm_num) hdiff
  simp only [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,abs_four] at hb
  norm_num at hb
  have hb' : b^2 ≤ Y^(3/2 : ℝ)*F^(1/2 : ℝ) := by
    rw [← sq_abs b]
    have h := (sq_le_sq₀ (abs_nonneg b) (by positivity :
      0 ≤ Y^(3/4 : ℝ)*F^(1/4 : ℝ))).2 hb
    rw [mul_pow,← Real.rpow_mul_natCast hY,← Real.rpow_mul_natCast hF₀] at h
    norm_num at h
    simpa only [sq_abs] using h
  have he : smean M k (fun X => (g X-H X)*S X) = b-a := by
    simp_rw [b,a,sub_mul,smean_sub]
    linarith only [hF]
  rw [he]
  change a^2 ≤ E at hH
  nlinarith only [hb',hH,sq_nonneg (a+b)]

end Location
