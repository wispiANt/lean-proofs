module

public import Joined.SparseNormalization
public import Joined.SparseProfileError
public import Joined.SparseTailMoment

@[expose] public section

/-! Absolute comparison of truncated Gaussian lattice profiles (§3.1). -/

open Finset

noncomputable section

namespace Diffuse

private theorem splitGaussian_lattice_summable (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 < δ) :
    Summable (fun j : ℕ => splitGaussianKernel (a+δ*j)) := by
  have h := (split_gaussian_gap_summable a δ 2 ha hδ (by norm_num)).mul_left (splitGaussianKernel a)
  convert h using 1
  ext j
  rw [splitGaussianKernel, splitGaussianKernel, ← Real.exp_add]
  congr 1
  ring

private theorem splitGaussian_core_omitted (s : Finset ℕ) (a δ T : ℝ)
    (ha : 0 ≤ a) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hs : ∀ j ∉ s, T ≤ a+δ*j) :
    let G (j : ℕ) := splitGaussianKernel (a+δ*j)
    let H (j : ℕ) := splitGaussianKernel ((a+δ*j)/Real.sqrt 2)
    (∑' j, G j) - ∑ j ∈ s, G j ≤ Real.exp (-(T^2/4)) * ∑' j, H j := by
  intro G H
  have hG : Summable G := splitGaussian_lattice_summable a δ ha hδ
  have hH : Summable H := by
    have hk := splitGaussian_lattice_summable (a/Real.sqrt 2) (δ/Real.sqrt 2)
      (by positivity) (by positivity)
    simpa only [H, ← add_div, div_mul_eq_mul_div] using hk
  have he := hG.sum_add_tsum_compl (s := s)
  rw [show (∑' j, G j) - (∑ j ∈ s, G j) =
      ∑' j : ↑(↑s : Set ℕ)ᶜ, G j.1 by rw [← he, add_sub_cancel_left]]
  rw [← tsum_mul_left]
  refine (hG.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun j _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) ?_ (hH.mul_left _)
  intro j
  have hq := pow_le_pow_left₀ hT (hs j.1 j.2) 2
  dsimp [G,H]
  rw [splitGaussianKernel, splitGaussianKernel, ← Real.exp_add, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.exp_le_exp.mpr
  linarith

/-- The absolute aggregate core error, including the omitted tail, is
controlled by the lattice sum of a Gaussian with twice the variance. -/
theorem split_absolute_core_mass (s : Finset ℕ) (a δ T ε A : ℝ)
    (ha : 0 ≤ a) (hδ : 0 < δ) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hs : ∀ j ∉ s, T ≤ a+δ*j) (E : ℕ → ℝ)
    (hE : ∀ j ∈ s, |E j| ≤ ε*(1+|a+δ*j|^3) ∧ |E j| ≤ A + (a+δ*j)^2/8) :
    |(∑ j ∈ s, Real.exp (-((a+δ*j)^2/2)+E j)) -
      (∑' j : ℕ, splitGaussianKernel (a+δ*j))| ≤
        (130*ε*Real.exp A + Real.exp (-(T^2/4))) *
          ∑' j : ℕ, splitGaussianKernel ((a+δ*j)/Real.sqrt 2) := by
  let G (j : ℕ) := splitGaussianKernel (a+δ*j)
  let H (j : ℕ) := splitGaussianKernel ((a+δ*j)/Real.sqrt 2)
  let P (j : ℕ) := Real.exp (-((a+δ*j)^2/2)+E j)
  have hG : Summable G := splitGaussian_lattice_summable a δ ha hδ
  have hH : Summable H := by
    have hk := splitGaussian_lattice_summable (a/Real.sqrt 2) (δ/Real.sqrt 2)
      (by positivity) (by positivity)
    simpa only [H, ← add_div, div_mul_eq_mul_div] using hk
  have htail : 0 ≤ (∑' j, G j) - ∑ j ∈ s, G j :=
    sub_nonneg.mpr (hG.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _))
  have hcore : |∑ j ∈ s, (P j-G j)| ≤ (130*ε*Real.exp A)*(∑' j, H j) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ s, (130*ε*Real.exp A)*H j :=
        sum_le_sum (fun j hj => split_profile_exp_error _ _ _ _ hε (hE j hj).1 (hE j hj).2)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hH.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)) (by positivity)
  have hmiss := splitGaussian_core_omitted s a δ T ha hδ hT hs
  change |_ - (∑' j, G j)| ≤ _ * (∑' j, H j)
  rw [show (∑ j ∈ s, P j) - (∑' j, G j) =
    (∑ j ∈ s, (P j-G j)) - ((∑' j, G j) - (∑ j ∈ s, G j)) by rw [sum_sub_distrib]; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg htail, add_mul]
  exact add_le_add hcore hmiss

end Diffuse
