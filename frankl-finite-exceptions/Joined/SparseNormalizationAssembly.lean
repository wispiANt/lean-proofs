module

public import Joined.SparseCoreMass

@[expose] public section

/-! Joining both truncated Gaussian profiles at the centre of the split. -/

open Finset

noncomputable section

namespace Diffuse

/-- The Gaussian-weighted error from both sides is bounded by a
uniform constant times the mesh, cubic-coefficient and cutoff errors. -/
theorem split_core_normalization_error (s t : Finset ℕ) (a b δ T ε A : ℝ)
    (ha : 0 ≤ a ∧ a ≤ δ) (hb : 0 ≤ b ∧ b ≤ δ) (hδ : 0 < δ ∧ δ ≤ 1)
    (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hs : ∀ j ∉ s, T ≤ a+δ*j) (ht : ∀ j ∉ t, T ≤ b+δ*j)
    (E F : ℕ → ℝ)
    (hE : ∀ j ∈ s, |E j| ≤ ε*(1+|a+δ*j|^3) ∧ |E j| ≤ A+(a+δ*j)^2/8)
    (hF : ∀ j ∈ t, |F j| ≤ ε*(1+|b+δ*j|^3) ∧ |F j| ≤ A+(b+δ*j)^2/8) :
    let Z := Real.sqrt (2*Real.pi)
    let C := 2+2*Real.exp (3/2)*Z
    let m := δ*((∑ j ∈ s, Real.exp (-((a+δ*j)^2/2)+E j)) +
      ∑ j ∈ t, Real.exp (-((b+δ*j)^2/2)+F j))
    |m-Z| ≤ C*δ + (130*ε*Real.exp A+Real.exp (-(T^2/4)))*(Real.sqrt 2*Z+C) := by
  intro Z C m
  let q := Real.sqrt 2
  let u := δ/q
  let P (x : ℝ) (V : ℕ → ℝ) (S : Finset ℕ) :=
    ∑ j ∈ S, Real.exp (-((x+δ*j)^2/2)+V j)
  let G (x : ℝ) := ∑' j : ℕ, splitGaussianKernel (x+δ*j)
  let H (x : ℝ) := ∑' j : ℕ, splitGaussianKernel ((x+δ*j)/q)
  let R := 130*ε*Real.exp A+Real.exp (-(T^2/4))
  have hq : 0 < q := Real.sqrt_pos.mpr (by norm_num)
  have hq₁ : 1 ≤ q := Real.le_sqrt_of_sq_le (by norm_num)
  have hu : 0 < u := div_pos hδ.1 hq
  have hu₁ : u ≤ 1 := (div_le_one hq).mpr (hδ.2.trans hq₁)
  have hA (x : ℝ) (hx : 0 ≤ x ∧ x ≤ δ) : 0 ≤ x/q ∧ x/q ≤ u :=
    ⟨div_nonneg hx.1 hq.le,div_le_div_of_nonneg_right hx.2 hq.le⟩
  have hH : δ*(H a+H b) ≤ q*Z+C := by
    have h := (abs_le.mp (splitGaussian_two_halves (a/q) (b/q) u hu (hA a ha) (hA b hb) hu₁)).2
    change u * (∑' j : ℕ, splitGaussianKernel (a/q+u*j)) +
      u * (∑' j : ℕ, splitGaussianKernel (b/q+u*j)) - Z ≤
        2*u+2*Real.exp (3/2)*u*Z at h
    have he (x : ℝ) (j : ℕ) : x/q+u*j = (x+δ*j)/q := by
      dsimp [u]
      ring
    simp_rw [he] at h
    change u*H a+u*H b-Z ≤ _ at h
    have he' : q*u = δ := by dsimp [u]; field_simp [hq.ne']
    have hC : 0 ≤ C := by dsimp [C,Z]; positivity
    have hr := mul_le_mul_of_nonneg_left h hq.le
    have he'' : 2*u+2*Real.exp (3/2)*u*Z = C*u := by dsimp [C]; ring
    rw [he''] at hr
    have hh := mul_le_mul_of_nonneg_left hδ.2 hC
    nlinarith only [hr,hh,congrArg (fun x => x*H a) he',congrArg (fun x => x*H b) he',
      congrArg (fun x => x*C) he']
  have hG := (splitGaussian_two_halves a b δ hδ.1 ha hb hδ.2)
  change |δ*G a+δ*G b-Z| ≤ 2*δ+2*Real.exp (3/2)*δ*Z at hG
  have hP : |m - (δ*G a+δ*G b)| ≤ R*(q*Z+C) := by
    have h₁ : |P a E s-G a| ≤ R*H a := split_absolute_core_mass s a δ T ε A
      ha.1 hδ.1 hT hε hs E hE
    have h₂ : |P b F t-G b| ≤ R*H b := split_absolute_core_mass t b δ T ε A
      hb.1 hδ.1 hT hε ht F hF
    have he : m-(δ*G a+δ*G b) = δ*((P a E s-G a)+(P b F t-G b)) := by
      change δ*(P a E s+P b F t)-(δ*G a+δ*G b) = _
      ring
    rw [he, abs_mul, abs_of_pos hδ.1]
    have hR : 0 ≤ R := by dsimp [R]; positivity
    calc
      _ ≤ δ*(R*H a+R*H b) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂)) hδ.1.le
      _ = R*(δ*(H a+H b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hH hR
  rw [show m-Z = (m-(δ*G a+δ*G b))+(δ*G a+δ*G b-Z) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hP hG).trans_eq ?_)
  dsimp only [C]
  ring

end Diffuse
