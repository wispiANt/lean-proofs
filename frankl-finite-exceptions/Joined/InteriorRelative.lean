module

public import Joined.InteriorRestricted

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowSlices

/-- The restricted linear score bound relative to the score's own squared
norm, in the range of fractions used by the random blocks. -/
theorem interior_restricted_linear_relative {α : Type*} [DecidableEq α]
    {I : Finset α} {k : ℕ} (hk : 0 < k) (hkI : k < I.card)
    (hfraction : (k : ℝ) / I.card ≤ 3/5)
    {D : Finset (Finset α)} (hD : D ⊆ I.powersetCard k)
    (c : α → ℝ) (hc : ∑ i ∈ I, c i = 0) :
    let δ := smean I k (interiorFamilyIndicator D)
    let Z (X : Finset α) := ∑ i ∈ X, c i
    smean I k (fun X => interiorFamilyIndicator (sliceInterior I k 1 D) X * (Z X)^2) ≤
      50 * Real.sqrt (Real.sqrt δ) * smean I k (fun X => (Z X)^2) := by
  classical
  let δ := smean I k (interiorFamilyIndicator D)
  let q := interiorFamilyIndicator (sliceInterior I k 1 D)
  let p : ℝ := (k : ℝ) / I.card
  let V : ℝ := p * ∑ i ∈ I, c i^2
  let Z (X : Finset α) := ∑ i ∈ X, c i
  have hM : (1 : ℝ) < I.card := by exact_mod_cast (by omega : 1 < I.card)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : 0 < p := div_pos hkR (by linarith)
  have hv : 0 ≤ V := mul_nonneg hp.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hsecond : 2/5 * V ≤ smean I k (fun X => (Z X)^2) := by
    have he : smean I k (fun X => (Z X)^2) =
        ((I.card-k : ℝ) / (I.card-1)) * V := by
      have h := smean_mul hkI.le hc c
      simp only [← sq] at h
      rw [h]
      unfold V p
      have hM₀ : (I.card : ℝ) ≠ 0 := by linarith
      have hM₁ : (I.card : ℝ)-1 ≠ 0 := by linarith
      field_simp [hM₀,hM₁]
      <;> ring
    rw [he]
    apply mul_le_mul_of_nonneg_right _ hv
    rw [le_div_iff₀ (by linarith)]
    have hf := (div_le_iff₀ (by linarith : (0:ℝ) < I.card)).mp hfraction
    linarith
  change smean I k (fun X => q X * (Z X)^2) ≤ _
  by_cases hV : V = 0
  · have hc0 : ∑ i ∈ I, c i^2 = 0 := (mul_eq_zero.mp hV).resolve_left hp.ne'
    have hc' (i : α) (hi : i ∈ I) : c i = 0 :=
      sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).mp hc0 i hi)
    have hzero (X : Finset α) (hX : X ⊆ I) : Z X = 0 :=
      sum_eq_zero fun i hi => hc' i (hX hi)
    rw [smean_congr (g := fun _ => 0) (fun X hX _ => by simp [hzero X hX]),
      smean_const hkI.le]
    exact mul_nonneg (by positivity) (smean_nonneg fun X _ _ => sq_nonneg (Z X))
  let σ := Real.sqrt V
  have hσ : 0 < σ := Real.sqrt_pos.2 (lt_of_le_of_ne hv (Ne.symm hV))
  have hσ2 : σ^2 = V := Real.sq_sqrt hv
  let b (i : α) := c i / σ
  have hb : ∑ i ∈ I, b i = 0 := by simp [b, ← sum_div, hc]
  have hbV : p * ∑ i ∈ I, b i^2 ≤ 1 := by
    simp only [b, div_pow, ← sum_div, ← mul_div_assoc, hσ2]
    exact (div_self hV).le
  have h := interior_restricted_linear hk hkI hD b hb hbV
  have he (X : Finset α) : q X * (Z X)^2 =
      V * (q X * (∑ i ∈ X, b i)^2) := by
    simp only [b, ← sum_div, Z, div_pow,hσ2]
    field_simp
  rw [smean_congr (fun X _ _ => he X), smean_mul_left]
  refine (mul_le_mul_of_nonneg_left h hv).trans ?_
  change V * (20 * Real.sqrt (Real.sqrt δ)) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hsecond
    (show 0 ≤ 50 * Real.sqrt (Real.sqrt δ) by positivity)]

end WindowSlices
