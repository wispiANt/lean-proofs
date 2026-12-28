module

public import Joined.Tree.CurvatureSliceMoments

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowTree

variable {α : Type*} [DecidableEq α]

/-- The normalized score of a uniform central row. -/
def sliceScore (c : α → ℝ) (X : Finset α) : ℝ := ∑ x ∈ X, c x

/-- Exact mean of the conditional half-union variance. Its coefficient
uses the actual sampling fraction on this part of the ground set. -/
theorem half_union_conditional_variance_mean (A : Finset α) (k : ℕ)
    (hk : 0 < k) (hkA : 2*k ≤ A.card) (c : α → ℝ)
    (hc : sliceScore c A = 0) :
    let σ2 := smean A k (fun X => (sliceScore c X)^2)
    let a := (k : ℝ)/(A.card-k)
    smean A (2*k) (fun U =>
      smean U k (fun X => (sliceScore c X-(1/2)*sliceScore c U)^2)) =
      ((1+a)/2)*σ2 := by
  intro σ2 a
  have hK : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hA : (2 : ℝ)*k ≤ A.card := by exact_mod_cast hkA
  have hM : (0 : ℝ) < A.card := by linarith
  have hM₁ : (A.card : ℝ)-1 ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hK₁ : (2 : ℝ)*k-1 ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hco : (A.card : ℝ)-k ≠ 0 := by linarith
  let B := ∑ x ∈ A, (c x)^2
  let γ : ℝ := (k : ℝ)*k/((2*k)*(2*k-1))
  have hv (U : Finset α) (_ : U ⊆ A) (hU : U.card = 2*k) :
      smean U k (fun X => (sliceScore c X-(1/2)*sliceScore c U)^2) =
        γ*(sliceScore (fun x => (c x)^2) U - ((2*k : ℝ)⁻¹)*(sliceScore c U)^2) := by
    have h := (conditional_slice_score_moments U k (by omega) c).2
    rw [show (k : ℝ)*((∑ x ∈ U, c x)/(U.card : ℝ)) = (1/2)*sliceScore c U by
      unfold sliceScore
      rw [hU]; push_cast
      field_simp] at h
    dsimp [sliceScore,γ] at *
    rw [h,hU]
    push_cast
    field_simp
    <;> ring
  have hc' : ∑ x ∈ A, c x = 0 := hc
  have h2 := smean_mul hkA hc' c
  have hkσ := smean_mul (k := k) (by omega : k ≤ A.card) hc' c
  dsimp [σ2,a]
  rw [smean_congr hv,smean_mul_left,smean_sub,smean_mul_left]
  unfold sliceScore
  simp only [← sq] at h2 hkσ
  rw [smean_linear hkA (fun x => (c x)^2), h2,hkσ]
  dsimp [γ]
  push_cast
  have hK₂ : (-1 + (k : ℝ)*2) ≠ 0 := by
    intro he
    apply hK₁
    linarith only [he]
  field_simp [hK₁]
  ring_nf
  field_simp [hK₂]
  ring

/-- Exact mean of the conditional variance of the other member of a
disjoint central pair in a single part. -/
theorem disjoint_conditional_variance_mean (A : Finset α) (k : ℕ)
    (hk : 0 < k) (hkA : 2*k+1 ≤ A.card) (c : α → ℝ)
    (hc : sliceScore c A = 0) :
    let σ2 := smean A k (fun X => (sliceScore c X)^2)
    let a := (k : ℝ)/(A.card-k)
    smean A k (fun U =>
      smean (A \ U) k (fun X => (sliceScore c X+a*sliceScore c U)^2)) = (1-a^2)*σ2 := by
  intro σ2 a
  have hkA' : k ≤ A.card := by omega
  have hK : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hA : (2 : ℝ)*k+1 ≤ A.card := by exact_mod_cast hkA
  have hM : (0 : ℝ) < A.card := by linarith
  have hM₁ : (A.card : ℝ)-1 ≠ 0 := by linarith
  have hU₀ : (A.card : ℝ)-k ≠ 0 := by linarith
  have hU₁ : (A.card : ℝ)-k-1 ≠ 0 := by linarith
  have hc' : ∑ x ∈ A, c x = 0 := hc
  let B := ∑ x ∈ A, c x^2
  let γ : ℝ := (k : ℝ)*((A.card : ℝ)-k-k)/(((A.card : ℝ)-k)*((A.card : ℝ)-k-1))
  have hv (U : Finset α) (hU : U ⊆ A) (hkU : U.card = k) :
      smean (A \ U) k (fun X => (sliceScore c X+a*sliceScore c U)^2) =
        γ*(B - sliceScore (fun x => (c x)^2) U - ((A.card : ℝ)-k)⁻¹*(sliceScore c U)^2) := by
    have hCard : (A \ U).card = A.card-k := by rw [card_sdiff_of_subset hU,hkU]
    have hcompl : ∑ x ∈ A \ U, c x = -(∑ x ∈ U, c x) := by
      linarith only [sum_sdiff hU (f := c),hc']
    have hcompl₂ : ∑ x ∈ A \ U, (c x)^2 = B-(∑ x ∈ U, (c x)^2) := by
      linarith only [sum_sdiff hU (f := fun x => (c x)^2)]
    have h := (conditional_slice_score_moments (A \ U) k (by omega) c).2
    have he : (k : ℝ)*((∑ x ∈ A \ U, c x)/(A \ U).card) = -(a*sliceScore c U) := by
      dsimp [a,sliceScore]
      rw [hcompl,hCard,Nat.cast_sub hkA']
      ring
    rw [he] at h
    simp only [sub_neg_eq_add] at h
    dsimp [sliceScore,γ] at *
    rw [h,hCard,hcompl,hcompl₂,Nat.cast_sub hkA']
    field_simp
  have hs := smean_mul hkA' hc' c
  dsimp [σ2,a]
  rw [smean_congr hv,smean_mul_left,smean_sub,smean_sub,smean_const hkA',smean_mul_left]
  unfold sliceScore
  simp only [← sq] at hs
  rw [smean_linear hkA' (fun x => (c x)^2),hs]
  dsimp [γ,B]
  field_simp
  ring

end WindowTree
