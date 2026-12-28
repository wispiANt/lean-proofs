module

public import Joined.Last.LevelsD
public import Joined.LinearPart
public import Joined.Tree.CurvatureScoreStep

@[expose] public section

open Finset LastTools WindowSlices
open scoped BigOperators

namespace WindowTree

/-- Sampling a uniform row and distinguished label is the same as
sampling the row with that label erased, then a uniform extension. -/
theorem slice_distinguished_label_erasure {α : Type*} [DecidableEq α] (A : Finset α) (k : ℕ)
    (f : Finset α → α → ℝ) :
    (𝔼 X ∈ A.powersetCard (k+1), 𝔼 y ∈ X, f (X.erase y) y) =
      𝔼 W ∈ A.powersetCard k, 𝔼 y ∈ A \ W, f W y := by
  rw [Last.Lev.expect_sigma_const (p := k+1) _ _ (fun X hX => (mem_powersetCard.mp hX).2)
    (fun z : (Σ _ : Finset α, α) => f (z.1.erase z.2) z.2)]
  rw [Last.Lev.expect_sigma_const (p := A.card-k) _ _
    (fun W hW => by rw [card_sdiff_of_subset (mem_powersetCard.mp hW).1,(mem_powersetCard.mp hW).2])
    (fun z : (Σ _ : Finset α, α) => f z.1 z.2)]
  refine expect_bij' (fun z _ => ⟨z.1.erase z.2,z.2⟩) (fun z _ => ⟨insert z.2 z.1,z.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨hz,hy⟩ := mem_sigma.mp hz
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hz
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans hsub,
      by rw [card_erase_of_mem hy,hcard]; omega⟩,mem_sdiff.mpr ⟨hsub hy,by simp⟩⟩
  · intro z hz
    obtain ⟨hz,hy⟩ := mem_sigma.mp hz
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hz
    obtain ⟨hyA,hyW⟩ := mem_sdiff.mp hy
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hyA hsub,
      by rw [card_insert_of_notMem hyW,hcard]⟩,mem_insert_self ..⟩
  · intro z hz
    have hy := (mem_sigma.mp hz).2
    cases z with
    | mk X y => exact congrArg (fun X : Finset α => Sigma.mk X y) (insert_erase hy)
  · intro z hz
    have hy := (mem_sdiff.mp (mem_sigma.mp hz).2).2
    cases z with
    | mk W y => exact congrArg (fun W : Finset α => Sigma.mk W y) (erase_insert hy)

/-- For the first-order shared-label correction, a bounded multiplier
may depend on the label inserted into the first row. The bit projection
controls the difference between including and excluding that label. -/
theorem curvature_shared_label_bit_bound {α : Type*} [DecidableEq α] (A : Finset α) (k : ℕ)
    (hk : 0 < k) (hhalf : k+k ≤ A.card)
    (c f : α → ℝ) (g : Finset α → ℝ)
    (hf : ∀ y ∈ A, |f y| ≤ 1)
    (hg : ∀ X ∈ A.powersetCard k, |g X| ≤ 1) :
    |𝔼 y ∈ A, c y*f y*bitDifference A k g y| ≤
      2*Real.sqrt (𝔼 y ∈ A, (c y)^2)/Real.sqrt k := by
  have hkA : k ≤ A.card := by omega
  let μ := smean A k g
  have hμ : smean A k (fun X => (g X-μ)^2) ≤ 1 := by
    have h₀ : smean A k (fun X => (g X)^2) ≤ 1 := by
      change (𝔼 X ∈ A.powersetCard k, (g X)^2) ≤ 1
      rw [← expect_const (powersetCard_nonempty.mpr hkA) (1 : ℝ)]
      refine expect_le_expect fun X hX => ?_
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hg X hX) 2
    have he : smean A k (fun X => (g X-μ)^2) =
        smean A k (fun X => (g X)^2)-μ^2 := by
      simp_rw [show ∀ X, (g X-μ)^2 = (g X)^2-(2*μ)*g X+μ^2 from fun X => by ring]
      rw [smean_add,smean_sub,smean_mul_left,smean_const hkA]
      change _ - 2*μ*μ + μ^2 = _
      ring
    rw [he]
    linarith only [h₀,sq_nonneg μ]
  let v (y : α) := c y*f y
  let d := bitDifference A k g
  have hv : (𝔼 y ∈ A, (v y)^2) ≤ 𝔼 y ∈ A, (c y)^2 := by
    refine expect_le_expect fun y hy => ?_
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf y hy) 2)
  have hd : (𝔼 y ∈ A, (d y)^2) ≤ (4 : ℝ)/(k : ℝ) := by
    rw [expect_eq_sum_div_card]
    have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hμ (Nat.cast_nonneg k))
      (by norm_num : (0 : ℝ) ≤ 4)
    exact (bit_projection_l2 hk hhalf g).trans (by simpa only [div_eq_mul_inv,one_mul,mul_assoc,μ] using h)
  have hCS := expect_mul_sq_le_sq_mul_sq A v d
  have hprod := mul_le_mul hv hd (expect_nonneg fun _ _ => sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)
  have hC := hCS.trans hprod
  have hr : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hk)
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  rw [sq_abs,div_pow,mul_pow,Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg k)]
  exact hC.trans_eq (by ring)

end WindowTree
