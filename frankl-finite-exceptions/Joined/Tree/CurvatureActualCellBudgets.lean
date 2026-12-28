module

public import Joined.Tree.CurvatureRankWeightMove
public import Joined.Tree.CurvatureSliceMoments

@[expose] public section

open Finset Window LastTools
open scoped BigOperators Pointwise

namespace WindowTree

/-- For a centered vector, the uniform sample mean has variance
at most the mean square of one label divided by the sample size.
The sample's own mean square averages to the population mean square. -/
theorem curvature_cell_mean_budget {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (c : Fin m → ℝ) (hc : (∑ x,c x) = 0) :
    (𝔼 U ∈ slice m k, (𝔼 x ∈ U, c x^2)) = (∑ x,c x^2)/(m : ℝ) ∧
    (𝔼 U ∈ slice m k, (𝔼 x ∈ U, c x)^2) ≤ (∑ x,c x^2)/((k : ℝ)*m) := by
  let T := ∑ x,c x^2
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hk.trans_le hkm
  have hT : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hcard (U : Row m) (hU : U ∈ slice m k) : U.card = k := (mem_powersetCard.mp hU).2
  have hm (a : Fin m → ℝ) : (𝔼 U ∈ slice m k, ∑ x ∈ U,a x) = ((k : ℝ)/m)*(∑ x,a x) := by
    simpa only [Window.slice,smean,← expect_eq_sum_div_card,card_univ,Fintype.card_fin,div_eq_mul_inv,mul_assoc] using
      (smean_linear (M := (univ : Row m)) (by simpa using hkm) a)
  have hsecond := (conditional_slice_score_moments (univ : Row m) k (by simpa using hkm) c).2
  simp only [hc,zero_div,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,sub_zero,card_univ,Fintype.card_fin,smean,← expect_eq_sum_div_card] at hsecond
  constructor
  · calc
      _ = (k : ℝ)⁻¹ * (𝔼 U ∈ slice m k, ∑ x ∈ U,c x^2) := by
        rw [mul_expect]
        refine expect_congr rfl fun U hU => ?_
        rw [expect_eq_sum_div_card,hcard U hU,div_eq_inv_mul]
      _ = _ := by rw [hm]; field_simp
  · calc
      _ = ((k : ℝ)⁻¹)^2 * (𝔼 U ∈ slice m k, (∑ x ∈ U,c x)^2) := by
        rw [mul_expect]
        refine expect_congr rfl fun U hU => ?_
        rw [expect_eq_sum_div_card,hcard U hU,div_eq_inv_mul,mul_pow]
      _ ≤ _ := by
        rw [show slice m k = (univ : Row m).powersetCard k from rfl,hsecond]
        have hcoef : (k : ℝ)*(m-k)/(m*(m-1)) ≤ (k : ℝ)/m := by
          by_cases hm : m ≤ 1
          · have he : m = 1 := by omega
            simp [he]
          · have hmOne : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
            have hm₁ : (0 : ℝ) < (m : ℝ)-1 := sub_pos.mpr hmOne
            apply (div_le_div_iff₀ (mul_pos hm₀ hm₁) hm₀).mpr
            have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
            nlinarith only [mul_le_mul_of_nonneg_left (show (m : ℝ)-k ≤ m-1 by linarith) (show 0 ≤ (k : ℝ)*m by positivity)]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hT) (sq_nonneg ((k : ℝ)⁻¹))).trans_eq ?_
        dsimp only [T]
        field_simp <;> ring

/-- The complement cell has the same budget with its own
number of labels. -/
theorem curvature_complement_cell_budget {m k : ℕ} (hk : k < m)
    (c : Fin m → ℝ) (hc : (∑ x,c x) = 0) :
    (𝔼 U ∈ slice m k, (𝔼 x ∈ Uᶜ, c x^2)) = (∑ x,c x^2)/(m : ℝ) ∧
    (𝔼 U ∈ slice m k, (𝔼 x ∈ Uᶜ, c x)^2) ≤ (∑ x,c x^2)/(((m-k : ℕ) : ℝ)*m) := by
  have H := curvature_cell_mean_budget (Nat.sub_pos_of_lt hk) (Nat.sub_le ..) c hc
  have he (F : Row m → ℝ) : (𝔼 U ∈ slice m k, F Uᶜ) = 𝔼 U ∈ slice m (m-k), F U := by
    refine expect_nbij (fun U => Uᶜ) (fun U hU => ?_) (fun _ _ => rfl)
      (fun _ _ _ _ h => compl_injective h) (fun Y hY => ?_)
    · exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_compl,(mem_powersetCard.mp hU).2,Fintype.card_fin]⟩
    · refine ⟨Yᶜ,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,compl_compl _⟩
      rw [card_compl,(mem_powersetCard.mp hY).2,Fintype.card_fin,Nat.sub_sub_self hk.le]
  rw [he (fun U => 𝔼 x ∈ U, c x^2),he (fun U => (𝔼 x ∈ U, c x)^2)]
  exact H

end WindowTree
