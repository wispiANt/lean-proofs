module

public import Joined.Tree.CurvatureNormalBudget

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

/-- The complementary sample and the half-union sample separately
satisfy the required population and sampling bounds. -/
theorem curvature_normal_part_data (n k : ℕ) (hK : 0 < k) (hn : 2*k+1 ≤ n)
    (κ η τ U V C : ℝ) (hκ : 0 < κ) (hκk : κ ≤ k)
    (hη : η ∈ Set.Icc 0 1) (hτ : 0 ≤ τ)
    (hU : U ∈ Set.Icc 0 (2*η)) (hV : V ∈ Set.Icc 0 (4*η^2))
    (hC : C ∈ Set.Icc 0 (2*τ))
    (E : ℝ) (hE₀ : 0 ≤ E) (hE : E ≤ V) :
    let m := (n : ℝ)-k
    let b := (k : ℝ)/m
    let vD := (1-b^2)*E
    let vH := ((1+b)/2)*E
    let γD := (k : ℝ)*(m-k)/(m*(m-1))
    let γH := (k : ℝ)*k/((2*k)*((2*k)-1))
    κ ≤ m ∧ κ ≤ 2*(k : ℝ) ∧ b ∈ Set.Icc 0 1 ∧
    vD ∈ Set.Icc 0 (8*η^2) ∧ vH ∈ Set.Icc 0 (8*η^2) ∧
    (b*((n : ℝ)/k)*C) ∈ Set.Icc 0 (4*τ) ∧
    2*γD^2*(U*C)+2*(γD/m)^2*(U^2*V+3*V^2) ≤ 16*η*τ+448*(1/κ)^2 ∧
    2*γH^2*(U*(2*C))+2*(γH/(2*k))^2*(U^2*(2*V)+3*(2*V)^2) ≤ 16*η*τ+448*(1/κ)^2 := by
  intro m b vD vH γD γH
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hK
  have hnR : 2*(k : ℝ)+1 ≤ n := by exact_mod_cast hn
  have hkm : (k : ℝ)+1 ≤ m := by dsimp [m]; linarith only [hnR]
  have hm : 0 < m := by linarith only [hkm,hkR]
  have hmk : κ ≤ m := by linarith only [hκk,hkm]
  have hκ' : κ ≤ 2*(k : ℝ) := by linarith only [hkR,hκk]
  have hk₀ : (0 : ℝ) < k := by linarith only [hkR]
  have hbb : b ∈ Set.Icc 0 1 := ⟨div_nonneg hk₀.le hm.le,(div_le_one hm).mpr (by linarith only [hkm])⟩
  have hE' : E ≤ 8*η^2 := hE.trans (hV.2.trans (by nlinarith only [sq_nonneg η]))
  have hD : vD ∈ Set.Icc 0 (8*η^2) := by
    have hi : 0 ≤ 1-b^2 := sub_nonneg.mpr (pow_le_one₀ hbb.1 hbb.2)
    exact ⟨mul_nonneg hi hE₀,(mul_le_of_le_one_left hE₀ (by linarith only [sq_nonneg b])).trans hE'⟩
  have hH : vH ∈ Set.Icc 0 (8*η^2) := by
    have hi : 0 ≤ (1+b)/2 := by linarith only [hbb.1]
    exact ⟨mul_nonneg hi hE₀,(mul_le_of_le_one_left hE₀ (by linarith only [hbb.2])).trans hE'⟩
  have hBmul : b*((n : ℝ)/k) = n/m := by dsimp only [b]; field_simp
  have hRate : n/m ≤ 2 := by
    apply (div_le_iff₀ hm).mpr
    dsimp only [m]
    linarith only [hnR]
  have ht : (b*((n : ℝ)/k)*C) ∈ Set.Icc 0 (4*τ) := by
    rw [hBmul]
    have hn₀ : (0 : ℝ) ≤ n := by positivity
    exact ⟨mul_nonneg (div_nonneg hn₀ hm.le) hC.1,
      (mul_le_mul hRate hC.2 hC.1 (by norm_num)).trans_eq (by ring)⟩
  have hγD : γD ∈ Set.Icc 0 1 := by
    have hDen : 0 < m*(m-1) := mul_pos hm (by linarith only [hkm,hkR])
    have hNum : 0 ≤ (k : ℝ)*(m-k) := mul_nonneg hk₀.le (by linarith only [hkm])
    refine ⟨div_nonneg hNum hDen.le,(div_le_one hDen).mpr ?_⟩
    exact mul_le_mul (by linarith only [hkm]) (by linarith only [hkR])
      (by linarith only [hkm]) hm.le
  have hγH : γH ∈ Set.Icc 0 1 := by
    have hDen : 0 < (2*(k : ℝ))*(2*k-1) := mul_pos (by positivity) (by linarith only [hkR])
    refine ⟨div_nonneg (by positivity) hDen.le,(div_le_one hDen).mpr ?_⟩
    exact mul_le_mul (by linarith only [hkR]) (by linarith only [hkR]) hk₀.le (by positivity)
  have hC' : C ∈ Set.Icc 0 (4*τ) := ⟨hC.1,hC.2.trans (by linarith only [hτ])⟩
  have hV' : V ∈ Set.Icc 0 (8*η^2) := ⟨hV.1,hV.2.trans (by nlinarith only [sq_nonneg η])⟩
  have hC₂ : 2*C ∈ Set.Icc 0 (4*τ) := ⟨mul_nonneg (by norm_num) hC.1,by linarith only [hC.2]⟩
  have hV₂ : 2*V ∈ Set.Icc 0 (8*η^2) := ⟨mul_nonneg (by norm_num) hV.1,by linarith only [hV.2]⟩
  exact ⟨hmk,hκ',hbb,hD,hH,ht,
    curvature_normal_variance_budget κ η τ γD m U V C hκ hη.1 hη.2 hτ hγD hmk hU hV' hC',
    curvature_normal_variance_budget κ η τ γH (2*k) U (2*V) (2*C)
      hκ hη.1 hη.2 hτ hγH hκ' hU hV₂ hC₂⟩

/-- The coefficients multiplying the random variance terms are
uniform once the smallest central size is at least one. -/
theorem curvature_normal_moment_cost (κ η τ C A m W : ℝ)
    (hκ : 1 ≤ κ) (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hm : κ ≤ m)
    (hW : 0 ≤ W) (hW' : W ≤ 16*η*τ+448*(1/κ)^2) :
    (C/m+A)^2*W ≤ 448*(C+A)^2*(η*τ+(1/κ)^2) := by
  have hm₀ : 0 < m := by linarith
  have hCm : 0 ≤ C/m+A := add_nonneg (div_nonneg hC hm₀.le) hA
  have hCm' : C/m+A ≤ C+A := add_le_add_left (div_le_self hC (hκ.trans hm)) _
  calc
    _ ≤ (C+A)^2*(16*η*τ+448*(1/κ)^2) :=
      mul_le_mul (pow_le_pow_left₀ hCm hCm' _) hW' hW (sq_nonneg _)
    _ ≤ (C+A)^2*(448*(η*τ+(1/κ)^2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hη hτ]) (sq_nonneg _)
    _ = _ := by ring

end WindowTree
