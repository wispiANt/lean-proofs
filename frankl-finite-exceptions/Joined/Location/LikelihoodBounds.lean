module

public import Joined.Location.HypergeometricLikelihood

@[expose] public section

namespace Window.Location

open Finset

/-- The slope in the normalized central comparison is bounded by the
same sum of width-change ratios as the adjacent log increment. -/
theorem hypergeometric_central_slope_bound {a a' : Parameters} (b : Split a) (b' : Split a')
    (hd : a.d = a'.d) (hK : b.K = b'.K) (hm : b.m ≤ a.n) (hm' : b'.m ≤ a'.n)
    (hk : b.K ≤ a.d) (hq : b'.m ≤ b.m) (hQ : b.N ≤ b'.N)
    (hR : (b.rank 0).Nonempty ∧ (b'.rank 0).Nonempty)
    (hR₁ : (b.rank 1).Nonempty ∧ (b'.rank 1).Nonempty)
    (m₁ m₂ : ℝ) (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hBase₁ : m₁ ≤ (b'.m:ℝ)-b'.K) (hBase₂ : m₂ ≤ (b.N:ℝ)-b.g+1) :
    |Real.log ((b.W 1/b'.W 1)/(b.W 0/b'.W 0))| ≤
      ((b.m:ℝ)-b'.m)/m₁+((b'.N:ℝ)-b.N)/m₂ := by
  have h := hypergeometric_likelihood_step b b' hd hK hm hm' hk 0 hR.1 hR.2
    (by simpa using hR₁.1) (by simpa using hR₁.2)
  simp only [zero_add,Int.cast_zero,sub_zero,add_zero] at h
  rw [h]
  have hq' : 0 ≤ (b.m:ℝ)-b'.m := sub_nonneg.mpr (by exact_mod_cast hq)
  have hQ' : 0 ≤ (b'.N:ℝ)-b.N := sub_nonneg.mpr (by exact_mod_cast hQ)
  have hB₁ := h₁.trans_le hBase₁
  have hB₂ := h₂.trans_le hBase₂
  let x := ((b.m:ℝ)-b'.m)/((b'.m:ℝ)-b'.K)
  let y := ((b'.N:ℝ)-b.N)/((b.N:ℝ)-b.g+1)
  have hx : 0 ≤ x := div_nonneg hq' hB₁.le
  have hy : 0 ≤ y := div_nonneg hQ' hB₂.le
  change |Real.log ((1+x)*(1+y))| ≤ _
  rw [Real.log_mul (by positivity : (1+x) ≠ 0) (by positivity : (1+y) ≠ 0),
    abs_of_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith)))]
  have hLog₁ := Real.log_le_sub_one_of_pos (show 0 < 1+x by positivity)
  have hLog₂ := Real.log_le_sub_one_of_pos (show 0 < 1+y by positivity)
  have hx' : x ≤ ((b.m:ℝ)-b'.m)/m₁ := div_le_div_of_nonneg_left hq' h₁ hBase₁
  have hy' : y ≤ ((b'.N:ℝ)-b.N)/m₂ := div_le_div_of_nonneg_left hQ' h₂ hBase₂
  linarith only [hLog₁,hLog₂,hx',hy']

/-- Bound the quadratic remainder and the normalization error using
bounds on the rank scale, signed mean, variance and omitted mass. -/
theorem central_rank_likelihood_scale (K lam B L J C D E χ V : ℝ)
    (hK : 0 < K) (hlam : 0 < lam) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hBand : (lam/K)*J ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hV : 0 ≤ V)
    (hB₁ : B ≤ C*lam/K) (hL₁ : L ≤ D*(lam/K)^2)
    (hV₁ : V ≤ E*K) (hM : |χ|  ≤ E)
    (e A j : ℝ) (he₁ : e ≤ E*(lam^2/K)) (hA : |A| ≤ B)
    (hj : |j| ≤ J) :
    let T := (B+B)^2+L
    let η := |A| *|χ| +T*V
    η ≤ (C*E/lam+(4*C^2+D)*E)*(lam^2/K) ∧
    3*e+2*η+2*(|A| *|j|+T*j^2) ≤
      (3*E+2*(C*E/lam+(4*C^2+D)*E))*(lam^2/K) +
        2*(C+(4*C^2+D))*(lam*|j| /K) := by
  intro T η
  have hT : 0 ≤ T := add_nonneg (sq_nonneg _) hL
  have hT' : T ≤ (4*C^2+D)*(lam/K)^2 := by
    have hh := (sq_le_sq₀ hB (by positivity : 0 ≤ C*lam/K)).2 hB₁
    dsimp [T]
    nlinarith only [hh,hL₁,show (4*C^2+D)*(lam/K)^2 = 4*(C*lam/K)^2+D*(lam/K)^2 by ring]
  have hη : η ≤ (C*E/lam+(4*C^2+D)*E)*(lam^2/K) := by
    have hX := mul_le_mul (hA.trans hB₁) hM (abs_nonneg χ) (by positivity : 0 ≤ C*lam/K)
    have hY := mul_le_mul hT' hV₁ hV (by positivity : 0 ≤ (4*C^2+D)*(lam/K)^2)
    have hZ : C*lam/K*E+((4*C^2+D)*(lam/K)^2)*(E*K) =
        (C*E/lam+(4*C^2+D)*E)*(lam^2/K) := by field_simp
    exact (add_le_add hX hY).trans_eq hZ
  refine ⟨hη,?_⟩
  have hX := mul_le_mul_of_nonneg_right (hA.trans hB₁) (abs_nonneg j)
  have hJ₂ : (lam/K)^2*j^2 ≤ lam*|j| /K := by
    have hh := (mul_le_mul_of_nonneg_left hj (show 0 ≤ lam/K by positivity)).trans hBand
    have hnon : 0 ≤ (lam/K)*|j| := by positivity
    have h := mul_le_of_le_one_right hnon hh
    rw [← sq_abs j]
    calc
      _ = ((lam/K)*|j|)^2 := by ring
      _ ≤ (lam/K)*|j| := by simpa only [pow_two] using h
      _ = _ := by ring
  have hY : T*j^2 ≤ (4*C^2+D)*(lam*|j| /K) := by
    have h₁ := mul_le_mul_of_nonneg_right hT' (sq_nonneg j)
    have h₂ := mul_le_mul_of_nonneg_left hJ₂ (show 0 ≤ 4*C^2+D by positivity)
    nlinarith only [h₁,h₂]
  have hW : |A| *|j| + T*j^2 ≤ (C+(4*C^2+D))*(lam*|j| /K) := by
    exact (add_le_add hX hY).trans_eq (by ring)
  linarith only [he₁,hη,hW]

end Window.Location
