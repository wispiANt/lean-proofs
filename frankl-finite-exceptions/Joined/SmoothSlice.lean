module

public import Joined.Interpolation
public import Joined.SliceQuadraticError

@[expose] public section

open Finset MeasureTheory
open Window LastTools
open scoped BigOperators

namespace WindowCompare

set_option maxHeartbeats 600000 in
/-- The sharp comparison for a single slice in §2.12. The bound keeps
the sampling fraction multiplying the cubic sum. -/
theorem smooth_normal_slice {n k : ℕ} (hk₂ : 2*k ≤ n) (b : Fin n → ℝ)
    (hb : Centered b) {f f₁ f₂ f₃ : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ∀ x, HasDerivAt f₂ (f₃ x) x) (h₂ : ∀ x, |f₂ x| ≤ 1) (h₃ : ∀ x, |f₃ x| ≤ 1) :
    let σsq := sliceVariance k (score b)
    |expectation (slice n k) (fun X => f (score b X)) -
      ∫ z, f (Real.sqrt σsq * z) ∂gau| ≤
      7 * ((k : ℝ) / n * (∑ i, |b i|^3) + σsq / n) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [sliceVariance, expectation, slice, score]
  let σsq := sliceVariance k (score b)
  let σ := Real.sqrt σsq
  let M : Row n := Finset.univ
  let Q := ∑ i, |b i|^3
  let V := (k : ℝ) / n * Q
  let T := 4 * vfac M k * Q
  let D := 2 * V + 2 * σsq / n
  have hsmean (F : Row n → ℝ) : smean M k F = expectation (slice n k) F := by
    rw [smean_eq]
    simp [M, slice, expectation, card_powersetCard]
  have hkn : k < n := by omega
  have hkM : k < M.card := by simpa [M] using hkn
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnk : 0 < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkn)
  have hn₁ : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hσsq : 0 ≤ σsq := div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  have hσ : σ^2 = σsq := Real.sq_sqrt hσsq
  have hV : 0 ≤ V := by dsimp [V, Q]; positivity
  have hT : 0 ≤ T := by
    dsimp [T, Q]
    exact mul_nonneg (mul_nonneg (by norm_num) (vfac_pos hk hkM).le) (sum_nonneg fun _ _ => by positivity)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hLip : ∀ x y, |f₂ x - f₂ y| ≤ 1 * |x-y| := by
    intro x y
    simpa only [Real.norm_eq_abs] using
      (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ => (hf₂ u).hasDerivWithinAt) (fun u _ => by simpa [Real.norm_eq_abs] using h₃ u)
        (Set.mem_univ y) (Set.mem_univ x)
  let W (J : Row n × Fin n × Fin n) := score b J.1
  let W' (J : Row n × Fin n × Fin n) := score b (insert J.2.2 (J.1.erase J.2.1))
  let F (J : Row n × Fin n × Fin n) := sV M k b J.1
  have hex : ExPair (trip M k) (fun _ => tripW M k) W W' F (slam M k) := by
    simpa only [W, W', F, score, div_one, one_pow] using exPair hk hkM hb 1
  have hthird : ∑ J ∈ trip M k, tripW M k * |W J - W' J|^3 ≤ 2 * slam M k * T := by
    simpa only [W, W', score, T, Q, div_one, one_pow] using
      sum_trip_cube hk hkM b (show (0 : ℝ) < 1 by norm_num)
  have hquad (a t : ℝ) (ha : |a| ≤ 1) :
      |∑ J ∈ trip M k, tripW M k * ((F J - σ^2) * f₂ (a * W J + t))| ≤ D := by
    rw [hσ, show (∑ J ∈ trip M k, tripW M k * ((F J - σsq) * f₂ (a * W J + t))) =
      smean M k (fun X => (sV M k b X - σsq) * f₂ (a * score b X + t)) from
        sum_trip_fst (M := M) (k := k) hk hkM
          (fun X => (sV M k b X - σsq) * f₂ (a * score b X + t)), hsmean]
    have hL (x y : ℝ) : |f₂ (a*x+t) - f₂ (a*y+t)| ≤ |x-y| := by
      refine (hLip _ _).trans ?_
      rw [one_mul, show a*x+t-(a*y+t) = a*(x-y) by ring, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ha
    exact slice_quadratic_error hk hk₂ b hb (fun x => f₂ (a*x+t)) (fun x => h₂ _) hL
  have happ := normal_from_exchange hex hf hf₁
    (continuous_iff_continuousAt.mpr fun x => (hf₂ x).continuousAt) h₂ hLip hT hD hthird hquad
  rw [show (∑ J ∈ trip M k, tripW M k * f (W J)) =
      smean M k (fun X => f (score b X)) from
          sum_trip_fst (M := M) (k := k) hk hkM (fun X => f (score b X)),
      hsmean] at happ
  change |expectation (slice n k) (fun X => f (score b X)) -
    ∫ z, f (σ*z) ∂gau| ≤ 7 * (V + σsq / n)
  refine happ.trans ?_
  have hfrac : vfac M k ≤ (k : ℝ) / n := by
    have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [M, vfac, card_univ, Fintype.card_fin]
    field_simp
    nlinarith
  have hTV : T ≤ 4 * V := by
    have h := mul_le_mul_of_nonneg_right hfrac (show 0 ≤ Q by dsimp [Q]; positivity)
    dsimp [T, V]
    linarith
  have hRat : 0 ≤ σsq/n := div_nonneg hσsq hn.le
  change 1.6 * (T / 2 + (2 * V + 2 * σsq / (n : ℝ))) ≤ 7 * (V + σsq / n)
  rw [show 2 * σsq / (n : ℝ) = 2 * (σsq / n) from mul_div_assoc ..]
  linarith only [hTV, hRat, hV]

end WindowCompare
