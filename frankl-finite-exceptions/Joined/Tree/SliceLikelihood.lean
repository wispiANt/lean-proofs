module

public import Joined.Tree.FinsetRelabel
public import Joined.Tree.SubsetExposure
public import Joined.Tree.WeightExchange

@[expose] public section

open Finset LastTools WindowCompare
open scoped BigOperators

namespace WindowTree

variable {α : Type*} [DecidableEq α]

/-- The normalizer for a log weight is unaffected by centering, and the
uniform slice exposure gives a finite chi-square bound. -/
theorem subset_likelihood_second_moment (A : Finset α) (k : ℕ) (hk : k ≤ A.card)
    (f : Finset α → ℝ) (w : α → ℝ) (L osc : ℝ) (hL : 0 ≤ L) (hosc : 0 ≤ osc)
    (hwidth : ∀ x ∈ A, ∀ y ∈ A, |w x - w y| ≤ osc)
    (hlip : ∀ x ∈ A, ∀ y ∈ A, ∀ T ∈ A.powersetCard k,
      |f T - f (T.map (Equiv.swap x y).toEmbedding)| ≤ L * |w x - w y|) :
    smean A k (fun T => (Real.exp (f T) / smean A k (fun S => Real.exp (f S)) - 1)^2) ≤
      Real.exp (k * ((1 + Real.exp (2 * L * osc) + 2 * L * osc) *
        ((2 * L)^2 * (∑ x ∈ A, (w x - 1)^2) / (A.card + 1 - k : ℕ)))) - 1 := by
  let P := A.powersetCard k
  let μ : Finset α → ℝ := fun _ => 1 / P.card
  let m := smean A k f
  let g := fun T => f T - m
  let V := k * ((1 + Real.exp (2 * L * osc) + 2 * L * osc) *
    ((2 * L)^2 * (∑ x ∈ A, (w x - 1)^2) / (A.card + 1 - k : ℕ)))
  have hp : P.Nonempty := powersetCard_nonempty.mpr hk
  have hcard : (P.card : ℝ) ≠ 0 := by exact_mod_cast hp.card_ne_zero
  have havg (u : Finset α → ℝ) :
      (∑ x ∈ P, μ x * u x) = smean A k u := by
    rw [smean, expect_eq_sum_div_card]
    change _ = (∑ x ∈ P, u x) / _
    rw [← mul_sum, one_div_mul_eq_div]
  have hnorm : ∑ x ∈ P, μ x = 1 := by simp [μ, nsmul_eq_mul, hcard]
  have hg : (∑ x ∈ P, μ x * g x) = 0 := by
    simp only [g, mul_sub, sum_sub_distrib]
    rw [← sum_mul, hnorm, one_mul, havg, show smean A k f = m from rfl, sub_self]
  have hmgf : (∑ x ∈ P, μ x * Real.exp (2 * g x)) ≤ Real.exp V := by
    rw [havg]
    have h := subset_log_mgf A k hk (fun T => 2 * f T) w (2 * L) osc
      (by positivity) hosc hwidth (fun x hx y hy T hT => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hlip x hx y hy T hT) (by norm_num))
    rw [smean_mul_left] at h
    convert h using 4; simp [g, m, ← mul_sub]
  have hΛ (T : Finset α) :
      normalizedLikelihood P μ g T = Real.exp (f T) / smean A k (fun S => Real.exp (f S)) := by
    simp only [normalizedLikelihood, g, Real.exp_sub]
    simp_rw [← mul_div_assoc]
    rw [← sum_div, havg]
    exact div_div_div_cancel_right₀ (Real.exp_pos m).ne' _ _
  have h := likelihood_second_moment P μ g V (fun _ _ => by dsimp [μ]; positivity) hnorm hg hmgf
  simp_rw [hΛ, havg] at h
  exact h

private theorem log_insert_es_bound (A : Finset α) (w : α → ℝ) (k : ℕ) (ε : ℝ)
    {x y : α} (hx : x ∉ A) (hy : y ∉ A) (hε : 0 < ε)
    (hw : ∀ z ∈ A, ε ≤ w z) (hwx : ε ≤ w x) (hwy : ε ≤ w y) (hk : k ≤ A.card) :
    |Real.log (es (insert x A) w k) - Real.log (es (insert y A) w k)| ≤
      (k / (ε * ((A.card : ℝ) + 1 - k))) * |w x - w y| := by
  cases k with
  | zero => simp
  | succ k =>
    simpa only [Nat.cast_succ, add_sub_add_right_eq_sub] using
      logWeightExchange A w k ε hx hy hε hw hwx hwy hk

/-- Log weight of a proposed pool when the marked labels have specified
occupancies in the pool and its complement. -/
noncomputable def logCellLikelihood (A : Finset α) (w : α → ℝ) (j i : ℕ)
    (T : Finset α) : ℝ :=
  Real.log (es (A \ T) w j) + Real.log (es T w i)

/-- The exchange constant for the two cells, with both sizes retained
explicitly. This is used at a nonroot pool, where the complement is a
positive fraction of the population. -/
theorem logCellLikelihood_exchange (A : Finset α) (w : α → ℝ) (ε : ℝ)
    (k j i : ℕ) (hε : 0 < ε) (hw : ∀ x ∈ A, ε ≤ w x)
    (hj : j + 1 ≤ A.card - k) (hi : i + 1 ≤ k)
    (T : Finset α) (hT : T ∈ A.powersetCard k) {x y : α} (hx : x ∈ A) (hy : y ∈ A) :
    |logCellLikelihood A w j i T -
      logCellLikelihood A w j i (T.map (Equiv.swap x y).toEmbedding)| ≤
      (j / (ε * (((A.card - k : ℕ) : ℝ) - j)) + i / (ε * ((k : ℝ) - i))) *
        |w x - w y| := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
  have hd : (A \ T).card = A.card - k := by rw [card_sdiff_of_subset hsub, hcard]
  let C : ℝ := j / (ε * (((A.card - k : ℕ) : ℝ) - j)) + i / (ε * ((k : ℝ) - i))
  have hk' : (i : ℝ) ≤ k := by exact_mod_cast (show i ≤ k by omega)
  have hj' : (j : ℝ) ≤ (A.card - k : ℕ) := by
    exact_mod_cast (show j ≤ A.card - k by omega)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcross (u v : α) (hu : u ∈ A) (hv : v ∈ A) (hut : u ∈ T) (hvt : v ∉ T) :
      |logCellLikelihood A w j i T -
        logCellLikelihood A w j i (T.map (Equiv.swap u v).toEmbedding)| ≤ C * |w u - w v| := by
    let U := T.erase u
    let V := (A \ T).erase v
    have hUv : v ∉ U := fun h => hvt (mem_of_mem_erase h)
    have huV : u ∉ V := fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 hut
    have hvd : v ∈ A \ T := mem_sdiff.mpr ⟨hv, hvt⟩
    have hUcard : U.card + 1 = k := by
      rw [card_erase_of_mem hut, hcard]; omega
    have hVcard : V.card + 1 = A.card - k := by
      rw [card_erase_of_mem hvd, hd]; omega
    have hT' : T.map (Equiv.swap u v).toEmbedding = insert v U :=
      swapFinset_straddle hut hvt
    have hTd' : A \ T.map (Equiv.swap u v).toEmbedding = insert u V := by
      rw [← swapFinset_fixed (T := A) (iff_of_true hu hv), ← Finset.map_sdiff,
        Equiv.swap_comm u v, swapFinset_straddle hvd (fun h => (mem_sdiff.mp h).2 hut)]
    have h1 := log_insert_es_bound U w i ε (notMem_erase _ _) hUv hε
      (fun z hz => hw z (hsub (mem_of_mem_erase hz))) (hw u hu) (hw v hv) (by omega)
    have h2 := log_insert_es_bound V w j ε (notMem_erase _ _) huV hε
      (fun z hz => hw z (mem_sdiff.mp (mem_of_mem_erase hz)).1) (hw v hv) (hw u hu) (by omega)
    rw [show ((U.card : ℝ) + 1) = k by exact_mod_cast hUcard] at h1
    rw [show ((V.card : ℝ) + 1) = (A.card - k : ℕ) by exact_mod_cast hVcard,
      abs_sub_comm (w v) (w u)] at h2
    rw [logCellLikelihood, logCellLikelihood, hTd', hT']
    have hc₁ : Real.log (es (A \ T) w j) = Real.log (es (insert v V) w j) :=
      congrArg (fun W => Real.log (es W w j)) (insert_erase hvd).symm
    have hc₂ : Real.log (es T w i) = Real.log (es (insert u U) w i) :=
      congrArg (fun W => Real.log (es W w i)) (insert_erase hut).symm
    rw [hc₁, hc₂]
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h2 h1)
  by_cases hxt : x ∈ T
  · by_cases hyt : y ∈ T
    · rw [swapFinset_fixed (iff_of_true hxt hyt), sub_self, abs_zero]
      exact mul_nonneg hC (abs_nonneg _)
    · exact hcross x y hx hy hxt hyt
  · by_cases hyt : y ∈ T
    · rw [Equiv.swap_comm x y, abs_sub_comm (w x) (w y)]
      exact hcross y x hy hx hyt hxt
    · rw [swapFinset_fixed (iff_of_false hxt hyt), sub_self, abs_zero]
      exact mul_nonneg hC (abs_nonneg _)

end WindowTree
