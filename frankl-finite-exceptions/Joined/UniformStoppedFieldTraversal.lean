module

public import Joined.PredictableStoppedTraversal
public import Joined.UniformHistoryCentering

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- Actual conditional drift and second moments on uniformly weighted
histories imply the stopped field comparison needed for rounding. -/
theorem uniform_stopped_field_traversal {Ω H : Type*} [Fintype Ω] [Fintype H]
    (N : ℕ) (τ t : Ω → ℕ) (hTime : ∀ x, τ x ≤ t x ∧ t x ≤ N)
    (η : ℝ) (hη : 0 < η) (h : ℕ → Ω → H) (good : ℕ → H → Prop)
    (F : ℕ → Ω → ℝ)
    (hNested : ∀ i ≤ N, ∀ j ≤ i, ∀ x y, h i x = h i y → h j x = h j y)
    (hAdapt : ∀ i ≤ N, ∀ x y, h i x = h i y → F i x = F i y)
    (hStop : ∀ i < N, ∀ x y, h i x = h i y → τ x ≤ i → τ x = τ y)
    (hDrift : ∀ i < N, ∀ x, good i (h i x) →
      |finiteHistoryAverage (fun _ => 1) (fun z => F (i+1) z-F i z) (h i) x| ≤ η)
    (hSquare : ∀ i < N, ∀ x, good i (h i x) →
      finiteHistoryAverage (fun _ => 1) (fun z => (F (i+1) z-F i z)^2) (h i) x ≤ η) :
    (𝔼 x : Ω, if (∀ i ∈ Ico (τ x) (t x), good i (h i x)) ∧
      (η+η^(1/4 : ℝ))*((t x-τ x : ℕ) : ℝ) < |F (t x) x-F (τ x) x|
      then (1 : ℝ) else 0) ≤ 4*Real.sqrt η := by
  classical
  let w (_ : Ω) : ℝ := (Fintype.card Ω : ℝ)⁻¹
  let Δ (i : ℕ) (x : Ω) := F (i+1) x-F i x
  let D (i : ℕ) (x : Ω) := Δ i x-finiteHistoryAverage (fun _ => 1) (Δ i) (h i) x
  let μ (i : ℕ) (y : H) :=
    if hy : ∃ x, h i x = y then finiteHistoryAverage (fun _ => 1) (Δ i) (h i) (Classical.choose hy)
    else 0
  have hw₁ : ∑ x, w x ≤ 1 := by
    simp only [w,sum_const,card_univ,nsmul_eq_mul]
    by_cases hCard : (Fintype.card Ω : ℝ) = 0
    · simp [hCard]
    · simp [hCard]
  have hμ (i : ℕ) (x : Ω) : μ i (h i x) = finiteHistoryAverage (fun _ => 1) (Δ i) (h i) x := by
    have hx : ∃ y, h i y = h i x := ⟨x,rfl⟩
    unfold μ
    rw [dif_pos hx]
    exact finite_history_average_eq_of_hist_eq _ _ _ (Classical.choose_spec hx)
  have hD (i : ℕ) (hi : i < N) :=
    uniform_history_centered_variance (Δ i) (h i) (good i) η hη.le (hSquare i hi)
  have hResult := finite_predictable_stopped_traversal N w (fun _ => inv_nonneg.mpr (by positivity))
    hw₁ τ t hTime η hη h good F D μ hStop
    (fun i hi x y he j hj => by
      have h₁ := hNested i hi j hj.le x y he
      have h₂ := hNested i hi (j+1) hj x y he
      refine ⟨h₁,?_⟩
      simp only [D,Δ,hAdapt j (by omega) x y h₁,hAdapt (j+1) (by omega) x y h₂,
        finite_history_average_eq_of_hist_eq _ _ _ h₁])
    (fun i _ x => by rw [hμ]; dsimp [D,Δ]; ring)
    (fun i hi y hy => by
      by_cases hE : ∃ x, h i x = y
      · obtain ⟨x,hx⟩ := hE
        rw [← hx,hμ]
        exact hDrift i hi x (hx.symm ▸ hy)
      · simp [μ,hE,hη.le])
    (fun i hi y => by
      change (∑ x ∈ univ.filter (fun x => h i x = y), w x*D i x) = 0
      have hZero : (∑ x ∈ univ.filter (fun x => h i x = y), D i x) = 0 := (hD i hi).1 y
      simp only [w,← mul_sum,hZero,mul_zero])
    (fun i hi y hy => by
      simp only [w,← mul_sum,sum_const,nsmul_eq_mul]
      have H := mul_le_mul_of_nonneg_left ((hD i hi).2 y hy)
        (show 0 ≤ (Fintype.card Ω : ℝ)⁻¹ by positivity)
      dsimp only [D] at *
      convert H using 1 <;> ring)
  rw [expect_eq_sum_div_card,div_eq_inv_mul,mul_sum,card_univ]
  refine (le_of_eq (sum_congr rfl fun x _ => ?_)).trans hResult
  unfold w
  split_ifs <;> simp

end WindowRanks
