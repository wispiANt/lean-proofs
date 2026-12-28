module

public import Joined.FiniteMartingaleBudget

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- A predictable martingale active for at most n steps after a
random first stop uses an n-step variance budget in the original time
indexing. -/
theorem finite_stopped_interval_square {Ω H : Type*} [Fintype Ω] [Fintype H]
    (N n : ℕ) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (τ : Ω → ℕ) (η : ℝ) (hη : 0 ≤ η)
    (h : ℕ → Ω → H) (active : ℕ → H → Prop) (d : ℕ → Ω → ℝ)
    (hFit : ∀ i < N, ∀ x, active i (h i x) → τ x ≤ i ∧ i < τ x+n)
    (hHistory : ∀ i < N, ∀ x y, h i x = h i y → ∀ j < i,
      h j x = h j y ∧ d j x = d j y)
    (hMean : ∀ i < N, ∀ y,
      (∑ x ∈ univ.filter (fun x => h i x = y), w x*d i x) = 0)
    (hSecond : ∀ i < N, ∀ y, active i y →
      (∑ x ∈ univ.filter (fun x => h i x = y), w x*(d i x)^2) ≤
        η*∑ x ∈ univ.filter (fun x => h i x = y), w x) :
    (∑ x, w x*(∑ i ∈ range N, if active i (h i x) then d i x else 0)^2) ≤
      (n : ℝ)*η*∑ x, w x := by
  classical
  let δ (i : ℕ) (x : Ω) := if active i (h i x) then d i x else 0
  let M (i : ℕ) (x : Ω) := ∑ j ∈ range i, δ j x
  let a (i : ℕ) (x : Ω) := if (τ x ≤ i ∧ i < τ x+n) ∧ active i (h i x) then w x else 0
  let c (i : ℕ) := η*∑ x, a i x
  let current (i : ℕ) (y : H) :=
    if hy : ∃ x, h i x = y then M i (Classical.choose hy) else 0
  have hΔ (i : ℕ) (x : Ω) : M (i+1) x-M i x = δ i x := by
    simp only [M,sum_range_succ,add_sub_cancel_left]
  have hM (i : ℕ) (hi : i < N) (x : Ω) : M i x = current i (h i x) := by
    unfold current
    have he : ∃ y, h i y = h i x := ⟨x,rfl⟩
    rw [dif_pos he]
    apply sum_congr rfl
    intro j hj
    obtain ⟨h₁,h₂⟩ := hHistory i hi x (Classical.choose he) (Classical.choose_spec he).symm j (mem_range.mp hj)
    simp only [δ,h₁,h₂]
  have hDrift (i : ℕ) (hi : i < N) (y : H) :
      (∑ x ∈ univ.filter (fun x => h i x = y), w x*(M (i+1) x-M i x)) = 0 := by
    simp only [hΔ]
    by_cases hy : active i y
    · exact (sum_congr rfl fun x hx => by
        simp only [δ,(mem_filter.mp hx).2,if_pos hy]).trans (hMean i hi y)
    · apply sum_eq_zero
      intro x hx
      simp only [δ,(mem_filter.mp hx).2,if_neg hy,mul_zero]
  have hVar (i : ℕ) (hi : i < N) :
      (∑ x, w x*(M (i+1) x-M i x)^2) ≤ c i := by
    simp only [hΔ,c,mul_sum]
    rw [← sum_fiberwise univ (h i) (fun x => w x*(δ i x)^2),
      ← sum_fiberwise univ (h i) (fun x => η*a i x)]
    apply sum_le_sum
    intro y _
    by_cases hy : active i y
    · have hL : (∑ x ∈ univ.filter (fun x => h i x = y), w x*(δ i x)^2) =
          ∑ x ∈ univ.filter (fun x => h i x = y), w x*(d i x)^2 := by
        exact sum_congr rfl fun x hx => by simp only [δ,(mem_filter.mp hx).2,if_pos hy]
      have hR : (∑ x ∈ univ.filter (fun x => h i x = y), η*a i x) =
          η*∑ x ∈ univ.filter (fun x => h i x = y), w x := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x hx
        have hs := (mem_filter.mp hx).2
        have ht : active i (h i x) := hs.symm ▸ hy
        have hA : (τ x ≤ i ∧ i < τ x+n) ∧ active i (h i x) := ⟨hFit i hi x ht,ht⟩
        simp only [a,if_pos hA]
      rw [hL,hR]
      exact hSecond i hi y hy
    · have hL : (∑ x ∈ univ.filter (fun x => h i x = y), w x*(δ i x)^2) = 0 := by
        apply sum_eq_zero
        intro x hx
        simp only [δ,(mem_filter.mp hx).2,if_neg hy,zero_pow (by decide : 2 ≠ 0),mul_zero]
      rw [hL]
      exact sum_nonneg fun x _ => mul_nonneg hη (by unfold a; split_ifs <;> simp [hw x])
  have hBound := finite_martingale_varying_square N w M h current c
    (fun x => by simp [M]) hM hDrift hVar N le_rfl
  refine hBound.trans ?_
  unfold c
  rw [← mul_sum]
  have H := stopped_interval_activation N n w hw τ (fun i x => active i (h i x))
  calc
    _ ≤ η*((n : ℝ)*∑ x, w x) := mul_le_mul_of_nonneg_left H hη
    _ = _ := by ring

end WindowRanks
