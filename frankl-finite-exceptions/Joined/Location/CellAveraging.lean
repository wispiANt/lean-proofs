module

public import Mathlib.Tactic
public import Joined.Location.EmbeddingMoment

@[expose] public section

namespace Location

open Finset

/-- Squared oscillations over disjoint ordered intervals sum to no
more than the square of the total oscillation. -/
theorem ordered_oscillation_squares (n : ℕ) (lo hi : ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hlo : ∀ k < n, -B ≤ lo k)
    (hhi : ∀ k < n, hi k ≤ B) (hgap : ∀ k < n, lo k ≤ hi k)
    (horder : ∀ k, k+1 < n → hi k ≤ lo (k+1)) :
    ∑ k ∈ range n, (hi k-lo k)^2 ≤ (2*B)^2 := by
  have hs : ∀ m, m < n →
      (∑ j ∈ range (m+1), (hi j-lo j)) ≤ hi m-lo 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [sum_range_succ]
      have h := ih (by omega)
      have h' := horder m hm
      linarith only [h,h']
  have hsum : (∑ j ∈ range n, (hi j-lo j)) ≤ 2*B := by
    cases n with
    | zero => simpa using mul_nonneg (by norm_num : (0:ℝ)≤2) hB
    | succ M =>
      have hm := hs M (Nat.lt_succ_self M)
      have h₁ := hlo 0 (by omega)
      have h₂ := hhi M (Nat.lt_succ_self M)
      linarith only [hm,h₁,h₂]
  have hnon : ∀ k ∈ range n, 0 ≤ hi k-lo k :=
    fun k hk => sub_nonneg.mpr (hgap k (mem_range.mp hk))
  calc
    _ ≤ ∑ k ∈ range n, (2*B)*(hi k-lo k) := by
      apply sum_le_sum
      intro k hk
      rw [pow_two]
      apply mul_le_mul_of_nonneg_right _ (hnon k hk)
      exact (single_le_sum (fun j hj => hnon j hj) hk).trans hsum
    _ ≤ _ := by
      rw [← mul_sum, pow_two]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Averaging within an ordered partition costs Lebesgue weight at most
the largest cell size times the square of the total oscillation. -/
theorem ordered_cell_average_error {α : Type*}
    (n : ℕ) (I : ℕ → Finset α) (v : α → ℝ) (lo hi : ℕ → ℝ) (B A : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hCount : ∀ k < n, ((I k).card : ℝ) ≤ A)
    (hlo : ∀ k < n, -B ≤ lo k) (hhi : ∀ k < n, hi k ≤ B)
    (hgap : ∀ k < n, lo k ≤ hi k)
    (horder : ∀ k, k+1 < n → hi k ≤ lo (k+1))
    (hv : ∀ k < n, ∀ x ∈ I k, lo k ≤ v x ∧ v x ≤ hi k) :
    ∑ k ∈ range n, ∑ x ∈ I k, (v x - (∑ y ∈ I k, v y)/(I k).card)^2 ≤
      A*(2*B)^2 := by
  calc
    _ ≤ ∑ k ∈ range n, A*(hi k-lo k)^2 := by
      refine sum_le_sum fun k hk => ?_
      have hk' := mem_range.mp hk
      rcases (I k).eq_empty_or_nonempty with hempty | hne
      · rw [hempty,sum_empty]
        positivity
      · let m := (∑ x ∈ I k, v x)/(I k).card
        have hN : 0 < ((I k).card:ℝ) := by exact_mod_cast hne.card_pos
        have hm₁ : lo k ≤ m := by
          apply (le_div_iff₀ hN).2
          rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun x hx => (hv k hk' x hx).1
        have hm₂ : m ≤ hi k := by
          apply (div_le_iff₀ hN).2
          rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun x hx => (hv k hk' x hx).2
        change ∑ x ∈ I k, (v x-m)^2 ≤ _
        calc
          _ ≤ ∑ x ∈ I k, (hi k-lo k)^2 := by
            refine sum_le_sum fun x hx => ?_
            have h := hv k hk' x hx
            rw [← sq_abs]
            refine (sq_le_sq₀ (abs_nonneg _) (sub_nonneg.mpr (hgap k hk'))).2 (abs_le.mpr ⟨?_,?_⟩)
            · linarith only [h.1,hm₂]
            · linarith only [h.2,hm₁]
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hCount k hk') (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ordered_oscillation_squares n lo hi B hB hlo hhi hgap horder) hA

end Location
