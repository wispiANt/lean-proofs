module

public import Joined.EntropyLemmas

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

/-- The mutual-information cost of two unequal labels measured against
independent copies of their common marginal. This is the local estimate
behind the monotonicity of the entropy increments in §2.14(a). -/
theorem entropy_distinct_pair {α : Type*} [DecidableEq α] (S : Finset α)
    (hsize : 2 ≤ S.card) (μ : α × α → ℝ) (π : α → ℝ)
    (hπ : ∀ x ∈ S, 0 ≤ π x) (hπsum : ∑ x ∈ S, π x = 1)
    (hμ : ∀ x ∈ (S ×ˢ S).filter (fun x => x.1 ≠ x.2), 0 ≤ μ x)
    (hμsum : ∑ x ∈ (S ×ˢ S).filter (fun x => x.1 ≠ x.2), μ x = 1)
    (hsupp : ∀ x ∈ (S ×ˢ S).filter (fun x => x.1 ≠ x.2), 0 < μ x →
      0 < π x.1 * π x.2) :
    Real.log ((S.card : ℝ) / (S.card - 1)) ≤
      relativeEntropy ((S ×ˢ S).filter (fun x => x.1 ≠ x.2)) μ (fun x => π x.1 * π x.2) := by
  classical
  let D := (S ×ˢ S).filter (fun x => x.1 ≠ x.2)
  let q (x : α × α) := π x.1 * π x.2
  let N := (S.card : ℝ)
  let Q := ∑ x ∈ D, q x
  have hN₂ : 2 ≤ N := by
    dsimp [N]
    exact_mod_cast hsize
  have hN : 0 < N := by linarith
  have hN₁ : 0 < N - 1 := by linarith
  have hq : ∀ x ∈ D, 0 ≤ q x := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hx).1
    exact mul_nonneg (hπ _ h₁) (hπ _ h₂)
  have hQ : 0 < Q := by
    by_contra! h
    have hμzero (x : α × α) (hx : x ∈ D) : μ x = 0 := by
      apply le_antisymm _ (hμ x hx)
      by_contra! hh
      exact (not_lt_of_ge ((single_le_sum hq hx).trans h)) (hsupp x hx hh)
    have hz : ∑ x ∈ D, μ x = 0 := sum_eq_zero hμzero
    linarith
  have hdiag : ∑ x ∈ (S ×ˢ S).filter (fun x => x.1 = x.2), q x =
      ∑ i ∈ S, (π i)^2 := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun i hi => ?_
    simp only [q]
    simp_rw [eq_comm (a := i)]
    rw [sum_ite_eq' _ _ _, if_pos hi]
    ring
  have hfull : ∑ x ∈ S ×ˢ S, q x = 1 := by
    rw [sum_product]
    simp only [q, ← mul_sum, hπsum, mul_one]
  have hQeq : Q = 1 - ∑ i ∈ S, (π i)^2 := by
    have hh := sum_filter_add_sum_filter_not (s := S ×ˢ S)
      (p := fun x => x.1 = x.2) (f := q)
    rw [hdiag, hfull] at hh
    change (∑ i ∈ S, (π i)^2) + Q = 1 at hh
    linarith
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ : α => (1 : ℝ)) π
  simp only [one_mul, hπsum, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hπ₀ : 1 / N ≤ ∑ i ∈ S, (π i)^2 := by
    exact (div_le_iff₀ hN).mpr (by simpa [mul_comm, N] using hcs)
  have hQbound : Q ≤ (N-1)/N := by
    rw [hQeq]
    calc
      _ ≤ 1 - 1/N := sub_le_sub_left hπ₀ _
      _ = _ := by field_simp
  have hlog := entropy_log_sum D μ q hμ hq hsupp
  change (∑ i ∈ D, μ i) * Real.log ((∑ i ∈ D, μ i) / Q) ≤ _ at hlog
  change ∑ i ∈ D, μ i = 1 at hμsum
  rw [hμsum, one_mul] at hlog
  refine (Real.log_le_log (div_pos hN hN₁) ?_).trans hlog
  apply (div_le_div_iff₀ hN₁ hQ).mpr
  calc
    N * Q ≤ N * ((N-1)/N) := mul_le_mul_of_nonneg_left hQbound hN.le
    _ = 1 * (N-1) := by rw [mul_div_cancel₀ _ hN.ne', one_mul]

end WindowCompare
