module

public import Joined.PairPoolEncoding
public import Joined.TargetJointDraw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

noncomputable def poolReference {m n : ℕ} (k l u v : ℕ) (Q Y : RowPair m n) : ℝ :=
  if fitsPool Q Y then (((u.choose k * v.choose l : ℕ) : ℝ))⁻¹ else 0

private theorem pair_target_slice_card {m n k l u v : ℕ} (Q : RowPair m n)
    (hQ : Q ∈ productSlice m n u v) :
    ((productSlice m n k l).filter (fitsPool Q)).card = u.choose k * v.choose l := by
  have he : (productSlice m n k l).filter (fitsPool Q) =
      Q.1.powersetCard k ×ˢ Q.2.powersetCard l := by
    ext Y
    simp [productSlice, Window.slice, fitsPool, mem_powersetCard]
    tauto
  obtain ⟨h₁,h₂⟩ := mem_product.mp hQ
  rw [he,card_product,card_powersetCard,card_powersetCard,
    (mem_powersetCard.mp h₁).2,(mem_powersetCard.mp h₂).2]

theorem uniform_reference_kernel_is_law {m n k l u v : ℕ}
    (hku : k ≤ u) (hlv : l ≤ v) (Q : RowPair m n) (hQ : Q ∈ productSlice m n u v) :
    IsFiniteLaw (productSlice m n k l) (poolReference k l u v Q) := by
  have hN : (0 : ℝ) < (u.choose k * v.choose l : ℕ) := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hku) (Nat.choose_pos hlv)
  refine ⟨?_, ?_⟩
  · intro X _
    unfold poolReference
    split_ifs <;> positivity
  · unfold poolReference
    rw [← sum_filter, sum_const, nsmul_eq_mul, pair_target_slice_card Q hQ]
    exact mul_inv_cancel₀ hN.ne'

/-- The reference target kernel on all pools has a uniform union, stated
with the actual product probability weights. -/
theorem uniform_pair_reference_expectation {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {h k l u v : ℕ} (hku : k ≤ u) (hlv : l ≤ v)
    (hU : h*u ≤ b.m) (hV : h*v ≤ b.N)
    (F : RowPair b.m b.N → ℝ) :
    let U := pairArrangements b.m b.N h u v
    let S := productSlice b.m b.N k l
    (∑ z ∈ U ×ˢ Fintype.piFinset (fun _ : Fin h => S),
      targetExperimentWeight U (fun i a => a i) (poolReference k l u v) z * F (pairTargetUnion z.2)) =
        𝔼 X ∈ productSlice b.m b.N (h*k) (h*l), F X := by
  classical
  intro U S
  let T (Q : Fin h → RowPair b.m b.N) :=
    Fintype.piFinset (fun i => S.filter (fitsPool (Q i)))
  let N := u.choose k * v.choose l
  have hsum (Q : Fin h → RowPair b.m b.N) (hQ : Q ∈ U) :
      (∑ Y ∈ Fintype.piFinset (fun _ : Fin h => S),
        (∏ j, poolReference k l u v (Q j) (Y j)) * F (pairTargetUnion Y)) =
        𝔼 Y ∈ T Q, F (pairTargetUnion Y) := by
    have hsub : T Q ⊆ Fintype.piFinset (fun _ : Fin h => S) := fun _ hY =>
      Fintype.mem_piFinset.mpr fun j => (mem_filter.mp (Fintype.mem_piFinset.mp hY j)).1
    rw [← sum_subset hsub]
    · have hc (i : Fin h) : (S.filter (fitsPool (Q i))).card = N :=
        pair_target_slice_card _ ((mem_filter.mp hQ).2.2 i)
      have hcard : (T Q).card = N^h := by
        simp [T, Fintype.card_piFinset, hc]
      rw [Finset.expect_eq_sum_div_card, hcard, Nat.cast_pow, div_eq_inv_mul, mul_sum]
      apply sum_congr rfl
      intro Y hY
      have hs (i : Fin h) : fitsPool (Q i) (Y i) := (mem_filter.mp (Fintype.mem_piFinset.mp hY i)).2
      simp only [poolReference, hs, ite_true, prod_const, card_univ, Fintype.card_fin]
      change ((N : ℝ)⁻¹)^h * _ = ((N : ℝ)^h)⁻¹ * _
      rw [inv_pow]
    · intro Y hY hnot
      have hm : ∃ i, ¬ fitsPool (Q i) (Y i) := by
        by_contra! hf
        exact hnot (Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨Fintype.mem_piFinset.mp hY i,hf i⟩)
      obtain ⟨i,hi⟩ := hm
      rw [prod_eq_zero (mem_univ i) (by simp [poolReference,hi]),zero_mul]
  obtain ⟨Q,hQ⟩ := pair_arrangement_nonempty b.m b.N h u v hU hV
  rw [sum_product]
  simp only [targetExperimentWeight, mul_assoc, ← mul_sum]
  rw [sum_congr rfl hsum]
  have H := pair_arrangement_reference_union b hm hQ hku hlv F
  rw [Finset.expect_eq_sum_div_card] at H
  simpa only [div_eq_inv_mul] using H

end WindowRanks
