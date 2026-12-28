module

public import Joined.NodeGreedyBounds
public import Joined.RoundedRankCost

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_event_cost {m N : ℕ} (p t : AdjacentRankCap) (b : ℤ) (hb : 0 < b)
    (Z I : Finset ℤ) (T V : GreedyOrderPair m N → ℤ)
    (F : ℤ → OrderPair m N → ℝ) (hf : ∀ i π, 0 ≤ F i π)
    (he : ∀ z ∈ Z, ∀ x, T x < z → z ≤ V x →
      (z+b-1)/b ∈ I ∧ F ((z+b-1)/b) x.2 = 1) :
    let W := pairedCapWeight (m := m) (N := N) p.weight t.weight
    (∑ z ∈ Z, ∑ x, if T x < z ∧ z ≤ V x then W x else 0) / (b:ℝ) ≤
      ∑ i ∈ I, 𝔼 π, F i π := by
  intro W
  classical
  let g (z : ℤ) := (z+b-1)/b
  let P (z : ℤ) := ∑ x, if T x < z ∧ z ≤ V x then W x else 0
  have hw (x : GreedyOrderPair m N) : 0 ≤ W x :=
    div_nonneg (mul_nonneg ((cap_coin_normalized _ p.normalized).1 _)
      ((cap_coin_normalized _ t.normalized).1 _)) (by positivity)
  have heq : ∑ z ∈ Z, P z = ∑ z ∈ Z with g z ∈ I, P z := by
    symm
    apply sum_subset (filter_subset _ _)
    intro z hz hn
    apply sum_eq_zero
    intro x _
    split
    · next h => exact False.elim (hn (mem_filter.mpr ⟨hz,(he z hz x h.1 h.2).1⟩))
    · rfl
  rw [show (∑ z ∈ Z, ∑ x, if T x < z ∧ z ≤ V x then W x else 0) = _ from heq]
  apply rounded_rank_cost b hb _ _ P _ (fun _ h => (mem_filter.mp h).2) _
    (fun i _ => expect_nonneg (fun π _ => hf i π))
  intro z hz
  have hm : (∑ x, W x * F (g z) x.2) = 𝔼 π, F (g z) π := by
    unfold W
    rw [pairedCapWeight_expect]
    simp only [← sum_mul,← mul_sum,(cap_coin_normalized _ p.normalized).2,
      (cap_coin_normalized _ t.normalized).2,one_mul]
  change P z ≤ 𝔼 π, F (g z) π
  rw [← hm]
  refine sum_le_sum fun x _ => ?_
  split
  · next h => exact le_of_eq (by rw [show F (g z) x.2 = 1 from
      (he z (mem_filter.mp hz).1 x h.1 h.2).2,mul_one])
  · exact mul_nonneg (hw x) (hf _ _)

end Window.Pairs
