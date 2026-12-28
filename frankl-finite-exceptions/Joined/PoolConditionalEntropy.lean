module

public import Joined.EntropyLemmas

@[expose] public section

open Finset WindowCompare

namespace WindowRanks

private theorem log_div_product_split (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) :
    Real.log (a * b / (c * d)) = Real.log (a / c) + Real.log (b / d) := by
  rw [Real.log_div (mul_ne_zero ha hb) (mul_ne_zero hc hd), Real.log_mul ha hb,
    Real.log_mul hc hd, Real.log_div ha hc, Real.log_div hb hd]
  ring

/-- Chain rule for a finite law and its reference, using possibly different
conditional kernels and allowing zero-probability fibers. -/
theorem entropy_joint_conditioned {α β : Type*} (S : Finset α) (T : Finset β)
    (p q : α → ℝ) (K L : α → β → ℝ)
    (hK : ∀ x ∈ S, ∑ y ∈ T, K x y = 1)
    (hqp : ∀ x ∈ S, p x ≠ 0 → q x ≠ 0)
    (hLK : ∀ x ∈ S, p x ≠ 0 → ∀ y ∈ T, K x y ≠ 0 → L x y ≠ 0) :
    relativeEntropy (S ×ˢ T) (fun z => p z.1 * K z.1 z.2)
      (fun z => q z.1 * L z.1 z.2) =
    relativeEntropy S p q + ∑ x ∈ S, p x * relativeEntropy T (K x) (L x) := by
  rw [relativeEntropy, sum_product, relativeEntropy, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases hp : p x = 0
  · simp [hp]
  simp only [relativeEntropy]
  rw [mul_sum, ← mul_one (p x * Real.log (p x / q x)), ← hK x hx, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  by_cases hk : K x y = 0
  · simp [hk]
  rw [log_div_product_split _ _ _ _ hp hk (hqp x hx hp) (hLK x hx hp y hy hk)]
  ring

/-- Conditioning on a prescribed pool arrangement with the same law under
both experiments reduces the joint cost to averaged conditional costs. -/
theorem entropy_common_pool {α β : Type*} (Q : Finset α) (S : Finset β)
    (w : α → ℝ) (K L : α → β → ℝ)
    (hK : ∀ x ∈ Q, ∑ y ∈ S, K x y = 1)
    (h : ∀ x ∈ Q, w x ≠ 0 → ∀ y ∈ S, K x y ≠ 0 → L x y ≠ 0) :
    relativeEntropy (Q ×ˢ S) (fun z => w z.1 * K z.1 z.2)
      (fun z => w z.1 * L z.1 z.2) =
      ∑ x ∈ Q, w x * relativeEntropy S (K x) (L x) := by
  rw [entropy_joint_conditioned Q S w w K L hK (fun _ _ h => h) h]
  have hz : relativeEntropy Q w w = 0 := by
    unfold relativeEntropy
    apply sum_eq_zero
    intro x _
    by_cases hx : w x = 0 <;> simp [hx]
  rw [hz, zero_add]

/-- Entropy is additive for independent conditional choices; this is applied
one pool at a time after conditioning on the disjoint pool arrangement. -/
theorem entropy_independent_product {α β : Type*} (S : Finset α) (T : Finset β)
    (p q : α → ℝ) (u v : β → ℝ)
    (hp : ∑ x ∈ S, p x = 1) (hu : ∑ y ∈ T, u y = 1)
    (hpq : ∀ x ∈ S, p x ≠ 0 → q x ≠ 0)
    (huv : ∀ y ∈ T, u y ≠ 0 → v y ≠ 0) :
    relativeEntropy (S ×ˢ T) (fun z => p z.1 * u z.2) (fun z => q z.1 * v z.2) =
      relativeEntropy S p q + relativeEntropy T u v := by
  rw [entropy_joint_conditioned S T p q (fun _ => u) (fun _ => v)
    (fun _ _ => hu) hpq (fun _ _ _ => huv), ← sum_mul, hp, one_mul]

/-- After averaging the conditional entropies, only the one-pool marginals
of the arrangement are needed. In particular disjointness of the pools does
not multiply the entropy budget. -/
theorem sum_pool_cost_of_marginals {Ω Q : Type*} [DecidableEq Q] (A : Finset Ω) (B : Finset Q)
    (h : ℕ) (pool : Fin h → Ω → Q) (w : Ω → ℝ) (v : Q → ℝ) (C : Q → ℝ)
    (hmap : ∀ i x, x ∈ A → pool i x ∈ B)
    (hpool : ∀ i y, y ∈ B → ∑ x ∈ A.filter (fun x => pool i x = y), w x = v y) :
    ∑ x ∈ A, w x * (∑ i, C (pool i x)) = (h : ℝ) * ∑ y ∈ B, v y * C y := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have hf (i : Fin h) : ∑ x ∈ A, w x * C (pool i x) = ∑ y ∈ B, v y * C y := by
    rw [← sum_fiberwise_of_maps_to (g := pool i) (hmap i)]
    apply sum_congr rfl
    intro y hy
    rw [← hpool i y hy, sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  simp only [hf, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sum]

end WindowRanks
