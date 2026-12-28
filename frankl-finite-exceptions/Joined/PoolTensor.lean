module

public import Joined.PoolConditionalEntropy

@[expose] public section

open Finset WindowCompare

namespace WindowRanks

/-- The one-coordinate expectation under a product of finite laws.
The formula allows separate conditional laws in the disjoint pools. -/
theorem finite_product_coordinate {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (S : Finset Ω)
    (p : ι → Ω → ℝ) (hp : ∀ i, ∑ x ∈ S, p i x = 1) (i : ι) (f : Ω → ℝ) :
    (∑ X ∈ Fintype.piFinset (fun _ : ι => S), (∏ j, p j (X j)) * f (X i)) =
      ∑ x ∈ S, p i x * f x := by
  classical
  let w (j : ι) (x : Ω) := if j = i then p j x * f x else p j x
  have he (X : ι → Ω) : (∏ j, p j (X j)) * f (X i) = ∏ j, w j (X j) := by
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => w j (X j)) (mem_univ i)]
    have hprod : (∏ j ∈ univ.erase i, w j (X j)) = ∏ j ∈ univ.erase i, p j (X j) := by
      apply prod_congr rfl
      intro j hj
      simp [w, (mem_erase.mp hj).1]
    rw [hprod]
    simp only [w, if_pos rfl]
    ring
  simp_rw [he]
  rw [sum_prod_piFinset, ← mul_prod_erase univ (fun j => ∑ x ∈ S, w j x) (mem_univ i)]
  have hz : (∏ j ∈ univ.erase i, ∑ x ∈ S, w j x) = 1 := by
    apply prod_eq_one
    intro j hj
    simpa [w, (mem_erase.mp hj).1] using hp j
  rw [hz, mul_one]
  simp [w]

/-- The joint cost of all independent target draws is the sum of their
conditional costs, for any number of pools. -/
theorem entropy_finite_product {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (S : Finset Ω)
    (p q : ι → Ω → ℝ) (hp : ∀ i, ∑ x ∈ S, p i x = 1)
    (hs : ∀ i x, x ∈ S → p i x ≠ 0 → q i x ≠ 0) :
    relativeEntropy (Fintype.piFinset (fun _ : ι => S)) (fun X => ∏ j, p j (X j))
      (fun X => ∏ j, q j (X j)) = ∑ j, relativeEntropy S (p j) (q j) := by
  classical
  let A := Fintype.piFinset (fun _ : ι => S)
  let P (X : ι → Ω) := ∏ j, p j (X j)
  let Q (X : ι → Ω) := ∏ j, q j (X j)
  have he (X : ι → Ω) (hX : X ∈ A) :
      P X * Real.log (P X / Q X) =
        ∑ j, P X * Real.log (p j (X j) / q j (X j)) := by
    by_cases h : P X = 0
    · simp [h]
    have hp₀ (j : ι) : p j (X j) ≠ 0 :=
      fun hz => h (prod_eq_zero (mem_univ j) hz)
    have hq₀ (j : ι) : q j (X j) ≠ 0 := hs j _ (Fintype.mem_piFinset.mp hX j) (hp₀ j)
    have hr : Real.log (P X / Q X) = ∑ j, Real.log (p j (X j) / q j (X j)) := by
      rw [show P X / Q X = ∏ j, (p j (X j) / q j (X j)) from (prod_div_distrib (fun j => p j (X j)) (fun j => q j (X j))).symm]
      exact Real.log_prod (fun j _ => div_ne_zero (hp₀ j) (hq₀ j))
    rw [hr, mul_sum]
  unfold relativeEntropy
  change (∑ X ∈ A, P X * Real.log (P X / Q X)) = _
  rw [sum_congr rfl he, sum_comm]
  exact sum_congr rfl fun j _ =>
    finite_product_coordinate S p hp j (fun x => Real.log (p j x / q j x))

/-- In the disjoint arrangement experiment, the joint entropy before
forgetting the pools is the number of pools times the cost for one
pool. The pool marginals agree with the input to §2.15. -/
theorem entropy_disjoint_pool_targets {A Q Ω : Type*} [DecidableEq Q]
    (U : Finset A) (V : Finset Q) (S : Finset Ω) (h : ℕ)
    (pool : Fin h → A → Q) (w : A → ℝ) (v : Q → ℝ) (p q : Q → Ω → ℝ)
    (hmap : ∀ i a, a ∈ U → pool i a ∈ V)
    (hpool : ∀ i y, y ∈ V → ∑ a ∈ U.filter (fun a => pool i a = y), w a = v y)
    (hp : ∀ y ∈ V, ∑ x ∈ S, p y x = 1)
    (hs : ∀ y ∈ V, ∀ x ∈ S, p y x ≠ 0 → q y x ≠ 0) :
    relativeEntropy (U ×ˢ Fintype.piFinset (fun _ : Fin h => S))
      (fun z => w z.1 * ∏ j, p (pool j z.1) (z.2 j))
      (fun z => w z.1 * ∏ j, q (pool j z.1) (z.2 j)) =
        (h : ℝ) * ∑ y ∈ V, v y * relativeEntropy S (p y) (q y) := by
  classical
  let T := Fintype.piFinset (fun _ : Fin h => S)
  let K (a : A) (x : Fin h → Ω) := ∏ i, p (pool i a) (x i)
  let L (a : A) (x : Fin h → Ω) := ∏ i, q (pool i a) (x i)
  change relativeEntropy (U ×ˢ T) (fun z => w z.1 * K z.1 z.2) (fun z => w z.1 * L z.1 z.2) = _
  have hk (a : A) (ha : a ∈ U) : ∑ x ∈ T, K a x = 1 := by
    unfold T K
    rw [sum_prod_piFinset]
    exact prod_eq_one fun j _ => hp _ (hmap j a ha)
  have hsupp (a : A) (ha : a ∈ U) (_ : w a ≠ 0) (x : Fin h → Ω) (hx : x ∈ T)
      (hkx : K a x ≠ 0) : L a x ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j _
    exact hs _ (hmap j a ha) _ (Fintype.mem_piFinset.mp hx j)
      (fun h => hkx (prod_eq_zero (mem_univ j) h))
  rw [entropy_common_pool U T w K L hk hsupp]
  have ht (a : A) (ha : a ∈ U) :
      relativeEntropy T (K a) (L a) = ∑ i, relativeEntropy S (p (pool i a)) (q (pool i a)) :=
    entropy_finite_product S (fun i => p (pool i a)) (fun i => q (pool i a))
      (fun i => hp _ (hmap i a ha)) (fun i x hx => hs _ (hmap i a ha) _ hx)
  rw [sum_congr rfl (fun a ha => congrArg (fun z => w a * z) (ht a ha))]
  exact sum_pool_cost_of_marginals U V h pool w v (fun y => relativeEntropy S (p y) (q y)) hmap hpool

end WindowRanks
