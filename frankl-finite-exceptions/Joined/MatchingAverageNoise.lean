module

public import Joined.MatchingNoiseMoment
public import Joined.MatchingRandomMean

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- A random perfect or near-perfect matching turns the sum of its
individual squared changes into the ordered-pair exchange average. -/
theorem matching_average_exchange_sum {n : ℕ} (edges : List (DistinctLabelPair n))
    (q : Fin n → Fin n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n),
      (edges.map (fun e => q (π e.val.1) (π e.val.2))).sum) =
      (edges.length : ℝ)*(𝔼 e : DistinctLabelPair n, q e.val.1 e.val.2) := by
  classical
  induction edges with
  | nil => simp
  | cons e edges ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,expect_add_distrib,
      permuted_distinct_pair_expect e.val.1 e.val.2 e.property q,ih,Nat.cast_add,Nat.cast_one]
    ring

/-- The expected squared noise increment is at most the exchange
energy times the number of pairs and the common swap probability. -/
theorem matching_average_noise_energy {Ω : Type*} [Fintype Ω] {n : ℕ}
    (edges : List (DistinctLabelPair n))
    (σ : Fin n → Fin n → Equiv.Perm Ω) (p : ℝ) (hp : p ∈ Set.Icc 0 1) (f : Ω → ℝ)
    (hInv : ∀ x y, x ≠ y → Function.Involutive (σ x y))
    (hComm : ∀ π : Equiv.Perm (Fin n),
      (edges.map (fun e => σ (π e.val.1) (π e.val.2))).Pairwise
        (fun τ ω => ∀ x, τ (ω x) = ω (τ x))) :
    (𝔼 π : Equiv.Perm (Fin n), ∑ x, matchingNoiseSquaredChange p
      (edges.map (fun e => σ (π e.val.1) (π e.val.2))) f x) ≤
      p*(edges.length : ℝ)*(𝔼 e : DistinctLabelPair n, ∑ x, (f x-f (σ e.val.1 e.val.2 x))^2) := by
  classical
  have H (π : Equiv.Perm (Fin n)) :
      (∑ x, matchingNoiseSquaredChange p (edges.map (fun e => σ (π e.val.1) (π e.val.2))) f x) ≤
      p*(edges.map (fun e => ∑ x, (f x-f (σ (π e.val.1) (π e.val.2) x))^2)).sum := by
    convert (matching_noise_squared_change_bound p hp (edges.map (fun e => σ (π e.val.1) (π e.val.2)))
        (fun g hg => by
          obtain ⟨e,_,rfl⟩ := List.mem_map.mp hg
          exact hInv _ _ (fun h => e.property (π.injective h))) (hComm π) f) using 1
    simp only [List.map_map, Function.comp_def]
  refine (expect_le_expect (fun π _ => H π)).trans_eq ?_
  rw [← mul_expect,matching_average_exchange_sum edges (fun a b => ∑ x, (f x-f (σ a b x))^2)]
  ring

end WindowRanks
