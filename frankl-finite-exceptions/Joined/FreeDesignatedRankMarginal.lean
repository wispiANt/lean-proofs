module

public import Joined.FreeDesignatedRankJoint

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise
namespace WindowTree
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000


attribute [local instance] Classical.propDecidable

variable {m N n : ℕ}

/-- At any fixed feasible start, the conditional designated cutoff has
the same rank marginal as the zero-start test on the free product slice. -/
theorem artificial_rank_marginal (A : ArtificialOrder m N n) (R : Row n) (b : ℕ)
    (cap : AdjacentRankCap) (z : ℤ) (hz : z ∈ Ioc (A.lo b) (A.hi b))
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hR : Disjoint (univ.map A.inside ∪ univ.map A.outside) R) (hD : A.Valid)
    (s u : ℕ)
    (hsize : ∀ t ∈ Ioc (A.lo b) (A.hi b),
      0 ≤ ((b*A.K : ℕ) : ℤ)+t ∧ (s : ℤ)+((b*A.K : ℕ) : ℤ)+t ≤ m ∧
        0 ≤ ((b*A.g-R.card : ℕ) : ℤ)-t ∧ (u : ℤ)+((b*A.g-R.card : ℕ) : ℤ)-t ≤ N) :
    let x := (((b*A.K : ℕ) : ℤ)+z).toNat
    let y := (((b*A.g-R.card : ℕ) : ℤ)-z).toNat
    (∑ c : Bool, capCoinWeight cap.weight c*
      (𝔼 π : OrderPair m N, if z ≤ artificialCappedBlock A R b cap c π s u then (1 : ℝ) else 0)) =
    ∑ c : Bool, capCoinWeight cap.weight c*
      (𝔼 X ∈ slice m x, 𝔼 Y ∈ slice N y, if artificialCappedTest A R b cap c z X Y then (1 : ℝ) else 0) := by
  intro x y
  have h := hsize z hz
  have hx : s+x ≤ m := by dsimp only [x]; omega
  have hy : u+y ≤ N := by dsimp only [y]; omega
  refine sum_congr rfl fun c _ => congrArg (fun t => capCoinWeight cap.weight c*t) ?_
  simp_rw [artificial_capped_block_survival A R b cap c _ s u z hz hd hsep hR hD hsize,
    ← artificialCappedTest_iff]
  rw [← univ_product_univ, expect_product]
  have hy' (π : Equiv.Perm (Fin m)) := ordered_interval_marginal hy (fun Y =>
    if artificialCappedTest A R b cap c z (orderInterval π.toEmbedding s x) Y then (1 : ℝ) else 0)
  change (𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
      if artificialCappedTest A R b cap c z (orderInterval π.toEmbedding s x)
        (orderInterval τ.toEmbedding u y) then (1 : ℝ) else 0) = _
  let f (X : Row m) (Y : Row N) := if artificialCappedTest A R b cap c z X Y then (1 : ℝ) else 0
  calc
    _ = 𝔼 π : Equiv.Perm (Fin m), 𝔼 Y ∈ slice N y, f (orderInterval π.toEmbedding s x) Y :=
      expect_congr rfl fun π _ => (hy' π).trans (ordered_prefix_expect_slice (by omega : y ≤ N) (f (orderInterval π.toEmbedding s x)))
    _ = _ := (ordered_interval_marginal hx (fun X => 𝔼 Y ∈ slice N y, f X Y)).trans
      (ordered_prefix_expect_slice (by omega : x ≤ m) (fun X => 𝔼 Y ∈ slice N y, f X Y))



end WindowTree
