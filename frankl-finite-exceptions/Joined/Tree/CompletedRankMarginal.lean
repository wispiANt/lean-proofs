module

public import Joined.Tree.CompletedRankLaw

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

variable {m N n : ℕ}

noncomputable def CompletedOrderData.cappedSurvival (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) (z : ℤ) : ℝ := by
  letI : CharZero ℝ := poolExpectCharZero
  exact ∑ c : Bool, capCoinWeight cap.weight c *
    (𝔼 π : OrderPair m N, if z ≤ A.cappedBlock b cap c π 0 0 then 1 else 0)

theorem ordered_prefix_expect_slice {m k : ℕ} (hk : k ≤ m) (f : Row m → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m), f (orderPrefix π.toEmbedding k)) = 𝔼 X ∈ slice m k, f X := by
  let id := Function.Embedding.refl (Fin m)
  have hP : orderPrefix id k ∈ slice m k :=
    mem_powersetCard.mpr ⟨subset_univ _, orderPrefix_card id hk⟩
  have he (π : Equiv.Perm (Fin m)) : orderPrefix π.toEmbedding k = π • orderPrefix id k := by
    change orderPrefix (π.toEmbedding.trans id) k = _
    rw [orderPrefix,orderPrefix,map_refl,← image_smul,map_eq_image]
    rfl
  simp_rw [he]
  exact uniform_permuted_row hP f

theorem completed_rank_marginal (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) (z : ℤ) (hz : z ∈ Ioc (A.lo b) (A.hi b))
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family)
    (hsize : ∀ t ∈ Icc (A.lo b) (A.hi b),
      0 ≤ ((b*A.K : ℕ) : ℤ)+t ∧ (0 : ℤ)+((b*A.K : ℕ) : ℤ)+t ≤ m ∧
        0 ≤ ((b*A.g : ℕ) : ℤ)-t ∧ (0 : ℤ)+((b*A.g : ℕ) : ℤ)-t ≤ N) :
    let x := (((b*A.K : ℕ) : ℤ)+z).toNat
    let u := (((b*A.g : ℕ) : ℤ)-z).toNat
    A.cappedSurvival b cap z =
      ∑ c : Bool, capCoinWeight cap.weight c *
        (𝔼 X ∈ slice m x, 𝔼 Y ∈ slice N u, if A.cappedTest b cap c z X Y then 1 else 0) := by
  intro x u
  have h := hsize z (mem_Icc.mpr ⟨(mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2⟩)
  have hx : x ≤ m := by dsimp [x]; omega
  have hu : u ≤ N := by dsimp [u]; omega
  unfold CompletedOrderData.cappedSurvival
  refine sum_congr rfl fun c _ => congrArg (fun t => capCoinWeight cap.weight c*t) ?_
  simp_rw [completed_rank_test_iff A b cap c _ 0 0 z hz hd hsep hD (by simpa only [Nat.cast_zero] using hsize)]
  rw [← univ_product_univ, expect_product]
  simp only [orderInterval,orderPrefix,zero_add,zero_le,true_and]
  have hy₁ (π : Equiv.Perm (Fin m)) := ordered_prefix_expect_slice hu (fun Y =>
    if A.cappedTest b cap c z (orderPrefix π.toEmbedding x) Y then (1 : ℝ) else 0)
  change (𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
      if A.cappedTest b cap c z (orderPrefix π.toEmbedding x) (orderPrefix τ.toEmbedding u)
      then (1 : ℝ) else 0) = _
  simp_rw [hy₁]
  exact ordered_prefix_expect_slice hx (fun X =>
    𝔼 Y ∈ slice N u, if A.cappedTest b cap c z X Y then (1 : ℝ) else 0)

end WindowTree
