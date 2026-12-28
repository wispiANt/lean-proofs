module

public import Joined.Tree.CompletedNodeLaw
public import Joined.Tree.OrderedClippedMergerMean

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

variable {m N n : ℕ}

/-- The fixed-start completed cutoff with one of the two private cap values. -/
noncomputable def CompletedOrderData.cappedBlock (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) (coin : Bool) (π : OrderPair m N) (s u : ℕ) : ℤ :=
  min (lastPassing (A.lo b) (A.hi b) (fun z => A.test b
    (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
      s u (b*A.K) (b*A.g) z))) (A.lo b+cap.cutoff+(if coin then 1 else 0))

theorem completed_capped_block_bounds (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) (coin : Bool) (π : OrderPair m N) (s u : ℕ) :
    A.lo b ≤ A.cappedBlock b cap coin π s u ∧ A.cappedBlock b cap coin π s u ≤ A.hi b := by
  have hlo : A.lo b ≤ A.hi b := by
    change -(b : ℤ)*A.M ≤ (b : ℤ)*A.L
    have hl : -(b : ℤ)*A.M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    exact hl.trans (by positivity)
  have h := lastPassing_bounds hlo (fun z => A.test b
    (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
      s u (b*A.K) (b*A.g) z))
  change A.lo b ≤ min _ _ ∧ min _ _ ≤ A.hi b
  exact ⟨le_min h.1 (by cases coin <;> simp <;> omega), (min_le_left ..).trans h.2⟩

/-- For a rank above the automatic bottom, survival is exactly the
completed test together with the private cap guard. -/
theorem completed_capped_block_survival (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) (coin : Bool) (π : OrderPair m N) (s u : ℕ) (z : ℤ)
    (hz : z ∈ Ioc (A.lo b) (A.hi b))
    (hn : ∀ z t, A.lo b < z → z ≤ t → t ≤ A.hi b →
      A.test b (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
        s u (b*A.K) (b*A.g) t) →
      A.test b (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
        s u (b*A.K) (b*A.g) z)) :
    z ≤ A.cappedBlock b cap coin π s u ↔
      z ≤ A.lo b+cap.cutoff+(if coin then 1 else 0) ∧
        A.test b (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
          s u (b*A.K) (b*A.g) z) := by
  rw [CompletedOrderData.cappedBlock,le_min_iff,lastPassing_survival _ hz hn,and_comm]

/-- Uniform two-part intervals of fixed lengths have the same row law
as the corresponding zero-start block. -/
theorem ordered_chainBlock_marginal (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (s u K g : ℕ) (z : ℤ)
    (hs : s+((K : ℤ)+z).toNat ≤ m) (hu : u+((g : ℤ)-z).toNat ≤ N)
    (f : Row n → ℝ) :
    (𝔼 π : OrderPair m N, f (chainBlock (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ)
      s u K g z)) =
    𝔼 π : OrderPair m N, f (chainBlock (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ)
      0 0 K g z) := by
  let a := ((K : ℤ)+z).toNat
  let b := ((g : ℤ)-z).toNat
  let F (X : Row m) (Y : Row N) := f (X.map σ ∪ Y.map τ)
  have h₁ : 0+a ≤ m := by dsimp [a]; omega
  have h₂ : 0+b ≤ N := by dsimp [b]; omega
  have hs' : s+a ≤ m := hs
  have hu' : u+b ≤ N := hu
  simp only [chainBlock,orderInterval,← map_map]
  change (𝔼 π : OrderPair m N, F (orderInterval π.1.toEmbedding s a)
      (orderInterval π.2.toEmbedding u b)) =
    𝔼 π : OrderPair m N, F (orderInterval π.1.toEmbedding 0 a)
      (orderInterval π.2.toEmbedding 0 b)
  simp only [← univ_product_univ,expect_product]
  calc
    _ = (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        F (orderInterval π.toEmbedding s a) (orderPrefix ρ.toEmbedding b)) :=
      expect_congr rfl fun π _ => ordered_interval_marginal hu' (F (orderInterval π.toEmbedding s a))
    _ = (𝔼 ρ : Equiv.Perm (Fin N), 𝔼 π : Equiv.Perm (Fin m),
        F (orderInterval π.toEmbedding s a) (orderPrefix ρ.toEmbedding b)) := expect_comm ..
    _ = (𝔼 ρ : Equiv.Perm (Fin N), 𝔼 π : Equiv.Perm (Fin m),
        F (orderInterval π.toEmbedding 0 a) (orderPrefix ρ.toEmbedding b)) := by
      exact expect_congr rfl fun ρ _ =>
        (ordered_interval_marginal hs' (fun X => F X (orderPrefix ρ.toEmbedding b))).trans
          (ordered_interval_marginal h₁ (fun X => F X (orderPrefix ρ.toEmbedding b))).symm
    _ = (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        F (orderInterval π.toEmbedding 0 a) (orderPrefix ρ.toEmbedding b)) := expect_comm ..
    _ = _ := expect_congr rfl fun π _ =>
      (ordered_interval_marginal h₂ (F (orderInterval π.toEmbedding 0 a))).symm

/-- In the concrete private-coin law the second cutoff has its uniform
baseline marginal whenever the first start is held fixed. -/
theorem completed_capped_block_marginal (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) (coin : Bool) (s u : ℕ) (z : ℤ)
    (hz : z ∈ Icc (A.lo b) (A.hi b))
    (hsize : ∀ t ∈ Ioc (A.lo b) (A.hi b),
      s+(((b*A.K : ℕ) : ℤ)+t).toNat ≤ m ∧ u+(((b*A.g : ℕ) : ℤ)-t).toNat ≤ N)
    (hn : ∀ (π : OrderPair m N) (s' u' : ℕ), (s',u') = (s,u) ∨ (s',u') = (0,0) →
      ∀ z t, A.lo b < z → z ≤ t → t ≤ A.hi b →
        A.test b (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
          s' u' (b*A.K) (b*A.g) t) →
        A.test b (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
          s' u' (b*A.K) (b*A.g) z)) :
    (𝔼 π, if z ≤ A.cappedBlock b cap coin π s u then (1 : ℝ) else 0) =
      𝔼 π, if z ≤ A.cappedBlock b cap coin π 0 0 then (1 : ℝ) else 0 := by
  by_cases he : z = A.lo b
  · subst z
    simp only [(completed_capped_block_bounds A b cap coin _ _ _).1, if_true]
  · have hz' : z ∈ Ioc (A.lo b) (A.hi b) :=
      mem_Ioc.mpr ⟨lt_of_le_of_ne (mem_Icc.mp hz).1 (Ne.symm he), (mem_Icc.mp hz).2⟩
    simp_rw [completed_capped_block_survival A b cap coin _ s u z hz' (hn _ _ _ (Or.inl rfl)),
      completed_capped_block_survival A b cap coin _ 0 0 z hz' (hn _ _ _ (Or.inr rfl))]
    exact ordered_chainBlock_marginal A.inside A.outside s u (b*A.K) (b*A.g) z
      (hsize z hz').1 (hsize z hz').2 (fun X =>
        if z ≤ A.lo b+cap.cutoff+(if coin then 1 else 0) ∧ A.test b X then 1 else 0)

end WindowTree
