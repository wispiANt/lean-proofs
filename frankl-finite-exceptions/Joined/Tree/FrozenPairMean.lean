module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic
public import Joined.Tree.CompletedNodeLaw
public import Joined.Tree.FrozenOrderUniform
public import Joined.Tree.FrozenPairTrial
public import Joined.Tree.GreedyCutoffs
public import Joined.Tree.GreedyOrders
public import Joined.Tree.LastPassing

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The conditional probability of a passing trial at an aggregate
of the fixed rank, with independent orders of its two label sets. -/
noncomputable def frozenPairProbability {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (K g M L : ℕ) (test : Row n → Prop) (z : ℤ) (U : Row m) (V : Row N) : ℝ := by
  letI : CharZero ℝ := poolExpectCharZero
  exact 𝔼 π : Equiv.Perm (Fin U.card) × Equiv.Perm (Fin V.card),
    @ite ℝ (frozenPairTrial (π.1.toEmbedding.trans ((U.orderEmbOfFin rfl).toEmbedding.trans σ))
      (π.2.toEmbedding.trans ((V.orderEmbOfFin rfl).toEmbedding.trans τ)) K g M L test z)
      (Classical.propDecidable _) 1 0

private theorem frozen_pair_probability_size {m N n : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (K g M L : ℕ)
    (test : Row n → Prop) (z : ℤ) (U : Row m) (V : Row N)
    (k l : ℕ) (hU : U.card = k) (hV : V.card = l) :
    (𝔼 π : Equiv.Perm (Fin k) × Equiv.Perm (Fin l),
      if frozenPairTrial ((π.1.toEmbedding.trans (U.orderEmbOfFin hU).toEmbedding).trans σ)
        ((π.2.toEmbedding.trans (V.orderEmbOfFin hV).toEmbedding).trans τ) K g M L test z
      then (1 : ℝ) else 0) = frozenPairProbability σ τ K g M L test z U V := by
  subst k
  subst l
  unfold frozenPairProbability
  simp only [Fintype.expect_eq_sum_div_card,Function.Embedding.trans_assoc]
  exact congrArg (· / _) (sum_congr rfl (fun _ _ => by split_ifs with h <;> simp [h]))

/-- The survival of the greedy pair at one rank has exactly the
mean of the conditional trial probability at that rank. -/
theorem frozen_pair_probability_marginal {m N n K g M L : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (test : Row n → Prop) (z : ℤ)
    (hz : z ∈ Icc (-(M : ℤ)-M) ((L : ℤ)+L))
    (hI : ((2*(K : ℤ)+z).toNat) ≤ m) (hO : ((2*(g : ℤ)-z).toNat) ≤ N)
    (hK : M ≤ K) (hg : L ≤ g)
    (hn₁ : ∀ π : OrderPair m N, ∀ i j, -(M : ℤ) < i → i ≤ j → j ≤ L →
      test (chainPool (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ) K g j) →
      test (chainPool (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ) K g i))
    (hn₂ : ∀ π : OrderPair m N, ∀ k ∈ Icc (-(M : ℤ)) (L : ℤ), ∀ i j, -(M : ℤ) < i → i ≤ j → j ≤ L →
      test (chainBlock (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ)
        ((K : ℤ)+k).toNat ((g : ℤ)-k).toNat K g j) →
      test (chainBlock (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ)
        ((K : ℤ)+k).toNat ((g : ℤ)-k).toNat K g i)) :
    let X (π : OrderPair m N) :=
      let t := greedyRankCutoffs (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ)
        K g K g (-(M : ℤ)) L L (-(M : ℤ)) L L test test
      t.1+t.2
    (𝔼 π, if z ≤ X π then (1 : ℝ) else 0) =
      𝔼 U ∈ slice m (2*(K : ℤ)+z).toNat,
        𝔼 V ∈ slice N (2*(g : ℤ)-z).toNat,
          frozenPairProbability σ τ K g M L test z U V := by
  intro X
  let F (s : Fin (2*(K : ℤ)+z).toNat ↪ Fin m) (t : Fin (2*(g : ℤ)-z).toNat ↪ Fin N) : ℝ :=
    if frozenPairTrial (s.trans σ) (t.trans τ) K g M L test z then 1 else 0
  have he (π : OrderPair m N) :
      (if z ≤ X π then (1 : ℝ) else 0) =
        F ((Fin.castLEEmb hI).trans π.1.toEmbedding) ((Fin.castLEEmb hO).trans π.2.toEmbedding) := by
    have h := frozen_pair_trial_greedy (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ)
      test z hz hI hO hK hg (hn₁ π) (hn₂ π)
    change z ≤ X π ↔ _ at h
    have h' : z ≤ X π ↔ frozenPairTrial
        (((Fin.castLEEmb hI).trans π.1.toEmbedding).trans σ)
        (((Fin.castLEEmb hO).trans π.2.toEmbedding).trans τ) K g M L test z := by
      simpa only [Function.Embedding.trans_assoc] using h
    by_cases hx : z ≤ X π
    · simp only [F,ite_eq_left hx,ite_eq_left (h'.mp hx)]
    · simp only [F,ite_eq_right hx,ite_eq_right (mt h'.mpr hx)]
  rw [expect_congr rfl (fun π _ => he π),frozen_two_order_uniform _ _ F]
  refine expect_congr rfl fun U hU => expect_congr rfl fun V hV => ?_
  have hU' := (mem_powersetCard.mp hU).2
  have hV' := (mem_powersetCard.mp hV).2
  rw [dite_eq_left (And.intro hU' hV')]
  exact frozen_pair_probability_size σ τ K g M L test z U V _ _ hU' hV'

end WindowTree
