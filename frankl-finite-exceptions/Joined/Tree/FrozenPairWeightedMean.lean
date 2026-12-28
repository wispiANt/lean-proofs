module

public import Joined.Tree.FrozenPairMean

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The conditional pair trial probability can be used inside any
weight depending on the unordered aggregate at the actual rank. -/
theorem frozen_pair_probability_pairing {m N n K g M L : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (test : Row n → Prop) (z : ℤ)
    (hI : (2*(K : ℤ)+z).toNat ≤ m) (hO : (2*(g : ℤ)-z).toNat ≤ N)
    (w : Row m → Row N → ℝ) :
    let i := (Fin.castLEEmb hI)
    let j := (Fin.castLEEmb hO)
    (𝔼 π : OrderPair m N,
      (if frozenPairTrial ((i.trans π.1.toEmbedding).trans σ) ((j.trans π.2.toEmbedding).trans τ)
        K g M L test z then (1 : ℝ) else 0)*
          w (univ.map (i.trans π.1.toEmbedding)) (univ.map (j.trans π.2.toEmbedding))) =
      𝔼 U ∈ slice m (2*(K : ℤ)+z).toNat, 𝔼 V ∈ slice N (2*(g : ℤ)-z).toNat,
        frozenPairProbability σ τ K g M L test z U V*w U V := by
  intro i j
  let k := (2*(K : ℤ)+z).toNat
  let l := (2*(g : ℤ)-z).toNat
  let G (s : Fin k ↪ Fin m) (t : Fin l ↪ Fin N) : ℝ :=
    if frozenPairTrial (s.trans σ) (t.trans τ) K g M L test z then 1 else 0
  let H (s : Fin k ↪ Fin m) (t : Fin l ↪ Fin N) : ℝ :=
    G s t*w (univ.map s) (univ.map t)
  change (𝔼 π : OrderPair m N, H (i.trans π.1.toEmbedding) (j.trans π.2.toEmbedding)) = _
  rw [frozen_two_order_uniform i j H]
  refine expect_congr rfl fun U hu => expect_congr rfl fun V hv => ?_
  have hU := (mem_powersetCard.mp hu).2
  have hV := (mem_powersetCard.mp hv).2
  rw [dite_eq_left (And.intro hU hV)]
  let e := (U.orderEmbOfFin hU).toEmbedding
  let d := (V.orderEmbOfFin hV).toEmbedding
  change (𝔼 π : Equiv.Perm (Fin k) × Equiv.Perm (Fin l),
    H (π.1.toEmbedding.trans e) (π.2.toEmbedding.trans d)) = _
  have hm (s : Equiv.Perm (Fin k)) : univ.map (s.toEmbedding.trans e) = U := by
    rw [permuted_order_labels]
    exact map_orderEmbOfFin_univ ..
  have hn (s : Equiv.Perm (Fin l)) : univ.map (s.toEmbedding.trans d) = V := by
    rw [permuted_order_labels]
    exact map_orderEmbOfFin_univ ..
  simp only [H,hm,hn,← expect_mul]
  congr 1
  have hmean {k l : ℕ} (U : Row m) (V : Row N) (hU : U.card = k) (hV : V.card = l) :
      (𝔼 π : Equiv.Perm (Fin k) × Equiv.Perm (Fin l),
        if frozenPairTrial ((π.1.toEmbedding.trans (U.orderEmbOfFin hU).toEmbedding).trans σ)
          ((π.2.toEmbedding.trans (V.orderEmbOfFin hV).toEmbedding).trans τ) K g M L test z
          then (1 : ℝ) else 0) = frozenPairProbability σ τ K g M L test z U V := by
    subst k
    subst l
    unfold frozenPairProbability
    simp only [Fintype.expect_eq_sum_div_card,Function.Embedding.trans_assoc]
    exact congrArg (· / _) (sum_congr rfl fun _ _ => by split_ifs with h <;> simp [h])
  exact hmean U V hU hV

end WindowTree
