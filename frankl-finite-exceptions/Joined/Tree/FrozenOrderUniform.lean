module

public import Joined.Tree.PrefixDisintegration
public import Joined.Tree.UniformGreedyCaps

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- An embedding with image U is a uniform ordering of U when
sampled uniformly from its image fiber. -/
theorem frozen_embedding_uniform_order {m k : ℕ}
    (U : Row m) (hU : U.card = k) (F : (Fin k ↪ Fin m) → ℝ) :
    let e := (U.orderEmbOfFin hU).toEmbedding
    (𝔼 f ∈ (univ : Finset (Fin k ↪ Fin m)).filter (fun f => univ.map f = U), F f) =
      𝔼 π : Equiv.Perm (Fin k), F (π.toEmbedding.trans e) := by
  classical
  intro e
  have he : univ.map e = U := map_orderEmbOfFin_univ U hU
  symm
  refine expect_nbij (fun π : Equiv.Perm (Fin k) => π.toEmbedding.trans e) ?_ ?_ ?_ ?_
  · intro π _
    exact mem_filter.mpr ⟨mem_univ _,permuted_order_labels e π |>.trans he⟩
  · intro π _
    rfl
  · intro π _ ρ _ hr
    apply Equiv.ext
    intro i
    exact e.injective (congrArg (fun f : Fin k ↪ Fin m => f i) hr)
  · intro f hf
    have hf' : univ.map f = U := (mem_filter.mp hf).2
    have hr : Set.range f = Set.range e := by
      ext x
      change (∃ i, f i = x) ↔ ∃ i, e i = x
      simpa only [mem_map,mem_univ,true_and] using
        (show x ∈ univ.map f ↔ x ∈ univ.map e by rw [hf',he])
    let π := ((Equiv.ofInjective f f.injective).trans (Set.equivOfEq hr)).trans
      (Equiv.ofInjective e e.injective).symm
    refine ⟨π,mem_univ _,?_⟩
    apply Function.Embedding.ext
    intro i
    exact congrArg Subtype.val ((Equiv.ofInjective e e.injective).apply_symm_apply
      ((Set.equivOfEq hr) ((Equiv.ofInjective f f.injective) i)))

end WindowTree

namespace WindowTree

/-- Disintegrate the two independent ambient orders by the images
of two restricted position sets, and replace the fiber by a pair
of uniform permutations of the frozen labels. -/
theorem frozen_two_order_uniform {m N a b : ℕ}
    (e : Fin a ↪ Fin m) (f : Fin b ↪ Fin N) (F : (Fin a ↪ Fin m) → (Fin b ↪ Fin N) → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      F (e.trans π.1.toEmbedding) (f.trans π.2.toEmbedding)) =
      𝔼 U ∈ slice m a,
        𝔼 V ∈ slice N b,
          if h : U.card = a ∧ V.card = b then
            𝔼 π : Equiv.Perm (Fin a) × Equiv.Perm (Fin b),
              F (π.1.toEmbedding.trans ((U.orderEmbOfFin h.1).toEmbedding))
                (π.2.toEmbedding.trans ((V.orderEmbOfFin h.2).toEmbedding))
          else 0 := by
  rw [uniform_two_order_disintegration]
  refine expect_congr rfl fun U hU => ?_
  let H (d : Fin a ↪ Fin m) :=
    𝔼 V ∈ slice N b, 𝔼 g ∈ (univ : Finset (Fin b ↪ Fin N)).filter (fun g => univ.map g = V), F d g
  have hUc := (mem_powersetCard.mp hU).2
  rw [show (𝔼 d ∈ (univ : Finset (Fin a ↪ Fin m)).filter (fun d => univ.map d = U), H d) =
    𝔼 π : Equiv.Perm (Fin a), H (π.toEmbedding.trans (U.orderEmbOfFin hUc).toEmbedding)
    from frozen_embedding_uniform_order U hUc H]
  unfold H
  rw [expect_comm]
  refine expect_congr rfl fun V hV => ?_
  have hVc := (mem_powersetCard.mp hV).2
  rw [dite_eq_left ⟨hUc,hVc⟩,← univ_product_univ,expect_product]
  exact expect_congr rfl (fun π _ => frozen_embedding_uniform_order V hVc
    (F (π.toEmbedding.trans (U.orderEmbOfFin hUc).toEmbedding)))

end WindowTree
