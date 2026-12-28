module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Logic.Equiv.Fintype
public import Joined.InteriorPairPlacement
public import Joined.MergerPoolSampling
public import Joined.Tree.UniformIncidence

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

/-! The embedding orbit and disintegrations are adapted from earlier work on this problem. -/

namespace WindowRanks

/-- Order restriction followed by conditioning on its image gives a
uniform ordered pool at the specified size. -/
private theorem uniform_order_embedding_disintegration {m k : ℕ}
    (e : Fin k ↪ Fin m) (F : (Fin k ↪ Fin m) → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m), F (e.trans π.toEmbedding)) =
      𝔼 U ∈ slice m k, 𝔼 f ∈ (univ : Finset (Fin k ↪ Fin m)).filter
        (fun f => univ.map f = U), F f := by
  classical
  let E := (univ : Finset (Fin k ↪ Fin m))
  let T := slice m k
  let R (f : Fin k ↪ Fin m) (U : Row m) := univ.map f = U
  have he (f : Fin k ↪ Fin m) : univ.map f ∈ T := by
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,card_univ,Fintype.card_fin]⟩
  have hs (f : Fin k ↪ Fin m) : T.filter (R f) = {univ.map f} := by
    ext U
    simp only [mem_filter, mem_singleton, R]
    exact ⟨fun h => h.2.symm,fun h => ⟨by rw [h]; exact he f,h.symm⟩⟩
  have hcard (U : Row m) (hU : U ∈ T) :
      (E.filter (fun f => R f U)).card = (E.filter (fun f => R f (univ.map e))).card := by
    have h := ((mem_powersetCard.mp (he e)).2).trans (mem_powersetCard.mp hU).2.symm
    obtain ⟨σ,hσ⟩ := WindowTree.relabel_row h
    have heq (π : Equiv.Perm (Fin m)) (f : Fin k ↪ Fin m) :
        univ.map (f.trans π.toEmbedding) = π • (univ.map f) := by
      rw [← map_map, map_eq_image]
      rfl
    have hσ' : σ⁻¹ • U = univ.map e := by rw [← hσ,inv_smul_smul]
    symm
    refine card_bij' (fun f _ => f.trans σ.toEmbedding)
      (fun f _ => f.trans ((σ⁻¹ : Equiv.Perm (Fin m))).toEmbedding) ?_ ?_ ?_ ?_
    · intro f hf
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have hh : univ.map f = univ.map e := (mem_filter.mp hf).2
      change univ.map (f.trans σ.toEmbedding) = U
      rw [heq,hh,hσ]
    · intro f hf
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have hh : univ.map f = U := (mem_filter.mp hf).2
      change univ.map (f.trans ((σ⁻¹ : Equiv.Perm (Fin m))).toEmbedding) = univ.map e
      rw [heq,hh,hσ']
    · intro f _
      apply Function.Embedding.ext
      intro i
      exact σ.symm_apply_apply _
    · intro f _
      apply Function.Embedding.ext
      intro i
      exact σ.apply_symm_apply _
  have hE : (𝔼 π : Equiv.Perm (Fin m), F (e.trans π.toEmbedding)) =
      𝔼 f ∈ E, F f := WindowSlices.permutation_expect_embedding e F
  rw [hE]
  have h := WindowTree.expect_regular_incidence E T R (c := 1)
    (fun f _ => by rw [hs,card_singleton]) hcard (fun f _ => F f)
  simpa only [hs,expect_singleton] using h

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
    exact mem_filter.mpr ⟨mem_univ _,(by rw [← map_map]; simp [he])⟩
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
  rw [← univ_product_univ,expect_product]
  let H (d : Fin a ↪ Fin m) :=
    𝔼 V ∈ slice N b, 𝔼 g ∈ (univ : Finset (Fin b ↪ Fin N)).filter (fun g => univ.map g = V), F d g
  calc
    _ = 𝔼 π : Equiv.Perm (Fin m), H (e.trans π.toEmbedding) :=
      expect_congr rfl (fun π _ => uniform_order_embedding_disintegration f (F (e.trans π.toEmbedding)))
    _ = _ := ?_
  rw [uniform_order_embedding_disintegration e H]
  refine expect_congr rfl fun U hU => ?_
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

end WindowRanks
