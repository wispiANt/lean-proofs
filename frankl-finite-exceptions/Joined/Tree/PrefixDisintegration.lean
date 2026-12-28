module

public import Joined.InteriorPairPlacement
public import Joined.MergerPoolSampling
public import Joined.Tree.UniformIncidence

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Order restriction followed by conditioning on its image gives a
uniform ordered pool at the specified size. -/
theorem uniform_order_embedding_disintegration {m k : ℕ}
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
    obtain ⟨σ,hσ⟩ := relabel_row h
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
  have h := expect_regular_incidence E T R (c := 1)
    (fun f _ => by rw [hs,card_singleton]) hcard (fun f _ => F f)
  simpa only [hs,expect_singleton] using h

/-- Two independent orders can be disintegrated on their two pools
at a fixed total rank, retaining independent conditional order draws. -/
theorem uniform_two_order_disintegration {m N a b : ℕ}
    (e : Fin a ↪ Fin m) (f : Fin b ↪ Fin N)
    (F : (Fin a ↪ Fin m) → (Fin b ↪ Fin N) → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      F (e.trans π.1.toEmbedding) (f.trans π.2.toEmbedding)) =
      𝔼 U ∈ slice m a, 𝔼 e' ∈ (univ : Finset (Fin a ↪ Fin m)).filter (fun e' => univ.map e' = U),
        𝔼 V ∈ slice N b, 𝔼 f' ∈ (univ : Finset (Fin b ↪ Fin N)).filter (fun f' => univ.map f' = V),
          F e' f' := by
  rw [← univ_product_univ,expect_product]
  let H (d : Fin a ↪ Fin m) := 𝔼 V ∈ slice N b,
    𝔼 g ∈ (univ : Finset (Fin b ↪ Fin N)).filter (fun g => univ.map g = V), F d g
  calc
    _ = 𝔼 π : Equiv.Perm (Fin m), H (e.trans π.toEmbedding) :=
      expect_congr rfl (fun π _ => uniform_order_embedding_disintegration f (F (e.trans π.toEmbedding)))
    _ = _ := uniform_order_embedding_disintegration e H

end WindowTree
