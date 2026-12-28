module

public import Joined.TrialPrivatePermutation

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialPrefix (γ : Type*) [Fintype γ] (n : ℕ) : Finset γ :=
  univ.filter fun x => (Fintype.equivFin γ x).val < n

abbrev TrialBlockOrders {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) :=
  Equiv.Perm ↥A × Equiv.Perm ↥(univ \ A)

noncomputable def trialBlock {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (π : Equiv.Perm α) (o : TrialBlockOrders A) (grow : Bool) (n : ℕ) :
    Finset α :=
  if grow then A.map π.toEmbedding ∪
    ((trialPrefix _ n).map o.2.toEmbedding).map
      ((Function.Embedding.subtype _).trans π.toEmbedding)
  else A.map π.toEmbedding \
    ((trialPrefix _ n).map o.1.toEmbedding).map
      ((Function.Embedding.subtype _).trans π.toEmbedding)

theorem trialPrefix_card (γ : Type*) [Fintype γ] (n : ℕ) (hn : n ≤ Fintype.card γ) :
    (trialPrefix γ n).card = n := by
  classical
  refine Eq.trans ?_ (card_range n)
  refine card_bij (fun x _ => (Fintype.equivFin γ x).val) ?_ ?_ ?_
  · exact fun x hx => mem_range.mpr (mem_filter.mp hx).2
  · exact fun _ _ _ _ he => (Fintype.equivFin γ).injective (Fin.ext he)
  · intro i hi
    let y : Fin (Fintype.card γ) := ⟨i,(mem_range.mp hi).trans_le hn⟩
    refine ⟨(Fintype.equivFin γ).symm y,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simpa only [Equiv.apply_symm_apply,y] using (mem_range.mp hi)
    · simp [y]

theorem trial_block_map {α : Type*} [Fintype α] (A : Finset α) (π : Equiv.Perm α) :
    (univ : Finset ↥A).map ((Function.Embedding.subtype _).trans π.toEmbedding) =
      A.map π.toEmbedding := by
  rw [← map_map,univ_eq_attach,attach_map_val]

theorem trial_block_law {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (π : Equiv.Perm α) (grow : Bool) (n : ℕ)
    (hn : n ≤ (if grow then univ \ A else A).card) (f : Finset α → ℝ) :
    (𝔼 o : TrialBlockOrders A, f (trialBlock A π o grow n)) =
      trialPrivateRowTest univ (List.replicate n grow) f (A.map π.toEmbedding) := by
  rw [← univ_product_univ,expect_product]
  cases grow
  · let e : ↥A ↪ α := (Function.Embedding.subtype _).trans π.toEmbedding
    have ht := trial_private_permutation false (A.map π.toEmbedding) e (trial_block_map A π)
      (trialPrefix _ n) f
    rw [trialPrefix_card _ n (by simpa only [Fintype.card_coe,↓reduceIte,Bool.false_eq_true] using hn)] at ht
    simpa only [trialBlock,Bool.false_eq_true,↓reduceIte,e,expect_const (univ_nonempty)] using ht
  · let e : ↥(univ \ A) ↪ α := (Function.Embedding.subtype _).trans π.toEmbedding
    have he : univ.map e = univ \ A.map π.toEmbedding := by
      rw [trial_block_map (univ \ A) π, Finset.map_sdiff, univ_map_equiv_to_embedding]
    have ht := trial_private_permutation true (A.map π.toEmbedding) e he (trialPrefix _ n) f
    rw [trialPrefix_card _ n (by simpa only [Fintype.card_coe,↓reduceIte,Bool.false_eq_true] using hn)] at ht
    simpa only [trialBlock,↓reduceIte,e,expect_const (univ_nonempty)] using ht

end Window.Pairs
