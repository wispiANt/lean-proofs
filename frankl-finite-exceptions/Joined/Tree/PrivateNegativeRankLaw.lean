module

public import Joined.Tree.ActualCutoffMean
public import Joined.Tree.ActualPrivateMarginal

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- Read the negative-rank prefix of an order with its central
row specified. The inside sample is contained in that row, and
the outside sample extends the specified outside half. -/
theorem actual_private_negative_rank_pool {m N n : ℕ} (A : CompletedOrderData m N n)
    (U : Row m) (V : Row N) (hU : U ∈ slice m A.K) (hV : V ∈ slice N A.g)
    (j : ℕ) (hj : j ≤ A.K) (hK : A.K ≤ m) (hg : A.g+j ≤ N) (F : Row n → ℝ) :
    (𝔼 p ∈ privateTrialOrders A.K A.g false U V, F (A.pool 1 p (-(j : ℤ)))) =
      𝔼 X ∈ U.powersetCard (A.K-j), 𝔼 Y ∈ Vᶜ.powersetCard j,
        F (X.map A.inside ∪ (V∪Y).map A.outside) := by
  let I := orderInterval (Function.Embedding.refl (Fin m)) 0 A.K
  let O := orderInterval (Function.Embedding.refl (Fin N)) 0 A.g
  let X := orderInterval (Function.Embedding.refl (Fin m)) 0 (A.K-j)
  let Y := orderInterval (Function.Embedding.refl (Fin N)) A.g j
  let S := (univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • I = U)
  let T := (univ : Finset (Equiv.Perm (Fin N))).filter (fun p => p • O = V)
  have hsubI : X ∈ I.powersetCard (A.K-j) := mem_powersetCard.mpr ⟨by
    intro x hx
    simp only [X,I,orderInterval,map_refl,mem_filter,mem_univ,true_and,zero_le,zero_add] at hx ⊢
    omega,orderInterval_card _ (by omega)⟩
  have hsubO : Y ∈ Oᶜ.powersetCard j := mem_powersetCard.mpr ⟨by
    intro x hx
    simp only [Y,O,orderInterval,map_refl,mem_filter,mem_univ,true_and,zero_le,zero_add,mem_compl] at hx ⊢
    omega,orderInterval_card _ (by omega)⟩
  have hIc : I.card = U.card := (orderInterval_card _ (by omega)).trans (mem_powersetCard.mp hU).2.symm
  have hOc : O.card = V.card := (orderInterval_card _ (by omega)).trans (mem_powersetCard.mp hV).2.symm
  have hcomp : Oᶜ.card = Vᶜ.card := by rw [card_compl,card_compl,hOc]
  have hT : T = (univ : Finset (Equiv.Perm (Fin N))).filter (fun p => p • Oᶜ = Vᶜ) := by
    ext p
    simp only [T,mem_filter,mem_univ,true_and]
    have hc (Z : Row N) : p • Zᶜ = (p • Z)ᶜ := by
      ext z
      simp only [← image_smul,mem_image,mem_compl]
      constructor
      · rintro ⟨y,hy,rfl⟩ ⟨x,hx,he⟩
        exact hy ((p.injective (show p x = p y from he)) ▸ hx)
      · intro hz
        refine ⟨p.symm z,fun hy => hz ⟨p.symm z,hy,p.apply_symm_apply z⟩,p.apply_symm_apply z⟩
    rw [hc,compl_inj_iff]
  have hY : orderInterval (Function.Embedding.refl (Fin N)) 0 (A.g+j) = O∪Y := by
    ext x
    simp only [O,Y,orderInterval,map_refl,mem_filter,mem_univ,true_and,zero_le,zero_add,mem_union]
    omega
  have hpool (p : OrderPair m N) :
      A.pool 1 p (-(j : ℤ)) =
        (p.1 • X).map A.inside ∪ (p.2 • (O∪Y)).map A.outside := by
    simp only [CompletedOrderData.pool,chainPool,one_mul,sub_neg_eq_add,
      show ((A.K : ℤ)+(-(j : ℤ))).toNat = A.K-j by omega,
      show ((A.g : ℤ)+(j : ℤ)).toNat = A.g+j by omega,← hY]
    have hpre {a b : ℕ} (σ : Fin a ↪ Fin b) (p : Equiv.Perm (Fin a)) (k : ℕ) :
        orderPrefix (p.toEmbedding.trans σ) k =
          (p • orderInterval (Function.Embedding.refl (Fin a)) 0 k).map σ := by
      rw [← interval_using_permutation]
      simp only [orderInterval,orderPrefix,map_map,zero_le,true_and,zero_add]
    rw [hpre,hpre,hY]
  change (𝔼 p ∈ S ×ˢ T, F (A.pool 1 p (-(j : ℤ)))) = _
  rw [expect_product]
  calc
    _ = 𝔼 p ∈ S, 𝔼 q ∈ T,
        F ((p • X).map A.inside ∪ (V∪q • Y).map A.outside) := by
      refine expect_congr rfl fun p _ => expect_congr rfl fun q hq => ?_
      have hq' := (mem_filter.mp hq).2
      rw [hpool]
      simp only [← image_smul, image_union] at hq' ⊢
      rw [hq']
    _ = 𝔼 p ∈ S, 𝔼 Z ∈ Vᶜ.powersetCard j,
        F ((p • X).map A.inside ∪ (V∪Z).map A.outside) := by
      refine expect_congr rfl fun p _ => ?_
      rw [hT]
      exact conditional_subframe_order Oᶜ Vᶜ Y hsubO hcomp (fun Z => F ((p • X).map A.inside ∪ (V∪Z).map A.outside))
    _ = _ := conditional_subframe_order I U X hsubI hIc
      (fun W => 𝔼 Z ∈ Vᶜ.powersetCard j, F (W.map A.inside ∪ (V∪Z).map A.outside))

end WindowTree
