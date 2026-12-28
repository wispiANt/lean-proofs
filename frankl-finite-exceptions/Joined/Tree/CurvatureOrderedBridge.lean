module

public import Joined.Tree.ConditionalSubframe
public import Joined.Tree.CurvatureAggregateEndpoint

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Conditional on the image of a revealed set, an ambient
permutation carries its complement onto the opposite cell. -/
theorem conditional_complement_order_fiber {m : ℕ} (A U : Row m) :
    ((univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • A = U)) =
      (univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • Aᶜ = Uᶜ) := by
  ext p
  simp only [mem_filter,mem_univ,true_and]
  have he : p • Aᶜ = (p • A)ᶜ := by
    ext z
    simp only [← image_smul,mem_image,mem_compl]
    constructor
    · rintro ⟨y,hy,rfl⟩ ⟨x,hx,he⟩
      exact hy ((p.injective (show p x = p y from he)) ▸ hx)
    · intro hz
      exact ⟨p.symm z,fun hy => hz ⟨p.symm z,hy,p.apply_symm_apply z⟩,p.apply_symm_apply z⟩
  rw [he,compl_inj_iff]

/-- When a revealed frame shrinks to a smaller nested frame, the
removed block is uniform within the specified revealed labels. -/
theorem conditional_order_contraction {m d : ℕ}
    (A B U : Row m) (hB : B ⊆ A) (hd : (A \ B).card = d) (hU : A.card = U.card)
    (F : Row m → ℝ) :
    (𝔼 p ∈ (univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • A = U), F (p • B)) =
      𝔼 X ∈ U.powersetCard d, F (U \ X) := by
  let S := (univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • A = U)
  have hs : A \ B ∈ A.powersetCard d := mem_powersetCard.mpr ⟨sdiff_subset,hd⟩
  have hface (p : Equiv.Perm (Fin m)) (hp : p ∈ S) : p • B = U \ p • (A \ B) := by
    have hp' : p • A = U := (mem_filter.mp hp).2
    rw [← hp']
    have hperm (X Y : Row m) : p • (X \ Y) = p • X \ p • Y := by
      simp only [← image_smul]
      exact image_sdiff X Y p.injective
    rw [← hperm,Finset.sdiff_sdiff_eq_self hB]
  calc
    _ = 𝔼 p ∈ S, F (U \ p • (A \ B)) := expect_congr rfl fun p hp => congrArg F (hface p hp)
    _ = _ := conditional_subframe_order A U (A \ B) hs hU (fun X => F (U \ X))

/-- When a revealed frame grows to a larger nested frame, the added
block is uniform in the unused part of the same ambient order. -/
theorem conditional_order_expansion {m d : ℕ}
    (A B U : Row m) (hB : A ⊆ B) (hd : (B \ A).card = d) (hU : A.card = U.card)
    (F : Row m → ℝ) :
    (𝔼 p ∈ (univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • A = U), F (p • B)) =
      𝔼 X ∈ Uᶜ.powersetCard d, F (U ∪ X) := by
  let S := (univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • A = U)
  have hs : B \ A ∈ Aᶜ.powersetCard d :=
    mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2,hd⟩
  have hface (p : Equiv.Perm (Fin m)) (hp : p ∈ S) : p • B = U ∪ p • (B \ A) := by
    have hp' : p • A = U := (mem_filter.mp hp).2
    rw [← hp']
    simp only [← image_smul,← image_union,union_sdiff_of_subset hB]
  calc
    _ = 𝔼 p ∈ S, F (U ∪ p • (B \ A)) := expect_congr rfl fun p hp => congrArg F (hface p hp)
    _ = _ := by
      rw [show S = _ from conditional_complement_order_fiber A U]
      apply conditional_subframe_order Aᶜ Uᶜ (B \ A) hs _ (fun X => F (U∪X))
      rw [card_compl,card_compl,hU]

/-- Moving from one specified rank to another along actual
conditional orders grows one part and shrinks the other by
independent uniform blocks. -/
theorem curvature_conditional_order_bridge {m N d : ℕ}
    (A B U : Row m) (C D V : Row N) (hB : A ⊆ B) (hD : D ⊆ C)
    (hdI : (B \ A).card = d) (hdO : (C \ D).card = d)
    (hU : A.card = U.card) (hV : C.card = V.card)
    (F : Row m → Row N → ℝ) :
    (𝔼 p ∈ (univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • A = U),
      𝔼 q ∈ (univ : Finset (Equiv.Perm (Fin N))).filter (fun q => q • C = V),
        F (p • B) (q • D)) =
      𝔼 X ∈ Uᶜ.powersetCard d, 𝔼 Y ∈ V.powersetCard d, F (U∪X) (V \ Y) := by
  calc
    _ = 𝔼 p ∈ (univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • A = U),
        𝔼 Y ∈ V.powersetCard d, F (p • B) (V \ Y) := expect_congr rfl fun p _ =>
          conditional_order_contraction C D V hD hdO hV (F (p • B))
    _ = _ := conditional_order_expansion A B U hB hdI hU
      (fun X => 𝔼 Y ∈ V.powersetCard d, F X (V \ Y))

end WindowTree
