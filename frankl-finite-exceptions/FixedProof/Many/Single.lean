module

-- Adapted from erdos-frankl-cross EF.Single (Apache-2.0). Local imports and reduced scope.
public import FixedProof.Many.Weight
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

open Finset
namespace MEF
variable {n r t u a : ℕ} {F : Family n}

theorem Shape.cross (hs : Shape r t a F) (ht : t ≤ n) : Cross t (fun _ : Fin r => F) := by
  obtain ⟨C,hc,rfl⟩ := hs
  apply (cross_iff ht _).mpr
  simp only [dual_omissions]
  apply balls_union
  have h := card_finset_fin_le C
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hc]
  omega

theorem Shape.weight {R : Type} [CommSemiring R] (hs : Shape r t a F) (w : R) :
    MEF.weight w (dual F) = single w r n t a := by
  obtain ⟨C,hc,rfl⟩ := hs
  rw [dual_omissions,weight_ball,hc,single,Nat.sub_add_eq]

theorem Shape.card (hs : Shape r t a F) : F.card = single (1 : ℕ) r n t a := by
  simpa using hs.weight (1 : ℕ)

/-- Up to the first full group, one witness for each label of a putative
oversized support fits into a transversal. Repetitions fill unused slots. -/
theorem small_support (hu : u < r) (h : UnionBound u (fun _ : Fin r => F)) :
    (F.biUnion id).card ≤ u := by
  by_contra! hbig
  obtain ⟨W,hw,hwc⟩ := exists_subset_card_eq (show u+1 ≤ (F.biUnion id).card from hbig)
  have hmem (x : W) : ∃ X ∈ F, x.val ∈ X := mem_biUnion.mp (hw x.property)
  choose X hx hm using hmem
  have hc : Fintype.card W = u+1 := by simp [hwc]
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card W ≤ Fintype.card (Fin r) by rw [Fintype.card_fin]; omega)
  let f := Function.invFun e
  have hf : Function.Surjective f := (Function.leftInverse_invFun e.injective).surjective
  have sub : W ⊆ univ.biUnion (fun i => X (f i)) := by
    intro x hxx
    obtain ⟨i,hi⟩ := hf ⟨x,hxx⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,by rw [hi]; exact hm _⟩
  have := (card_le_card sub).trans (h _ fun i => hx _)
  omega

end MEF
