module

public import GeneralPosition.Tverberg

@[expose] public section

open Set Module Function
namespace Cascade
variable {d r : ℕ} {X : Finset (Point d)} {x : Point d}

/-- Common part of every hull on X containing x. This finite family
gives a direct alternative to choosing a generic point in a patch. -/
def cell (X : Finset (Point d)) (x : Point d) : Set (Point d) :=
  {y | ∀ A : Set (Point d), A ⊆ ↑X → x ∈ convexHull ℝ A → y ∈ convexHull ℝ A}

theorem mem_cell (X : Finset (Point d)) (x : Point d) : x ∈ cell X x :=
  fun _ _ h => h

theorem cell_convex (X : Finset (Point d)) (x : Point d) : Convex ℝ (cell X x) :=
  fun _ hy _ hz _ _ ha hb hab A hs hx =>
    convex_convexHull ℝ A (hy A hs hx) (hz A hs hx) ha hb hab

theorem cell_subset_T (hx : x ∈ T X r) : cell X x ⊆ T X r := by
  obtain ⟨A,hs,hd,ha⟩ := hx
  exact fun _ hy => ⟨A,hs,hd,fun i => hy _ (hs i) (ha i)⟩

theorem finite_cells (X : Finset (Point d)) : (range (cell X)).Finite := by
  let hulls := (convexHull ℝ) '' 𝒫 (X : Set (Point d))
  have hf : hulls.Finite := X.finite_toSet.powerset.image _
  apply (hf.powerset.image (fun C => ⋂₀ C)).subset
  rintro _ ⟨x,rfl⟩
  refine ⟨{s ∈ hulls | x ∈ s}, fun _ hs => hs.1, ?_⟩
  ext y
  constructor
  · exact fun h A hs hx => mem_sInter.mp h _ ⟨⟨A,hs,rfl⟩,hx⟩
  · intro h
    apply mem_sInter.mpr
    rintro _ ⟨⟨A,hs,rfl⟩,hx⟩
    exact h A hs hx

theorem maximal_cell (hne : (T X r).Nonempty) :
    ∃ x ∈ T X r, dimH (cell X x) = dimH (T X r) := by
  let I := cell X '' T X r
  have hi : I.Finite := (finite_cells X).subset (image_subset_range _ _)
  let _ : Finite ↥I := hi.to_subtype
  let _ : Nonempty ↥I := (hne.image _).to_subtype
  have he : T X r = ⋃ i : ↥I, i.val := by
    ext y
    constructor
    · exact fun hy => mem_iUnion.mpr ⟨⟨cell X y,y,hy,rfl⟩, mem_cell X y⟩
    · intro hy
      obtain ⟨⟨_,x,hx,rfl⟩,hc⟩ := mem_iUnion.mp hy
      exact cell_subset_T hx hc
  obtain ⟨⟨_,x,hx,rfl⟩,hm⟩ := exists_eq_ciSup_of_finite (f := fun i : ↥I => dimH i.val)
  exact ⟨x,hx,hm.trans ((dimH_iUnion _).symm.trans (congrArg dimH he.symm))⟩

/-- Every convex enlargement inside the region stays in the same flat.
In particular this applies to any fixed packing through the chosen point. -/
theorem no_escape (hm : dimH (cell X x) = dimH (T X r))
    {C : Set (Point d)} (hc : Convex ℝ C) (hsub : cell X x ⊆ C) (ht : C ⊆ T X r) :
    affineSpan ℝ (cell X x) = affineSpan ℝ C := by
  have hn : (cell X x).Nonempty := ⟨x,mem_cell X x⟩
  have he := le_antisymm (dimH_mono hsub) ((dimH_mono ht).trans_eq hm.symm)
  rw [Real.Convex.dimH_eq_finrank_vectorSpan (cell_convex X x) hn,
    Real.Convex.dimH_eq_finrank_vectorSpan hc (hn.mono hsub)] at he
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _
    (hn.affineSpan ℝ) (affineSpan_mono ℝ hsub)
  rw [direction_affineSpan, direction_affineSpan]
  exact Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hsub) (by exact_mod_cast he)

theorem packing_no_escape (hm : dimH (cell X x) = dimH (T X r))
    (A : Fin r → Set (Point d)) (hs : ∀ i, A i ⊆ ↑X)
    (hd : Pairwise (Disjoint on A)) (hx : ∀ i, x ∈ convexHull ℝ (A i))
    {y : Point d} (hy : ∀ i, y ∈ convexHull ℝ (A i)) :
    y ∈ affineSpan ℝ (cell X x) := by
  let C := ⋂ i, convexHull ℝ (A i)
  have hc : Convex ℝ C := convex_iInter fun _ => convex_convexHull ℝ _
  have hs' : cell X x ⊆ C := fun _ hz => mem_iInter.mpr (fun i => hz _ (hs i) (hx i))
  have ht : C ⊆ T X r := fun _ hz => ⟨A,hs,hd,mem_iInter.mp hz⟩
  rw [no_escape hm hc hs' ht]
  exact subset_affineSpan ℝ _ (mem_iInter.mpr hy)

end Cascade
