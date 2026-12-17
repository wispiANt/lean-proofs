module
public import TreeSwitch.Finite
public import TreeSwitch.Groups

@[expose] public section
namespace TreeSwitch
open Finset Matrix Module
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem root_support (G : SimpleGraph V) [DecidableRel G.Adj] {l : ℝ}
    (hl : l ∈ (G.adjMatrix ℝ).charpoly.roots) :
    (supportAt (G.adjMatrix ℝ) l).Nonempty := by
  have pos := Multiset.count_pos.mpr hl
  rw [root_count _ (isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix)] at pos
  have ne : End.eigenspace (G.adjMatrix ℝ).mulVecLin l ≠ ⊥ := by
    intro e
    rw [e] at pos
    simp at pos
  obtain ⟨x,hx,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨i,a⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact n (funext h)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,x,End.mem_eigenspace_iff.mp hx,a⟩⟩

theorem of_cube (cube : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (H : Finset ℝ),
    CubeBound A H (supportAt A)) : BoundedMissedMultiplicity := by
  obtain ⟨F,hf⟩ := finite_low 32
  obtain ⟨D,hd⟩ := finite_low (8 * (4 * F.card) + 1)
  apply of_grouped F D
  intro n G inst ht
  let A := G.adjMatrix ℝ
  let T := A.charpoly.roots.toFinset.filter fun l => 32 ≤ energy l
  have sur : (↑T : Set ℝ).SurjOn (minpoly ℚ) (T.image (minpoly ℚ)) := by
    intro q hq
    exact mem_image.mp hq
  obtain ⟨H,sub,inj,rep⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ sur
  have hi (i : ℝ) (h : i ∈ H) : i ∈ A.charpoly.roots ∧ 32 ≤ energy i :=
    ⟨Multiset.mem_toFinset.mp (mem_filter.mp (sub h)).1,(mem_filter.mp (sub h)).2⟩
  have int (i : ℝ) (h : i ∈ H) : IsIntegral ℚ i :=
    (root_data G (hi i h).1).1.tower_top
  refine ⟨H,supportAt A,energy,fun i h => (hi i h).2,?_,cube A H,?_,?_⟩
  · choose x hx hs using full_support A
    refine grouped_pairs ht H orbit _ x ?_ (fun i h => root_support G (hi i h).1)
      (fun _ _ l _ => hx l) ?_
    · intro i h j k ne
      apply disjoint_left.mpr
      intro l a b
      exact ne (inj h k (((orbit_mem (int i h) l).mp a).trans
        ((orbit_mem (int j k) l).mp b).symm))
    intro i h l a
    exact (hs l).trans (conjugate_support G ((orbit_mem (int i h) l).mp a).symm)
  · intro i h a
    have e := root_data G (hi i h).1
    exact hd i e.1 e.2.1 (by push_cast at *; exact a)
  intro s high l hl out
  have e := root_data G hl
  have a : 32 ≤ energy l := le_of_not_gt fun h => out (hf l e.1 e.2.1 (by simpa using h))
  have mem : minpoly ℚ l ∈ H.image (minpoly ℚ) := by
    rw [rep]
    exact mem_image_of_mem _ (show l ∈ T from mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hl,a⟩)
  obtain ⟨i,h,b⟩ := mem_image.mp mem
  exact (conjugate_hits G s b).mp (high i h)
end TreeSwitch
