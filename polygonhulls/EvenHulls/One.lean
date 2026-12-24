module

public import EvenHulls.Interior

@[expose] public section
noncomputable section
namespace EvenHulls
open MeasureTheory Set

theorem packing_one {m : ℕ} {r : ℝ} (hr : 0 < r) (p : Fin 1 → Point) (t : Fin 1 → ℝ) :
    packing m r p t := by
  refine ⟨hr, fun i j h => False.elim (h (Subsingleton.elim i j)), ?_⟩
  intro i j
  rw [Subsingleton.elim i j]

theorem values_one {m : ℕ} (hm : 4 ≤ m) : values m 1 = {1} := by
  have h (r : ℝ) (hr : 0 < r) (p : Fin 1 → Point) (t : Fin 1 → ℝ) (i : Fin 1) :
      volume.real (convexHull ℝ (⋃ j, cell m r (p j) (t j))) /
        volume.real (cell m r (p i) (t i)) = 1 := by
    have he : (⋃ j, cell m r (p j) (t j)) = cell m r (p i) (t i) := by
      exact Subset.antisymm (iUnion_subset fun j => by rw [Subsingleton.elim j i])
        (subset_iUnion (fun j => cell m r (p j) (t j)) i)
    rw [he, (show Convex ℝ (cell m r (p i) (t i)) from convex_convexHull ℝ _).convexHull_eq,
      div_self (area_cell_pos hm hr _ _).ne']
  ext x
  constructor
  · rintro ⟨r,p,t,i,hp,rfl⟩
    exact h r hp.1 p t i
  · rintro (rfl : x = 1)
    exact ⟨1,0,0,0,packing_one one_pos _ _, (h _ one_pos _ _ _).symm⟩

theorem maximum_one (m : ℕ) (hm : 4 ≤ m) :
    ∃ q : ℝ, IsGreatest (scores m (1-1)) q ∧
      IsGreatest (values m 1) (1 + (base m * (1-1 : ℕ) + q) / cellArea m) := by
  obtain ⟨q,hq⟩ := scores_max (m := m) (by omega) (1-1)
  refine ⟨q,hq,?_⟩
  obtain ⟨c,hc,rfl⟩ := hq.1
  have he : c = 0 := by
    ext i
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq hc)
  simp [values_one hm,he,score,isGreatest_singleton]

end EvenHulls
