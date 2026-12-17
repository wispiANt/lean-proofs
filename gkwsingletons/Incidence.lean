module

public import Symmetry
public import CubeReflection
public import Matching
public import Counts.SquareIncidence
public import Counts.TypicalSizes
public import Marking

@[expose] public section

open scoped Classical
open SquarePacking

namespace GKWReflection

variable {d : ℕ}

theorem wt_cube (t : ℝ) (P : Set (Set (GKWPoint 2 d))) :
    wt (cubeWeight t) P = t ^ gkwCount P 0 := by
  have eq : (↑(P.toFinset.filter (fun F => gkwCube F 0)) : Set _) =
      {F ∈ P | gkwCube F 0} := by
    ext F
    simp
  unfold wt cubeWeight
  rw [← Finset.prod_filter, Finset.prod_const, ← Set.ncard_coe_finset, eq]
  rfl

private theorem count_weight (t : ℝ) (P : Set (Set (GKWPoint 2 d))) :
    t ^ gkwCount P 0 * (gkwCount P 2 : ℝ) =
      ∑ F ∈ allSquares d, if F ∈ P then wt (cubeWeight t) P else 0 := by
  have eq : (↑((allSquares d).filter fun F => F ∈ P) : Set _) =
      {F ∈ P | gkwCube F 2} := by
    ext F
    simp [and_comm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset, eq,
    wt_cube, mul_comm]
  rfl

private theorem square_block (t : ℝ) {F : Set (GKWPoint 2 d)} (hf : gkwCube F 2) :
    (∑ P ∈ (gkwPartitions 2 d {0,1,2} Set.univ).toFinset,
      if F ∈ P then wt (cubeWeight t) P else 0) = cubeZ t (Set.univ \ F) := by
  have valid : cubeBlock F := ⟨2,by simp,hf⟩
  have ne : F.Nonempty := by
    obtain ⟨_,a,_,rfl⟩ := hf
    exact ⟨a,fun _ _ => rfl⟩
  have no : ¬gkwCube F 0 := by
    intro h
    have := SquareCount.cube_dimension_unique hf h
    omega
  have hw : cubeWeight t F = 1 := ite_eq_right no
  have hz := Z_block cubeBlock (cubeWeight t) Set.univ F valid ne (Set.subset_univ F)
  rw [hw, one_mul] at hz
  exact hz.symm

/-- Each marked square can be rooted at any of its four vertices. -/
theorem square_incidence (t : ℝ) {B : Set (GKWPoint 2 d)} (hB : gkwCube B 2) :
    (∑ P ∈ (gkwPartitions 2 d {0,1,2} Set.univ).toFinset,
      t ^ gkwCount P 0 * (gkwCount P 2 : ℝ))*4 =
        (2:ℝ)^d * (d.choose 2:ℝ) * cubeZ t (Set.univ \ B) := by
  have hd : 1 ≤ d := by
    obtain ⟨S,_,hs,_⟩ := hB
    have h := Finset.card_le_univ S
    rw [Fintype.card_fin] at h
    omega
  have card : ((allSquares d).card : ℝ) * 4 = (2:ℝ)^d * (d.choose 2:ℝ) := by
    have e : (2:ℝ)^d = 2 * gkwN d := by
      unfold gkwN
      conv_lhs => rw [show d = d-1+1 by omega, pow_succ']
    rw [all_square_card hd, e]
    ring
  simp_rw [count_weight]
  rw [Finset.sum_comm]
  have each (F : Set (GKWPoint 2 d)) (hf : F ∈ allSquares d) :
      (∑ P ∈ (gkwPartitions 2 d {0,1,2} Set.univ).toFinset,
        if F ∈ P then wt (cubeWeight t) P else 0) = cubeZ t (Set.univ \ B) :=
    (square_block t (mem_allSquares.mp hf)).trans (cube_symmetric t (mem_allSquares.mp hf) hB)
  rw [Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul, ← card]
  ring

end GKWReflection
