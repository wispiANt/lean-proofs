module

public import Joined.FrozenSegment
public import Joined.Tree.CurvatureActualAggregateWeight
public import Joined.Tree.CurvatureTrialIntegrated
public import Joined.Tree.PositionIntervals

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

/-- A contiguous interval of frozen positions, evaluated as a row
of the entire population after relabelling. -/
def curvatureAmbientInterval (n s l : ℕ) : Row n :=
  orderInterval (Function.Embedding.refl (Fin n)) s l

theorem curvature_ambient_interval_mem {n s l : ℕ} (x : Fin n) :
    x ∈ curvatureAmbientInterval n s l ↔ s ≤ x.val ∧ x.val < s+l := by
  simp [curvatureAmbientInterval,orderInterval]

theorem curvature_ambient_interval_size {n s l : ℕ} (h : s+l ≤ n) :
    curvatureAmbientInterval n s l ∈ slice n l :=
  mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ h⟩

theorem curvature_read_ambient_interval {n m k : ℕ}
    (e : Fin m ↪ Fin n) (p : Equiv.Perm (Fin m)) (hk : k ≤ m) {s v : ℕ} (h : s+v ≤ k) :
    orderedSegment (((Fin.castLEEmb hk).trans p.toEmbedding).trans e) (Equiv.refl _) s v =
      (p • curvatureAmbientInterval m s v).map e := by
  rw [Function.Embedding.trans_assoc,ordered_segment_frozen_prefix e p s v hk h]
  simp only [orderedSegment,curvatureAmbientInterval,orderInterval,map_refl,← image_smul,← map_map]
  have he (U : Row m) : U.map p.toEmbedding = U.image (fun x => p • x) := map_eq_image p.toEmbedding U
  rw [he]

theorem curvature_ambient_prefix_map {n m k : ℕ}
    (e : Fin m ↪ Fin n) (p : Equiv.Perm (Fin m)) (hk : k ≤ m) :
    univ.map (((Fin.castLEEmb hk).trans p.toEmbedding).trans e) =
      (p • curvatureAmbientInterval m 0 k).map e := by
  rw [← curvature_read_ambient_interval e p hk (s := 0) (v := k) (by omega)]
  have hf : (univ.filter fun x : Fin k => (0 : ℕ) ≤ x.val ∧ x.val < 0+k) = univ := by
    ext x
    simp [x.isLt]
  simp only [orderedSegment,Equiv.refl_toEmbedding,Function.Embedding.refl_trans,hf]

/-- Ordinary split positions with their correct slice sizes and union. -/
theorem curvature_ambient_disjoint_split {n a b : ℕ} (h : a+b ≤ n) :
    let X := curvatureAmbientInterval n 0 a
    let Y := curvatureAmbientInterval n a b
    X ∈ slice n a ∧ Y ∈ slice n b ∧ Disjoint X Y ∧ X ∪ Y = curvatureAmbientInterval n 0 (a+b) := by
  intro X Y
  refine ⟨curvature_ambient_interval_size (by omega),curvature_ambient_interval_size h,?_,?_⟩
  · refine disjoint_left.mpr fun x hx hy => ?_
    have h₁ := (curvature_ambient_interval_mem x).mp hx
    have h₂ := (curvature_ambient_interval_mem x).mp hy
    omega
  · ext x
    simp only [X,Y,mem_union,curvature_ambient_interval_mem]
    omega

/-- The adjacent inside split has one shared position and its
union is one label shorter than the sum of the row sizes. -/
theorem curvature_ambient_inside_overlap {n a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a-1+b ≤ n) :
    let X := curvatureAmbientInterval n 0 a
    let Y := curvatureAmbientInterval n (a-1) b
    let y : Fin n := ⟨a-1,by omega⟩
    X ∈ slice n a ∧ Y ∈ slice n b ∧ X ∩ Y = {y} ∧
      X ∪ Y = curvatureAmbientInterval n 0 (a-1+b) := by
  intro X Y y
  refine ⟨curvature_ambient_interval_size (by omega),curvature_ambient_interval_size h,?_,?_⟩
  · ext x
    simp only [X,Y,y,mem_inter,mem_singleton,Fin.ext_iff,curvature_ambient_interval_mem]
    omega
  · ext x
    simp only [X,Y,mem_union,curvature_ambient_interval_mem]
    omega

/-- The adjacent outside split has no overlap and leaves a single
unused position inside the sampled aggregate. -/
theorem curvature_ambient_outside_gap {n a b : ℕ} (h : a+1+b ≤ n) :
    let X := curvatureAmbientInterval n 0 a
    let Y := curvatureAmbientInterval n (a+1) b
    let y : Fin n := ⟨a,by omega⟩
    X ∈ slice n a ∧ Y ∈ slice n b ∧ Disjoint X Y ∧
      y ∉ X ∪ Y ∧ insert y (X ∪ Y) = curvatureAmbientInterval n 0 (a+1+b) := by
  intro X Y y
  refine ⟨curvature_ambient_interval_size (by omega),curvature_ambient_interval_size h,?_,?_,?_⟩
  · refine disjoint_left.mpr fun x hx hy => ?_
    have h₁ := (curvature_ambient_interval_mem x).mp hx
    have h₂ := (curvature_ambient_interval_mem x).mp hy
    omega
  · simp only [X,Y,y,mem_union,curvature_ambient_interval_mem]
    omega
  · ext x
    simp only [X,Y,y,mem_insert,mem_union,curvature_ambient_interval_mem,Fin.ext_iff]
    omega

end WindowTree
