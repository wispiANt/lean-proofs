module

public import Joined.PartitionGroundSets
public import Joined.PartitionOnePart

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

open Window

def ProductRepairSolution {h k l : ℕ} (A : Finset (RowPair (h*k) (h*l))) : Prop :=
  ∃ X : Fin h → RowPair (h*k) (h*l), (∀ i, X i ∈ A) ∧
    (∀ i j, i ≠ j → PartDisjoint (X i) (X j)) ∧
    (univ.biUnion fun i => (X i).1) = univ ∧ (univ.biUnion fun i => (X i).2) = univ

theorem partition_empty_right {h k : ℕ} (hh : 0 < h) (a : ℝ)
    (A : Finset (RowPair (h*k) (h*0)))
    (hA : A ⊆ productSlice (h*k) (h*0) k 0)
    (hshift : ∀ X ∈ A, ∀ x ∈ X.1, ∀ y ∉ X.1, x < y →
      (insert y (X.1.erase x),X.2) ∈ A)
    (hb : density (productSlice (h*k) (h*0) k 0) (· ∉ A) ≤ min 0.0577 (a/6))
    (hlinks : ∀ y : Fin (h*k), a ≤ density ((productSlice (h*k) (h*0) k 0).filter (fun X => y ∈ X.1)) (· ∈ A)) :
    ProductRepairSolution (h := h) (k := k) (l := 0) A := by
  classical
  let D := (slice (h*k) k).filter (fun X => (X,∅) ∈ A)
  let e : Row (h*k) ↪ RowPair (h*k) (h*0) := ⟨fun X => (X,∅),fun _ _ h => congrArg Prod.fst h⟩
  have hslice : (slice (h*0) 0) = {∅} := by ext X; simp [slice]
  have hprod : productSlice (h*k) (h*0) k 0 = (slice (h*k) k).map e := by
    rw [productSlice, hslice]
    ext X
    rcases X with ⟨P,Q⟩
    simp only [mem_product, mem_singleton, mem_map]
    constructor
    · rintro ⟨hP,rfl⟩
      exact ⟨P,hP,rfl⟩
    · rintro ⟨P',hP',he⟩
      change (P',∅) = (P,Q) at he
      cases he
      exact ⟨hP',rfl⟩
  have hden (T : Finset (Row (h*k))) (hT : T ⊆ slice (h*k) k) (p : Prop) :
      density (T.map e) (fun z => if p then z ∈ A else z ∉ A) =
        density T (fun x => if p then x ∈ D else x ∉ D) := by
    rw [density,density,filter_map,card_map,card_map]
    apply congrArg (fun x : ℕ => (x : ℝ) / (T.card : ℝ))
    apply congrArg Finset.card
    ext x
    by_cases hp : p
    · simp only [mem_filter, hp, ite_true, D, e]
      exact ⟨fun ⟨hx,h⟩ => ⟨hx,hT hx,h⟩,fun ⟨hx,_,h⟩ => ⟨hx,h⟩⟩
    · simp only [mem_filter, hp, ite_false, D, e, not_and]
      exact ⟨fun ⟨hx,h⟩ => ⟨hx,fun _ => h⟩,fun ⟨hx,h⟩ => ⟨hx,h (hT hx)⟩⟩
  have hmiss := hden (slice (h*k) k) (fun _ h => h) False
  have hlink' (y : Fin (h*k)) : a ≤ density ((slice (h*k) k).filter (fun X => y ∈ X)) (· ∈ D) := by
    have hh := hden ((slice (h*k) k).filter (fun X => y ∈ X)) (filter_subset _ _) True
    have hy := hlinks y
    rw [hprod,filter_map] at hy
    change a ≤ density (((slice (h*k) k).filter (fun X => y ∈ X)).map e) (· ∈ A) at hy
    simp only [ite_true] at hh
    exact hy.trans_eq hh
  have hD : D ⊆ slice (h*k) k := filter_subset _ _
  have hshiftD (X : Row (h*k)) (hX : X ∈ D) (x : Fin (h*k)) (hx : x ∈ X)
      (y : Fin (h*k)) (hy : y ∉ X) (hxy : x < y) : insert y (X.erase x) ∈ D := by
    have h := hshift _ (mem_filter.mp hX).2 x hx y hy hxy
    exact mem_filter.mpr ⟨(mem_product.mp (hA h)).1,h⟩
  simp only [ite_false] at hmiss
  rw [hprod,hmiss] at hb
  obtain ⟨X,hX,hdis,hU⟩ := repair_partition_one_part hh a D hD hshiftD hb hlink'
  have hempty : (univ : Row (h*0)) = ∅ := card_eq_zero.mp (by simp)
  exact ⟨fun i => (X i,∅), fun i => (mem_filter.mp (hX i)).2,
    fun i j hij => ⟨hdis i j hij,by simp⟩,hU,by rw [hempty]; ext t; simp⟩

theorem partition_solution_swap {h k l : ℕ} {A : Finset (RowPair (h*k) (h*l))} :
    ProductRepairSolution (h := h) (k := l) (l := k)
      (A.map (Equiv.prodComm _ _).toEmbedding) → ProductRepairSolution (h := h) (k := k) (l := l) A := by
  rintro ⟨X,hX,hD,hU,hV⟩
  exact ⟨fun i => (X i).swap,fun i => (mem_map_equiv.mp (hX i) : _ ∈ A),
    fun i j hij => ⟨(hD i j hij).2,(hD i j hij).1⟩,hV,hU⟩

end WindowCompare
