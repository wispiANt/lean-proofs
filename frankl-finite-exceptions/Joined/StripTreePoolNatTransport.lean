module

public import Mathlib.Data.Fin.Embedding
public import Joined.StripTreePoolNatGreedy
public import Joined.Tree.PoolFailure
public import Joined.Tree.PoolNatTransport

@[expose] public section

open Finset Window LastStretch WindowCompare
open scoped BigOperators

namespace WindowTree

private theorem restrictNat_replace {n : ℕ} (P : Finset ℕ) (x y : Fin n) :
    restrictNat n (insert y.val (P.erase x.val)) = rightShift (restrictNat n P) x y := by
  ext i
  simp [restrictNat, rightShift, Fin.val_inj]

private theorem rightShift_slice {n k : ℕ} {X : Row n} (hX : X ∈ slice n k)
    {x y : Fin n} (hx : x ∈ X) (hy : y ∉ X) : rightShift X x y ∈ slice n k := by
  refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
  rw [rightShift, card_insert_of_notMem (fun h => hy (mem_of_mem_erase h)),
    card_erase_of_mem hx, (mem_powersetCard.mp hX).2]
  have := card_pos.mpr ⟨x,hx⟩
  have := (mem_powersetCard.mp hX).2
  omega

private theorem avg_liftNat {n k : ℕ} (V : Row n) (f : Finset ℕ → ℝ) :
    avg (liftNat V) k f = 𝔼 X ∈ V.powersetCard k, f (liftNat X) := by
  rw [avg, ← card_powersetCard, ← expect_eq_sum_div_card]
  refine expect_bij' (fun Y _ => restrictNat n Y) (fun X _ => liftNat X) ?_ ?_ ?_ ?_ ?_
  · intro Y hY
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hY
    exact mem_powersetCard.mpr ⟨restrictNat_subset hsub, (restrictNat_card hsub).trans hc⟩
  · intro X hX
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hX
    exact mem_powersetCard.mpr ⟨map_subset_map.mpr hsub, by simpa [liftNat] using hc⟩
  · intro Y hY
    exact liftNat_restrict (mem_powersetCard.mp hY).1
  · intro X _
    exact restrictNat_lift X
  · intro Y hY
    rw [liftNat_restrict (mem_powersetCard.mp hY).1]

private theorem restrictNat_partition {n b k : ℕ} {U : Row n}
    (P : NatPoolPartition (liftNat U) b k) :
    (fun i => restrictNat n (P.row i)) ∈ poolPartitions b k U := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
  · intro i
    exact mem_powersetCard.mpr ⟨subset_univ _, (restrictNat_card (P.subset i)).trans (P.card i)⟩
  · intro i j hij
    exact disjoint_left.mpr (fun t hi hj => disjoint_left.mp (P.disjoint i j hij)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  · ext i
    change i ∈ univ.biUnion (fun j => restrictNat n (P.row j)) ↔ i ∈ U
    calc
      _ ↔ i.val ∈ univ.biUnion P.row := by simp [mem_biUnion, restrictNat]
      _ ↔ i.val ∈ liftNat U := by rw [P.union_rows]
      _ ↔ _ := by simp [liftNat, Fin.val_inj]

def singleRepairable {m n : ℕ} (b k l budget : ℕ) (A : Finset (RowPair m n)) (U : RowPair m n) : Prop :=
  ∃ X ∈ poolPartitions b k U.1 ×ˢ poolPartitions b l U.2,
    ∃ Y : Fin b → RowPair m n, (∀ i, Y i ∈ productSlice m n k l ∧ Y i ∈ A) ∧
      (∀ i, rowRepairCost (packedRow X i) (Y i) ≤ 1) ∧
      (∑ i, rowRepairCost (packedRow X i) (Y i)) ≤ budget

theorem poolRepairable_of_natRepairOne {m n b k l budget : ℕ}
    (A : Finset (RowPair m n)) (U : RowPair m n)
    (h : natPoolRepairableOne (liftNat U.1) (liftNat U.2) b k l budget (natRejection k l A)) :
    singleRepairable b k l budget A U := by
  classical
  obtain ⟨P,Q,T,R,hT,hone,hcost⟩ := h
  refine ⟨(fun i => restrictNat m (P.row i),fun i => restrictNat n (Q.row i)),
    mem_product.mpr ⟨restrictNat_partition P, restrictNat_partition Q⟩,
    (fun i => (restrictNat m (T i),restrictNat n (R i))), ?_, ?_, ?_⟩
  · intro i
    have he := (hT i).2.2.2.2
    by_contra hn
    simp [natRejection, hn] at he
  · intro i
    apply le_trans _ (hone i)
    apply le_of_eq
    have hd {d : ℕ} {V : Row d} {X Y : Finset ℕ}
        (hX : X ⊆ liftNat V) (hY : Y ⊆ liftNat V) :
        (restrictNat d X \ restrictNat d Y).card = (X \ Y).card := by
      have he : restrictNat d X \ restrictNat d Y = restrictNat d (X \ Y) := by
        ext z
        simp [restrictNat]
      rw [he, restrictNat_card (sdiff_subset.trans hX)]
    rw [rowRepairCost]
    exact congrArg₂ Nat.add (hd (P.subset i) (hT i).1) (hd (Q.subset i) (hT i).2.2.1)

  · refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hcost
    have hd {d : ℕ} {V : Row d} {X Y : Finset ℕ}
        (hX : X ⊆ liftNat V) (hY : Y ⊆ liftNat V) :
        (restrictNat d X \ restrictNat d Y).card = (X \ Y).card := by
      have he : restrictNat d X \ restrictNat d Y = restrictNat d (X \ Y) := by
        ext z
        simp [restrictNat]
      rw [he, restrictNat_card (sdiff_subset.trans hX)]
    rw [rowRepairCost]
    exact congrArg₂ Nat.add (hd (P.subset i) (hT i).1) (hd (Q.subset i) (hT i).2.2.1)

end WindowTree
