module

public import Mathlib.Data.Fin.Embedding
public import Joined.Tree.PoolFailure
public import Joined.Tree.PoolNatGreedy

@[expose] public section

open Finset Window LastStretch WindowCompare
open scoped BigOperators

namespace WindowTree

def liftNat {n : ℕ} (V : Row n) : Finset ℕ := V.map Fin.valEmbedding

def restrictNat (n : ℕ) (V : Finset ℕ) : Row n :=
  univ.filter fun i => i.val ∈ V

@[simp] theorem restrictNat_lift {n : ℕ} (V : Row n) : restrictNat n (liftNat V) = V := by
  ext i
  simp [restrictNat, liftNat, Fin.val_inj]

theorem liftNat_restrict {n : ℕ} {V : Row n} {P : Finset ℕ} (hP : P ⊆ liftNat V) :
    liftNat (restrictNat n P) = P := by
  ext i
  constructor
  · intro hi
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hx).2
  · intro hi
    obtain ⟨x, _, rfl⟩ := mem_map.mp (hP hi)
    exact mem_map.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩

theorem restrictNat_subset {n : ℕ} {V : Row n} {P : Finset ℕ} (hP : P ⊆ liftNat V) :
    restrictNat n P ⊆ V := by
  intro i hi
  have h : i ∈ restrictNat n (liftNat V) := mem_filter.mpr ⟨mem_univ _, hP (mem_filter.mp hi).2⟩
  simpa using h

theorem restrictNat_card {n : ℕ} {V : Row n} {P : Finset ℕ} (hP : P ⊆ liftNat V) :
    (restrictNat n P).card = P.card := by
  calc
    _ = (liftNat (restrictNat n P)).card := (card_map _).symm
    _ = _ := congrArg Finset.card (liftNat_restrict hP)

private theorem restrictNat_replace {n : ℕ} (P : Finset ℕ) (x y : Fin n) :
    restrictNat n (insert y.val (P.erase x.val)) = rightShift (restrictNat n P) x y := by
  ext i
  simp [restrictNat, rightShift, Fin.val_inj]

/-- The accepted-row indicator extended to natural labels. Off the
prescribed slice it is zero, so the corresponding rejection test is one. -/
noncomputable def natRejection {m n : ℕ} (k l : ℕ) (A : Finset (RowPair m n))
    (P Q : Finset ℕ) : ℝ :=
  if (restrictNat m P, restrictNat n Q) ∈ productSlice m n k l ∧
      (restrictNat m P, restrictNat n Q) ∈ A then 0 else 1

private theorem rightShift_slice {n k : ℕ} {X : Row n} (hX : X ∈ slice n k)
    {x y : Fin n} (hx : x ∈ X) (hy : y ∉ X) : rightShift X x y ∈ slice n k := by
  refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
  rw [rightShift, card_insert_of_notMem (fun h => hy (mem_of_mem_erase h)),
    card_erase_of_mem hx, (mem_powersetCard.mp hX).2]
  have := card_pos.mpr ⟨x,hx⟩
  have := (mem_powersetCard.mp hX).2
  omega

theorem natRejection_increasing {m n k l : ℕ} (A : Finset (RowPair m n))
    (U : RowPair m n) (hA : PartIncreasing k l (fun X => -(if X ∉ A then (1 : ℝ) else 0))) :
    PartitionIncreasing (liftNat U.1) (liftNat U.2) (fun P Q => -natRejection k l A P Q) := by
  constructor
  · intro Q P hP x hx y hy hyP hxy
    obtain ⟨i, _, rfl⟩ := mem_map.mp (hP hx)
    obtain ⟨j, _, rfl⟩ := mem_map.mp hy
    have hi : i ∈ restrictNat m P := mem_filter.mpr ⟨mem_univ _, hx⟩
    have hj : j ∉ restrictNat m P := fun h => hyP (mem_filter.mp h).2
    let X := (restrictNat m P, restrictNat n Q)
    change -natRejection k l A P Q ≤ -natRejection k l A (insert j.val (P.erase i.val)) Q
    by_cases hg : X ∈ productSlice m n k l ∧ X ∈ A
    · have hstep := hA.1 X hg.1 i hi j hj hxy
      have hh : (rightShift X.1 i j, X.2) ∈ A := by
        by_contra hn
        norm_num [hg.2, hn] at hstep
      have hsl : (rightShift X.1 i j, X.2) ∈ productSlice m n k l :=
        mem_product.mpr ⟨rightShift_slice (mem_product.mp hg.1).1 hi hj, (mem_product.mp hg.1).2⟩
      rw [natRejection, natRejection, restrictNat_replace]
      change -(if X ∈ productSlice m n k l ∧ X ∈ A then (0 : ℝ) else 1) ≤
        -(if (rightShift X.1 i j, X.2) ∈ productSlice m n k l ∧ (rightShift X.1 i j, X.2) ∈ A then 0 else 1)
      rw [ite_eq_left hg, ite_eq_left ⟨hsl, hh⟩]
    · simp only [natRejection, show X = (restrictNat m P, restrictNat n Q) from rfl] at hg ⊢
      rw [ite_eq_right hg]
      split <;> norm_num
  · intro P Q hQ x hx y hy hyQ hxy
    obtain ⟨i, _, rfl⟩ := mem_map.mp (hQ hx)
    obtain ⟨j, _, rfl⟩ := mem_map.mp hy
    have hi : i ∈ restrictNat n Q := mem_filter.mpr ⟨mem_univ _, hx⟩
    have hj : j ∉ restrictNat n Q := fun h => hyQ (mem_filter.mp h).2
    let X := (restrictNat m P, restrictNat n Q)
    change -natRejection k l A P Q ≤ -natRejection k l A P (insert j.val (Q.erase i.val))
    by_cases hg : X ∈ productSlice m n k l ∧ X ∈ A
    · have hstep := hA.2 X hg.1 i hi j hj hxy
      have hh : (X.1, rightShift X.2 i j) ∈ A := by
        by_contra hn
        norm_num [hg.2, hn] at hstep
      have hsl : (X.1, rightShift X.2 i j) ∈ productSlice m n k l :=
        mem_product.mpr ⟨(mem_product.mp hg.1).1, rightShift_slice (mem_product.mp hg.1).2 hi hj⟩
      rw [natRejection, natRejection, restrictNat_replace]
      change -(if X ∈ productSlice m n k l ∧ X ∈ A then (0 : ℝ) else 1) ≤
        -(if (X.1, rightShift X.2 i j) ∈ productSlice m n k l ∧ (X.1, rightShift X.2 i j) ∈ A then 0 else 1)
      rw [ite_eq_left hg, ite_eq_left ⟨hsl, hh⟩]
    · simp only [natRejection, show X = (restrictNat m P, restrictNat n Q) from rfl] at hg ⊢
      rw [ite_eq_right hg]
      split <;> norm_num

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

theorem natRejection_density {m n k l : ℕ} (A : Finset (RowPair m n))
    (U : RowPair m n) :
    partitionMean (liftNat U.1) (liftNat U.2) k l (natRejection k l A) =
      density (U.1.powersetCard k ×ˢ U.2.powersetCard l) (· ∉ A) := by
  unfold partitionMean
  rw [avg_liftNat]
  simp_rw [avg_liftNat, natRejection, restrictNat_lift]
  have hEq (X : Row m) (hx : X ∈ U.1.powersetCard k)
      (Y : Row n) (hy : Y ∈ U.2.powersetCard l) :
      (if (X,Y) ∈ productSlice m n k l ∧ (X,Y) ∈ A then (0 : ℝ) else 1) =
        (if (X,Y) ∉ A then 1 else 0) := by
    have hP : (X,Y) ∈ productSlice m n k l := mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hx).2⟩,
       mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hy).2⟩⟩
    by_cases h : (X,Y) ∈ A <;> simp [hP,h]
  have hh := expect_indicator_eq (U.1.powersetCard k ×ˢ U.2.powersetCard l) (· ∉ A)
  rw [expect_product] at hh
  exact (expect_congr rfl fun X hx => expect_congr rfl fun Y hy => hEq X hx Y hy).trans hh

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

theorem poolRepairable_of_natRepair {m n b k l budget : ℕ}
    (A : Finset (RowPair m n)) (U : RowPair m n)
    (h : natPoolRepairable (liftNat U.1) (liftNat U.2) b k l budget (natRejection k l A)) :
    poolRepairable b k l budget A U := by
  classical
  obtain ⟨P,Q,T,R,hT,hcost⟩ := h
  refine ⟨(fun i => restrictNat m (P.row i),fun i => restrictNat n (Q.row i)),
    mem_product.mpr ⟨restrictNat_partition P, restrictNat_partition Q⟩,
    (fun i => (restrictNat m (T i),restrictNat n (R i))), ?_, ?_⟩
  · intro i
    have he := (hT i).2.2.2.2
    by_contra hn
    simp [natRejection, hn] at he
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
