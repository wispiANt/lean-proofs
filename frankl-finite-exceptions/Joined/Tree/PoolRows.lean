module

public import Joined.MergerPoolSampling

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Reference rows of positions. Relabeling these positions gives the row law. -/
def rowBlock {n k b : ℕ} (h : b * k ≤ n) (i : Fin b) : Row n :=
  univ.map ⟨fun j : Fin k => Fin.castLE h (finProdFinEquiv (i, j)), fun _ _ hj =>
    congrArg Prod.snd (finProdFinEquiv.injective (Fin.castLE_injective h hj))⟩

theorem rowBlock_mem {n k b : ℕ} (h : b * k ≤ n) :
    rowBlock h ∈ disjointRows n k b := by
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · intro i
    exact mem_powersetCard.mpr ⟨subset_univ _, by simp [rowBlock]⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨u, _, hu⟩ := mem_map.mp hxi
    obtain ⟨v, _, hv⟩ := mem_map.mp hxj
    have he : (i, u) = (j, v) :=
      finProdFinEquiv.injective ((Fin.castLEEmb h).injective (hu.trans hv.symm))
    exact hij (congrArg Prod.fst he)

def permutedRows {m n b : ℕ} (A : Fin b → Row m) (B : Fin b → Row n)
    (π : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) (i : Fin b) : RowPair m n :=
  (π.1 • A i, π.2 • B i)

/-- A row sampled from two independently relabeled blocks has the uniform
product-slice law. -/
theorem permutedRow_product {m n k l b : ℕ}
    {A : Fin b → Row m} {B : Fin b → Row n}
    (hA : A ∈ disjointRows m k b) (hB : B ∈ disjointRows n l b)
    (i : Fin b) (f : RowPair m n → ℝ) :
    (𝔼 π, f (permutedRows A B π i)) = 𝔼 X ∈ productSlice m n k l, f X := by
  have hiA := (mem_filter.mp hA).2.1 i
  have hiB := (mem_filter.mp hB).2.1 i
  simp only [permutedRows]
  rw [← univ_product_univ, expect_product, expect_congr rfl (fun π _ =>
    uniform_permuted_row hiB (fun Y => f (π • A i, Y))), expect_comm,
    expect_congr rfl (fun Y _ => uniform_permuted_row hiA (fun X => f (X, Y))),
    expect_comm, ← expect_product']
  rfl

/-- Rearrangement of the product of the two single-part disjoint-pair slices. -/
theorem pairExpectation_rearrange_sizes {m n k l k₂ l₂ : ℕ}
    (f : RowPair m n × RowPair m n → ℝ) :
    (𝔼 XY ∈ disjointRowPairs m n k l k₂ l₂, f XY) =
      𝔼 P ∈ (slice m k ×ˢ slice m k₂).filter (fun P => Disjoint P.1 P.2),
      𝔼 Q ∈ (slice n l ×ˢ slice n l₂).filter (fun Q => Disjoint Q.1 Q.2),
        f ((P.1, Q.1), (P.2, Q.2)) := by
  rw [← expect_product']
  refine expect_bij' (fun XY _ => ((XY.1.1, XY.2.1), (XY.1.2, XY.2.2)))
    (fun PQ _ => ((PQ.1.1, PQ.2.1), (PQ.1.2, PQ.2.2))) ?_ ?_ ?_ ?_ ?_
  · intro XY h
    obtain ⟨hcards, hd⟩ := mem_filter.mp h
    obtain ⟨hX, hY⟩ := mem_product.mp hcards
    obtain ⟨hX₁, hX₂⟩ := mem_product.mp hX
    obtain ⟨hY₁, hY₂⟩ := mem_product.mp hY
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hX₁, hY₁⟩, hd.1⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨hX₂, hY₂⟩, hd.2⟩⟩
  · intro XY h
    obtain ⟨h₁, h₂⟩ := mem_product.mp h
    obtain ⟨hC₁, hd₁⟩ := mem_filter.mp h₁
    obtain ⟨hC₂, hd₂⟩ := mem_filter.mp h₂
    obtain ⟨hX₁, hY₁⟩ := mem_product.mp hC₁
    obtain ⟨hX₂, hY₂⟩ := mem_product.mp hC₂
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hX₁, hX₂⟩,
      mem_product.mpr ⟨hY₁, hY₂⟩⟩, ⟨hd₁, hd₂⟩⟩
  · intro X _
    rfl
  · intro X _
    rfl
  · intro X _
    rfl

theorem pairExpectation_rearrange {m n k l : ℕ}
    (f : RowPair m n × RowPair m n → ℝ) :
    (𝔼 XY ∈ disjointRowPairs m n k l k l, f XY) =
      𝔼 P ∈ (slice m k ×ˢ slice m k).filter (fun P => Disjoint P.1 P.2),
      𝔼 Q ∈ (slice n l ×ˢ slice n l).filter (fun Q => Disjoint Q.1 Q.2),
        f ((P.1, Q.1), (P.2, Q.2)) := pairExpectation_rearrange_sizes f

/-- Distinct rows of two independently relabeled blocks have the disjoint
product-slice law that appears in §2.7(b). -/
theorem permutedPair_product {m n k l b : ℕ}
    {A : Fin b → Row m} {B : Fin b → Row n}
    (hA : A ∈ disjointRows m k b) (hB : B ∈ disjointRows n l b)
    {i j : Fin b} (hij : i ≠ j) (f : RowPair m n × RowPair m n → ℝ) :
    (𝔼 π, f (permutedRows A B π i, permutedRows A B π j)) =
      𝔼 XY ∈ disjointRowPairs m n k l k l, f XY := by
  obtain ⟨hAcard, hAdis⟩ := (mem_filter.mp hA).2
  obtain ⟨hBcard, hBdis⟩ := (mem_filter.mp hB).2
  rw [pairExpectation_rearrange]
  simp only [permutedRows]
  rw [← univ_product_univ, expect_product, expect_congr rfl (fun π _ =>
    uniform_permuted_pair (hBcard i) (hBcard j) (hBdis i j hij)
      (fun Q => f ((π • A i, Q.1), (π • A j, Q.2)))), expect_comm,
    expect_congr rfl (fun Q _ => uniform_permuted_pair (hAcard i) (hAcard j) (hAdis i j hij)
      (fun P => f ((P.1, Q.1), (P.2, Q.2)))), expect_comm]

end WindowTree
