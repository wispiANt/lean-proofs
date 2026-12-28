module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Joined.PermutationRows

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace WindowCompare

open Window

private theorem permutation_row_uniform {n k : ℕ} {X : Row n} (hX : X ∈ slice n k)
    (f : Row n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), f (π • X)) = 𝔼 Y ∈ slice n k, f Y := by
  let e : Last.sides n 0 ≃ Equiv.Perm (Fin n) :=
    ⟨Subtype.val, fun π => ⟨π, by simp [Last.mem_sides]⟩, fun _ => rfl, fun _ => rfl⟩
  have hAvg : Last.avg n 0 (fun π => f (π • X)) = 𝔼 π : Equiv.Perm (Fin n), f (π • X) := by
    rw [Last.avg_eq]
    exact Fintype.expect_equiv e _ _ (fun _ => rfl)
  have hcut : Last.inside n 0 = ∅ := by ext x; simp
  have hslice : Last.slice n 0 k 0 = slice n k := by
    ext Y
    rw [Last.mem_slice, hcut, inter_empty, card_empty]
    simp [slice, mem_powersetCard]
  rw [← hAvg, ← hslice]
  exact Last.avg_slice (hslice.symm ▸ hX) f

private theorem rows_smul_disjoint {n k q : ℕ} {B : Fin q → Row n}
    (hB : B ∈ disjointRows n k q) (π : Equiv.Perm (Fin n)) :
    (π • B) ∈ disjointRows n k q := by
  classical
  obtain ⟨hcard,hdis⟩ := (mem_filter.mp hB).2
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · intro i
    change π • B i ∈ slice n k
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      rw [Last.smul_eq, card_image_of_injective _ π.injective, (mem_powersetCard.mp (hcard i)).2]⟩
  · intro i j hij
    change Disjoint (π • B i) (π • B j)
    simpa only [Last.smul_eq, disjoint_image π.injective] using hdis i j hij

private theorem union_disjoint_rows {h k : ℕ} (B : Fin h → Row (h*k))
    (hB : B ∈ disjointRows (h*k) k h) :
    (univ.biUnion B) = univ := by
  classical
  obtain ⟨hcard,hdis⟩ := (mem_filter.mp hB).2
  apply eq_univ_of_card
  rw [card_biUnion (fun i _ j _ hij => hdis i j hij)]
  simp only [fun i => (mem_powersetCard.mp (hcard i)).2, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  all_goals norm_cast

/-- The base case of the partition-repair argument in §2.16. A uniform
partition has fewer than one rejected row in expectation. -/
theorem partition_of_small_expected_misses (h k l : ℕ) (A : Finset (RowPair (h*k) (h*l)))
    (hb : (h : ℝ) * density (productSlice (h*k) (h*l) k l) (· ∉ A) < 1) :
    ∃ X : Fin h → RowPair (h*k) (h*l), (∀ i, X i ∈ A) ∧
      (∀ i j, i ≠ j → PartDisjoint (X i) (X j)) ∧
      (univ.biUnion fun i => (X i).1) = univ ∧
      (univ.biUnion fun i => (X i).2) = univ := by
  classical
  let B := positionRows (n := h*k) (d := k) (q := h) le_rfl
  let C := positionRows (n := h*l) (d := l) (q := h) le_rfl
  have hB : B ∈ disjointRows (h*k) k h := position_rows_mem _
  have hC : C ∈ disjointRows (h*l) l h := position_rows_mem _
  let Ω := Equiv.Perm (Fin (h*k)) × Equiv.Perm (Fin (h*l))
  let X (π : Ω) (i : Fin h) : RowPair (h*k) (h*l) := (π.1 • B i, π.2 • C i)
  let f (Y : RowPair (h*k) (h*l)) : ℝ := if Y ∉ A then 1 else 0
  have hU (i : Fin h) : (𝔼 π : Ω, f (X π i)) =
      density (productSlice (h*k) (h*l) k l) (· ∉ A) := by
    have hBi := (mem_filter.mp hB).2.1 i
    have hCi := (mem_filter.mp hC).2.1 i
    change (𝔼 π : Equiv.Perm (Fin (h*k)) × Equiv.Perm (Fin (h*l)), f (π.1 • B i, π.2 • C i)) = _
    rw [← univ_product_univ, expect_product, expect_congr rfl (fun π _ =>
      permutation_row_uniform hCi (fun Y => f (π • B i,Y))), expect_comm,
      expect_congr rfl (fun Y _ => permutation_row_uniform hBi (fun Z => f (Z,Y))),
      expect_comm, ← expect_product']
    rw [density, expect_eq_sum_div_card, productSlice, sum_boole]
  have hmean : (𝔼 π : Ω, ∑ i, f (X π i)) =
      (h : ℝ) * density (productSlice (h*k) (h*l) k l) (· ∉ A) := by
    simp only [expect_sum_comm, hU, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  all_goals norm_cast
  have hgood : ∃ π : Ω, ∀ i, X π i ∈ A := by
    by_contra! hbad
    have hlow (π : Ω) : (1 : ℝ) ≤ ∑ i, f (X π i) := by
      obtain ⟨i, hi⟩ := hbad π
      have hh : f (X π i) = 1 := ite_eq_left hi
      rw [← hh]
      exact single_le_sum (f := fun j => f (X π j)) (fun j _ => by dsimp [f]; split_ifs <;> norm_num) (mem_univ i)
    have hh := expect_le_expect (s := (univ : Finset Ω)) (fun π _ => hlow π)
    rw [Fintype.expect_const, hmean] at hh
    linarith
  obtain ⟨π, hπ⟩ := hgood
  have hdB := rows_smul_disjoint hB π.1
  have hdC := rows_smul_disjoint hC π.2
  refine ⟨X π, hπ, fun i j hij => ?_, union_disjoint_rows _ hdB, union_disjoint_rows _ hdC⟩
  exact ⟨(mem_filter.mp hdB).2.2 i j hij, (mem_filter.mp hdC).2.2 i j hij⟩

end WindowCompare
