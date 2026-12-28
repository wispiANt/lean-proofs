module

public import Joined.Tree.ActualDesignatedBranchBound
public import Joined.Tree.ActualWeightedDesignatedForest
public import Joined.Tree.DesignatedCyclicIntervals

@[expose] public section

open Finset Window WindowMerge
open scoped BigOperators Pointwise

namespace WindowTree

/-- Put the product weights on the actual two ambient permutations.
Their finite-sum normalization agrees with the normalized
expectation used in the marked pool bound. -/
theorem designated_normalized_experiment {m N : ℕ} (M : Row m) (T : Row N)
    (w : Fin m → ℝ) (u : Fin N → ℝ) (hw : ∀ x, 0 < w x) (hu : ∀ x, 0 < u x) :
    let W (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M,w x
    let Z (ρ : Equiv.Perm (Fin N)) := ∏ x ∈ ρ • T,u x
    let μ (π : OrderPair m N) := (W π.1*Z π.2)/((∑ p, W p)*(∑ p, Z p))
    (∀ π, 0 < μ π) ∧ (∑ π, μ π) = 1 ∧
    ∀ f : OrderPair m N → ℝ,
      (∑ π, μ π*f π) =
        (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N), W π*Z ρ*f (π,ρ))/
          ((𝔼 π, W π)*(𝔼 ρ, Z ρ)) := by
  intro W Z μ
  have hW (π : Equiv.Perm (Fin m)) : 0 < W π := prod_pos fun x _ => hw x
  have hZ (ρ : Equiv.Perm (Fin N)) : 0 < Z ρ := prod_pos fun x _ => hu x
  have hI : (0 : ℝ) < ∑ p, W p := sum_pos (fun p _ => hW p) ⟨1,mem_univ _⟩
  have hO : (0 : ℝ) < ∑ p, Z p := sum_pos (fun p _ => hZ p) ⟨1,mem_univ _⟩
  refine ⟨fun p => div_pos (mul_pos (hW p.1) (hZ p.2)) (mul_pos hI hO),?_,?_⟩
  · simp only [μ,← sum_div,← univ_product_univ,sum_product,← mul_sum,← sum_mul]
    exact div_self (mul_ne_zero hI.ne' hO.ne')
  · intro f
    have hm : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≠ 0 := by positivity
    have hN : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 := by positivity
    simp only [μ,div_mul_eq_mul_div,← sum_div,Fintype.expect_eq_sum_div_card,← univ_product_univ,sum_product]
    field_simp

private theorem smul_finset_compl_congr {n : ℕ} (p : Equiv.Perm (Fin n)) (A : Row n) :
    (p • A)ᶜ = p • Aᶜ := by
  ext x
  have hs (S : Row n) : p⁻¹ • x ∈ S ↔ x ∈ p • S := Finset.inv_smul_mem_iff
  simp only [mem_compl,← hs A,← hs Aᶜ]

/-- The realized free embeddings are increasing and separated.
Together with the ordinary and marked repeats they cover all
original labels outside the holes. -/
theorem realized_designated_geometry {m N n : ℕ} (A : Row m) (B : Row N)
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hσ : StrictMono σ) (hτ : StrictMono τ)
    (hd : Disjoint (univ.map σ) (univ.map τ))
    (hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y)
    (hcover : univ.map σ ∪ univ.map τ = (univ : Row n))
    (π : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin N)) :
    let I := realizedFreeEmbedding A π σ
    let O := realizedFreeEmbedding B ρ τ
    let holes := (π • A).map σ
    let repeats := (ρ • B).map τ
    StrictMono I ∧ StrictMono O ∧ Disjoint (univ.map I) (univ.map O) ∧
      (∀ x ∈ univ.map I, ∀ y ∈ univ.map O, x < y) ∧
      Disjoint (univ.map I ∪ univ.map O) repeats ∧
      (univ : Row n) \ holes ⊆ (univ.map I ∪ univ.map O) ∪ repeats ∧
      holes.card = A.card ∧ repeats.card = B.card := by
  intro I O holes repeats
  have hI : univ.map I = (π • Aᶜ).map σ := realized_free_embedding_image A π σ
  have hO : univ.map O = (ρ • Bᶜ).map τ := realized_free_embedding_image B ρ τ
  have hI' : univ.map I ⊆ univ.map σ := hI ▸ map_subset_map.mpr (subset_univ _)
  have hO' : univ.map O ⊆ univ.map τ := hO ▸ map_subset_map.mpr (subset_univ _)
  have hR' : repeats ⊆ univ.map τ := map_subset_map.mpr (subset_univ _)
  have hmI : StrictMono I := hσ.comp (Finset.orderEmbOfFin _ _).strictMono
  have hmO : StrictMono O := hτ.comp (Finset.orderEmbOfFin _ _).strictMono
  refine ⟨hmI,hmO,hd.mono hI' hO',fun x hx y hy => hsep x (hI' hx) y (hO' hy),?_,?_,?_,?_⟩
  · apply disjoint_union_left.mpr
    refine ⟨hd.mono hI' hR',?_⟩
    rw [hO]
    exact (disjoint_map τ).mpr (by rw [← smul_finset_compl_congr]; exact disjoint_compl_left)
  · intro x hx
    have hn := (mem_sdiff.mp hx).2
    rw [← hcover] at hx
    rcases mem_union.mp (mem_sdiff.mp hx).1 with h | h
    · obtain ⟨y,_,rfl⟩ := mem_map.mp h
      apply mem_union_left
      apply mem_union_left
      rw [hI,← smul_finset_compl_congr]
      exact mem_map.mpr ⟨y,mem_compl.mpr (fun hy => hn (mem_map.mpr ⟨y,hy,rfl⟩)),rfl⟩
    · obtain ⟨y,_,rfl⟩ := mem_map.mp h
      by_cases hy : y ∈ ρ • B
      · exact mem_union_right _ (mem_map.mpr ⟨y,hy,rfl⟩)
      · apply mem_union_left
        apply mem_union_right
        rw [hO,← smul_finset_compl_congr]
        exact mem_map.mpr ⟨y,mem_compl.mpr hy,rfl⟩
  · simp only [holes,card_map,card_smul_finset]
  · simp only [repeats,card_map,card_smul_finset]

end WindowTree
