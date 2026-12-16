module

/- Adapted from google-deepmind/formal-papers-2026, arxiv/2606.20043,
   commit 704d409a167f1834d9c4b31e8c03bba27373ed83 (Apache-2.0).
   Selected definitions and results have been regrouped and the targets strengthened.
   The upstream formalization adapts Lihua Feng, Zejun Huang, Qifan Wang and
   Yongjiang Wu, "Improved bound on symmetric differences of intersecting families",
   https://arxiv.org/abs/2606.20043v2, copyright 2026 the authors, CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/). The translation of statements
   and proofs was AI-generated. No endorsement or warranty is implied.
-/

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

open Finset
namespace Papers.arxiv_2606_20043

def fullStar {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (x : α) : Finset (Finset α) :=
  ((Finset.univ : Finset α).powersetCard k).filter (fun F ↦ x ∈ F)

def symmDiffSet {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  (ℱ ×ˢ ℱ).image (fun p ↦ symmDiff p.1 p.2)

variable {n k : ℕ} {F : Finset (Finset (Fin n))}

/-- The sharp bound including n = 10k and rank zero. -/
theorem fkk_bound (sz : (F : Set (Finset (Fin n))).Sized k)
    (hit : (F : Set (Finset (Fin n))).Intersecting) (hn : 10*k ≤ n) :
    #(symmDiffSet F) ≤ ∑ i ∈ range k, (n-1).choose (2*i) := by
  sorry

/-- A subfamily of a star can attain equality without being the whole star. -/
theorem fkk_equality_iff (hk : 1 ≤ k) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hit : (F : Set (Finset (Fin n))).Intersecting) (hn : 10*k ≤ n) :
    #(symmDiffSet F) = (∑ i ∈ range k, (n-1).choose (2*i)) ↔
      ∃ x : Fin n, F ⊆ fullStar k x ∧ symmDiffSet F = symmDiffSet (fullStar k x) := by
  sorry

end Papers.arxiv_2606_20043
