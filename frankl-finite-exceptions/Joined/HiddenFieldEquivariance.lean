module

public import Joined.HiddenFieldCoordinates

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Relabelling the observation relabels the conditional population of
the hidden part, for both containment and avoidance. -/
theorem hidden_part_relabel_mean {n : ℕ} (mode : HiddenFieldMode) (d : ℕ) (X : Row n)
    (e : Equiv.Perm (Fin n)) (f : Row n → ℝ) :
    (𝔼 A ∈ hiddenPartRows mode d (X.map e.toEmbedding), f A) =
      𝔼 A ∈ hiddenPartRows mode d X, f (A.map e.toEmbedding) := by
  classical
  let E : Equiv.Perm (Row n) :=
    { toFun := fun A => A.map e.toEmbedding
      invFun := fun A => A.map e.symm.toEmbedding
      left_inv := by intro A; simp only; rw [map_map]; simp
      right_inv := by intro A; simp only; rw [map_map]; simp }
  symm
  refine expect_equiv E ?_ (fun _ _ => rfl)
  intro A
  have hS : A ∈ slice n d ↔ A.map e.toEmbedding ∈ slice n d := by
    simp only [slice,mem_powersetCard,subset_univ,true_and,card_map]
  have hSub : X ⊆ A ↔ X.map e.toEmbedding ⊆ A.map e.toEmbedding :=
    map_subset_map.symm
  have hD : Disjoint X A ↔ Disjoint (X.map e.toEmbedding) (A.map e.toEmbedding) :=
    (disjoint_map e.toEmbedding).symm
  cases mode <;> simp only [hiddenPartRows,mem_filter,E,Equiv.coe_fn_mk,← hS,← hSub,← hD]

/-- The squared change of a conditional field under one exchange is
dominated by the conditional mean of the hidden squared increment. -/
theorem hidden_part_exchange_jensen {n : ℕ} (mode : HiddenFieldMode) (d : ℕ)
    (X : Row n) (e : Equiv.Perm (Fin n)) (f : Row n → ℝ)
    (h : (hiddenPartRows mode d X).Nonempty) :
    ((𝔼 A ∈ hiddenPartRows mode d (X.map e.toEmbedding), f A) -
      (𝔼 A ∈ hiddenPartRows mode d X, f A))^2 ≤
      𝔼 A ∈ hiddenPartRows mode d X, (f (A.map e.toEmbedding)-f A)^2 := by
  rw [hidden_part_relabel_mean,← expect_sub_distrib]
  have H := expect_mul_sq_le_sq_mul_sq (hiddenPartRows mode d X)
    (fun A => f (A.map e.toEmbedding)-f A) (fun _ => 1)
  simpa only [mul_one,one_pow,expect_const h] using H

end WindowRanks
