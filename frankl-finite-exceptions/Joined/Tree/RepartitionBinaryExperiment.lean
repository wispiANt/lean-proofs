module

public import Mathlib.Data.Fintype.Pi
public import Joined.Tree.RepartitionUniformHalf

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Disjoint rows and their exact two-part central sizes. -/
structure BinaryRepartitionState (m N k l d : ℕ) where
  inside : (Fin d → Bool) → Row m
  outside : (Fin d → Bool) → Row N
  insideSize : ∀ x, (inside x).card = k
  outsideSize : ∀ x, (outside x).card = l
  insideDisjoint : Pairwise (fun x y => Disjoint (inside x) (inside y))
  outsideDisjoint : Pairwise (fun x y => Disjoint (outside x) (outside y))

/-- The paired union always has twice the single-row central size. -/
theorem repartition_stage_union_card {m d k : ℕ} (j : Fin d) (A : (Fin d → Bool) → Row m)
    (hA : ∀ x, (A x).card = k) (hD : Pairwise (fun x y => Disjoint (A x) (A y))) (x : Fin d → Bool) :
    (A x ∪ A (repartitionPartner j x)).card = 2*k := by
  rw [card_union_of_disjoint (hD (Ne.symm ((repartition_partner_involution j).2.1 x))),hA,hA,two_mul]

/-- One simultaneous stage. Only the seed at the zero-coordinate
representative of each pair is read. -/
noncomputable def binaryRepartitionStep {m N k l d : ℕ} (A : BinaryRepartitionState m N k l d)
    (j : Fin d) (s : (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l) :
    BinaryRepartitionState m N k l d := by
  let X y := repartitionHalfRead (A.inside y ∪ A.inside (repartitionPartner j y))
    (repartition_stage_union_card j A.inside A.insideSize A.insideDisjoint y) (s y).1
  let Y y := repartitionHalfRead (A.outside y ∪ A.outside (repartitionPartner j y))
    (repartition_stage_union_card j A.outside A.outsideSize A.outsideDisjoint y) (s y).2
  have hX := repartition_stage_rows_disjoint j A.inside X A.insideSize A.insideDisjoint
    (fun y _ => repartition_half_read_mem _ _ (s y).1)
  have hY := repartition_stage_rows_disjoint j A.outside Y A.outsideSize A.outsideDisjoint
    (fun y _ => repartition_half_read_mem _ _ (s y).2)
  exact ⟨repartitionStageRows j A.inside X,repartitionStageRows j A.outside Y,hX.1,hY.1,hX.2,hY.2⟩

theorem binary_repartition_stage_preserves_union {m N k l d : ℕ} (A : BinaryRepartitionState m N k l d)
    (j : Fin d) (s : (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l) (x : Fin d → Bool) :
    let B := binaryRepartitionStep A j s
    B.inside x ∪ B.inside (repartitionPartner j x) = A.inside x ∪ A.inside (repartitionPartner j x) ∧
    B.outside x ∪ B.outside (repartitionPartner j x) = A.outside x ∪ A.outside (repartitionPartner j x) := by
  intro B
  exact ⟨repartition_stage_rows_union j _ _ (fun y _ => (mem_powersetCard.mp
    (repartition_half_read_mem _ _ (s y).1)).1) x,
    repartition_stage_rows_union j _ _ (fun y _ => (mem_powersetCard.mp
      (repartition_half_read_mem _ _ (s y).2)).1) x⟩

/-- A full experiment gives each stage and address its own seed.
Only stages that exist are read, and the state remains disjoint. -/
noncomputable def binaryRepartitionRun {m N k l d : ℕ} (A : BinaryRepartitionState m N k l d)
    (s : Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l) :
    ℕ → BinaryRepartitionState m N k l d :=
  Nat.rec A (fun t B =>
    @dite _ (t < d) (Classical.propDecidable _)
      (fun h => binaryRepartitionStep B ⟨t,h⟩ (s ⟨t,h⟩))
      (fun _ => B))

theorem binary_repartition_run_step {m N k l d : ℕ} (A : BinaryRepartitionState m N k l d)
    (s : Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l)
    (t : ℕ) (h : t < d) :
    binaryRepartitionRun A s (t+1) =
      binaryRepartitionStep (binaryRepartitionRun A s t) ⟨t,h⟩ (s ⟨t,h⟩) := by
  change @dite _ (t < d) (Classical.propDecidable _)
    (fun ht => binaryRepartitionStep (binaryRepartitionRun A s t) ⟨t,ht⟩ (s ⟨t,ht⟩))
    (fun _ => binaryRepartitionRun A s t) = _
  rw [dite_eq_left h]

theorem binary_repartition_run_done {m N k l d : ℕ} (A : BinaryRepartitionState m N k l d)
    (s : Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l)
    (t : ℕ) (h : ¬ t < d) :
    binaryRepartitionRun A s (t+1) = binaryRepartitionRun A s t := by
  change @dite _ (t < d) (Classical.propDecidable _)
    (fun ht => binaryRepartitionStep (binaryRepartitionRun A s t) ⟨t,ht⟩ (s ⟨t,ht⟩))
    (fun _ => binaryRepartitionRun A s t) = _
  rw [dite_eq_right h]

end WindowTree
