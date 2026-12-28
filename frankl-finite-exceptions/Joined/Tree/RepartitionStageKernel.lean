module

public import Joined.Tree.RepartitionFourPrivateSeeds

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- The probability of changed total cutoff for one representative
pair in one stage, using the exact conditional completions. -/
noncomputable def binaryRepartitionPairMismatch {m N n d : ℕ} (A : CompletedOrderData m N n)
    (B : BinaryRepartitionState m N A.K A.g d) (j : Fin d) (x : Fin d → Bool)
    (r : RepartitionHalfSeed A.K × RepartitionHalfSeed A.g) (p : OrderPair m N) : ℝ :=
  letI : CharZero ℝ := Last.Lev.averagingCharZero
  let y := repartitionPartner j x
  let I := B.inside x ∪ B.inside y
  let O := B.outside x ∪ B.outside y
  let U : RowPair m N := (p.1 • I,p.2 • O)
  let X : RowPair m N := (p.1 • B.inside x,p.2 • B.outside x)
  let Y : RowPair m N := (p.1 • repartitionHalfRead I
    (repartition_stage_union_card j B.inside B.insideSize B.insideDisjoint x) r.1,
    p.2 • repartitionHalfRead O (repartition_stage_union_card j B.outside B.outsideSize B.outsideDisjoint x) r.2)
  privateCutoffAtSplit A U X (fun a => privateCutoffAtSplit A U Y (cutoffMismatch a))

/-- A fresh pair choice at the actual stage gives precisely the
conditional cutoff disagreement probability, uniformly in the
past positional state. -/
theorem binary_repartition_pair_mismatch_cost {m N n d : ℕ} (A : CompletedOrderData m N n)
    (B : BinaryRepartitionState m N A.K A.g d) (j : Fin d) (x : Fin d → Bool)
    (hI : 2*A.K+4*A.M ≤ m) (hO : 2*A.g+4*A.M ≤ N) (hclip : A.L ≤ A.M) :
    (𝔼 r : RepartitionHalfSeed A.K × RepartitionHalfSeed A.g,
      𝔼 p : OrderPair m N, binaryRepartitionPairMismatch A B j x r p) = privateDisagreementProbability A := by
  let y := repartitionPartner j x
  let X : RowPair m N := (B.inside x,B.outside x)
  let Y : RowPair m N := (B.inside y,B.outside y)
  let I := X.1∪Y.1
  let O := X.2∪Y.2
  have hIc : I.card = 2*A.K := repartition_stage_union_card j B.inside B.insideSize B.insideDisjoint x
  have hOc : O.card = 2*A.g := repartition_stage_union_card j B.outside B.outsideSize B.outsideDisjoint x
  have hX₁ : X.1 ∈ slice m A.K := mem_powersetCard.mpr ⟨subset_univ _,B.insideSize x⟩
  have hX₂ : X.2 ∈ slice N A.g := mem_powersetCard.mpr ⟨subset_univ _,B.outsideSize x⟩
  have hY₁ : Y.1 ∈ slice m A.K := mem_powersetCard.mpr ⟨subset_univ _,B.insideSize y⟩
  have hY₂ : Y.2 ∈ slice N A.g := mem_powersetCard.mpr ⟨subset_univ _,B.outsideSize y⟩
  have hxy : x ≠ y := Ne.symm ((repartition_partner_involution j).2.1 x)
  let f (p : OrderPair m N) (U : Row m) (V : Row N) :=
    privateCutoffAtSplit A (p.1 • I,p.2 • O) (p.1 • X.1,p.2 • X.2)
      (fun a => privateCutoffAtSplit A (p.1 • I,p.2 • O) (p.1 • U,p.2 • V) (cutoffMismatch a))
  rw [expect_comm]
  calc
    _ = 𝔼 p : OrderPair m N, 𝔼 U ∈ I.powersetCard A.K, 𝔼 V ∈ O.powersetCard A.g, f p U V := by
      refine expect_congr rfl fun p _ => ?_
      rw [← univ_product_univ,expect_product]
      exact repartition_two_part_uniform_half I O hIc hOc (fun U V _ _ => f p U V)
    _ = _ := by
      rw [← univ_product_univ,expect_product]
      exact repartition_private_pair_cost A X Y hX₁ hX₂ hY₁ hY₂
        (B.insideDisjoint hxy) (B.outsideDisjoint hxy) hI hO hclip

/-- Applying the pair cost inside the history uses an independent
fresh draw at the actual split coordinate of that stage. -/
theorem binary_repartition_history_pair_cost {m N n d : ℕ} (A : CompletedOrderData m N n)
    (B : BinaryRepartitionState m N A.K A.g d) (j : Fin d) (x : Fin d → Bool)
    (hI : 2*A.K+4*A.M ≤ m) (hO : 2*A.g+4*A.M ≤ N) (hclip : A.L ≤ A.M) :
    (𝔼 s : (Fin d → (Fin d → Bool) → RepartitionHalfSeed A.K × RepartitionHalfSeed A.g),
      𝔼 p : OrderPair m N, binaryRepartitionPairMismatch A (binaryRepartitionRun B s j.val) j x (s j x) p) =
      privateDisagreementProbability A := by
  haveI : Nonempty (RepartitionHalfSeed A.K) := ⟨⟨orderInterval (Function.Embedding.refl (Fin (2*A.K))) 0 A.K,
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩⟩⟩
  haveI : Nonempty (RepartitionHalfSeed A.g) := ⟨⟨orderInterval (Function.Embedding.refl (Fin (2*A.g))) 0 A.g,
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩⟩⟩
  rw [binary_repartition_fresh_pair_seed B j x (fun B r => 𝔼 p : OrderPair m N, binaryRepartitionPairMismatch A B j x r p)]
  simp only [binary_repartition_pair_mismatch_cost A _ j x hI hO hclip,Fintype.expect_const]

end WindowTree
