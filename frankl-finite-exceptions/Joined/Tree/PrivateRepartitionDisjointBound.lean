module

public import Joined.Tree.RepartitionEndpointCompletion

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

/-- Uniformly relabeled disjoint positional rows, in both parts,
have the simultaneous disjoint law. -/
theorem uniform_two_part_disjoint_rows {m N k l : ℕ} (X Y : RowPair m N)
    (hX₁ : X.1 ∈ slice m k) (hX₂ : X.2 ∈ slice N l)
    (hY₁ : Y.1 ∈ slice m k) (hY₂ : Y.2 ∈ slice N l)
    (hd₁ : Disjoint X.1 Y.1) (hd₂ : Disjoint X.2 Y.2)
    (F : RowPair m N → RowPair m N → ℝ) :
    (𝔼 p : OrderPair m N, F (p.1 • X.1,p.2 • X.2) (p.1 • Y.1,p.2 • Y.2)) =
      𝔼 P ∈ disjointRowPairs m N k l k l, F P.1 P.2 := by
  let I := (slice m k ×ˢ slice m k).filter (fun P => Disjoint P.1 P.2)
  let O := (slice N l ×ˢ slice N l).filter (fun P => Disjoint P.1 P.2)
  rw [← univ_product_univ,expect_product]
  calc
    _ = 𝔼 p : Equiv.Perm (Fin m), 𝔼 V ∈ O, F (p • X.1,V.1) (p • Y.1,V.2) :=
      expect_congr rfl fun p _ => uniform_permuted_pair hX₂ hY₂ hd₂ (fun V => F (p • X.1,V.1) (p • Y.1,V.2))
    _ = 𝔼 U ∈ I, 𝔼 V ∈ O, F (U.1,V.1) (U.2,V.2) :=
      uniform_permuted_pair hX₁ hY₁ hd₁ (fun U => 𝔼 V ∈ O, F (U.1,V.1) (U.2,V.2))
    _ = _ := (pairExpectation_rearrange_sizes (fun P => F P.1 P.2)).symm

/-- A pair of distinct final rows obeys the disjoint rejection
product bound, even after all the random stages have been applied. -/
theorem binary_repartition_final_pair_rejection {m N n d : ℕ} (A : CompletedOrderData m N n)
    (B : BinaryRepartitionState m N A.K A.g d)
    (s : Fin d → (Fin d → Bool) → RepartitionHalfSeed A.K × RepartitionHalfSeed A.g)
    (x y : Fin d → Bool) (hxy : x ≠ y) (j : ℕ)
    (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y) (hF : Shifted A.family)
    (hI : 2*A.K ≤ m) (hO : 2*A.g ≤ N) :
    (𝔼 p : OrderPair m N, 𝔼 z : (Fin (d+1) × (Fin d → Bool) → RepartitionPrivateSeed m N A.K A.g),
      if binaryRepartitionCutoff A B s d le_rfl p z x < -(j : ℤ) ∧
        binaryRepartitionCutoff A B s d le_rfl p z y < -(j : ℤ) then (1 : ℝ) else 0) ≤
      (𝔼 U ∈ slice m A.K, 𝔼 V ∈ slice N A.g, actualPrivateRejection A j U V)^2 := by
  let C := binaryRepartitionRun B s d
  let X : RowPair m N := (C.inside x,C.outside x)
  let Y : RowPair m N := (C.inside y,C.outside y)
  let Q (X : RowPair m N) := actualPrivateRejection A j X.1 X.2
  let t : Fin (d+1) := ⟨d,by omega⟩
  have hne : (t,x) ≠ (t,y) := fun h => hxy (congrArg Prod.snd h)
  have he (p : OrderPair m N) := binary_repartition_endpoint_rejection A B s p t t x y hne j j hI hO
  change _ ≤ _
  rw [expect_congr rfl (fun p _ => he p)]
  have hX₁ : X.1 ∈ slice m A.K := mem_powersetCard.mpr ⟨subset_univ _,C.insideSize x⟩
  have hX₂ : X.2 ∈ slice N A.g := mem_powersetCard.mpr ⟨subset_univ _,C.outsideSize x⟩
  have hY₁ : Y.1 ∈ slice m A.K := mem_powersetCard.mpr ⟨subset_univ _,C.insideSize y⟩
  have hY₂ : Y.2 ∈ slice N A.g := mem_powersetCard.mpr ⟨subset_univ _,C.outsideSize y⟩
  change (𝔼 p : OrderPair m N, Q (p.1 • X.1,p.2 • X.2)*Q (p.1 • Y.1,p.2 • Y.2)) ≤ _
  rw [uniform_two_part_disjoint_rows X Y hX₁ hX₂ hY₁ hY₂ (C.insideDisjoint hxy) (C.outsideDisjoint hxy)
    (fun X Y => Q X*Q Y)]
  have h := private_disjoint_rejection_product A j hσ hτ hd hsep hF hI hO
  simpa only [expectation,← expect_eq_sum_div_card,productSlice,expect_product] using h

end WindowTree
