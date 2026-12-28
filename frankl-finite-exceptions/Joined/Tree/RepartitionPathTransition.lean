module

public import Joined.Tree.RepartitionFreshPathState

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- The complement of a uniform half is itself a uniform half. -/
theorem repartition_uniform_complement_half {m k : ℕ} (U : Row m) (hU : U.card = 2*k)
    (F : Row m → ℝ) :
    (𝔼 X ∈ U.powersetCard k, F (U \ X)) = 𝔼 X ∈ U.powersetCard k, F X := by
  have hm (X : Row m) (hx : X ∈ U.powersetCard k) : U \ X ∈ U.powersetCard k := by
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hx
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hsub,hU,hc]; omega⟩
  refine expect_bij' (fun X _ => U \ X) (fun X _ => U \ X) hm hm ?_ ?_ (fun _ _ => rfl)
  all_goals intro X hx; exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hx).1

/-- Either recipient in a pair receives a uniform half of the
same actual union. -/
theorem repartition_uniform_half_recipient {m k : ℕ} (U : Row m) (hU : U.card = 2*k)
    (b : Bool) (F : Row m → ℝ) :
    (𝔼 s : RepartitionHalfSeed k, F (if b then U \ repartitionHalfRead U hU s else repartitionHalfRead U hU s)) =
      𝔼 X ∈ U.powersetCard k, F X := by
  cases b
  · exact repartition_uniform_half_read U hU F
  · exact (repartition_uniform_half_read U hU (fun X => F (U \ X))).trans (repartition_uniform_complement_half U hU F)

/-- Along the focal path of one descendant, the actual positional
transition takes a uniform half of the current and fresh rows. -/
theorem binary_repartition_path_transition {m N k l d : ℕ}
    (B : BinaryRepartitionState m N k l d) (j : Fin d) (original final : Fin d → Bool)
    (s : (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l)
    (F : RowPair m N → ℝ) :
    let x := repartitionPathAddress j.val original final
    let y := repartitionPartner j x
    let z := repartitionPathAddress (j.val+1) original final
    let p := repartitionPairAddress j x
    (𝔼 r : RepartitionHalfSeed k × RepartitionHalfSeed l,
      let C := binaryRepartitionStep B j (Function.update s p r)
      F (C.inside z,C.outside z)) =
      𝔼 U ∈ (B.inside x ∪ B.inside y).powersetCard k,
      𝔼 V ∈ (B.outside x ∪ B.outside y).powersetCard l, F (U,V) := by
  classical
  intro x y z p
  have h₁ : repartitionPairAddress j z = p := by
    rcases repartition_path_address_step j original final with h | h
    · rw [show z = x from h]
    · rw [show z = y from h]
      exact (repartition_pair_address_spec j x).2
  have h₂ {n : ℕ} (A : (Fin d → Bool) → Row n) : A p ∪ A (repartitionPartner j p) = A x ∪ A y := by
    cases hx : x j
    · simp [p,y,repartitionPairAddress,hx]
    · simp only [p,y,repartitionPairAddress,hx,ite_true,(repartition_partner_involution j).1 x]
      exact union_comm ..
  let U := B.inside p ∪ B.inside (repartitionPartner j p)
  let V := B.outside p ∪ B.outside (repartitionPartner j p)
  have hUc : U.card = 2*k := repartition_stage_union_card j B.inside B.insideSize B.insideDisjoint p
  have hVc : V.card = 2*l := repartition_stage_union_card j B.outside B.outsideSize B.outsideDisjoint p
  let X (r : RepartitionHalfSeed k) := if z j then U \ repartitionHalfRead U hUc r else repartitionHalfRead U hUc r
  let Y (r : RepartitionHalfSeed l) := if z j then V \ repartitionHalfRead V hVc r else repartitionHalfRead V hVc r
  have hread (r : RepartitionHalfSeed k × RepartitionHalfSeed l) :
      let C := binaryRepartitionStep B j (Function.update s p r)
      F (C.inside z,C.outside z) = F (X r.1,Y r.2) := by
    simp only [binaryRepartitionStep,repartitionStageRows,h₁,Function.update_self,X,Y,U,V]
  rw [expect_congr rfl (fun r _ => hread r),← univ_product_univ,expect_product]
  calc
    _ = 𝔼 r : RepartitionHalfSeed k, 𝔼 Y ∈ V.powersetCard l, F (X r,Y) :=
      expect_congr rfl fun r _ => repartition_uniform_half_recipient V hVc (z j) (fun Y => F (X r,Y))
    _ = 𝔼 X ∈ U.powersetCard k, 𝔼 Y ∈ V.powersetCard l, F (X,Y) :=
      repartition_uniform_half_recipient U hUc (z j) (fun X => 𝔼 Y ∈ V.powersetCard l, F (X,Y))
    _ = _ := by rw [show U = _ from h₂ B.inside,show V = _ from h₂ B.outside]

end WindowTree
