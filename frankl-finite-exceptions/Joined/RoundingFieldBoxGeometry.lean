module

public import Joined.HiddenConditionalFeasible

@[expose] public section

open Finset Window

namespace WindowRanks

/-- The ground-set coordinates of the actual rank pair record
exactly the two part sizes. -/
theorem rounding_rank_pair_cardinalities {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (U : Row b.m) (V : Row b.N) :
    prefixCount b.m (rankPairRow b hm (U,V)) = U.card ∧
      (rankPairRow b hm (U,V)).card-prefixCount b.m (rankPairRow b hm (U,V)) = V.card := by
  let X := rankPairRow b hm (U,V)
  have h₁ : prefixCount b.m X = U.card := by
    rw [prefixCount,rankPairRow_inside,card_map]
  have h₂ := card_sdiff_add_card_inter X (initialSegment a.n b.m)
  change (X \ initialSegment a.n b.m).card+prefixCount b.m X = X.card at h₂
  rw [show (X \ initialSegment a.n b.m).card = V.card by rw [rankPairRow_outside,card_map]] at h₂
  change V.card+prefixCount b.m X = X.card at h₂
  exact ⟨h₁,by
    change X.card-prefixCount b.m X = V.card
    omega⟩

/-- The corrected full-row margin hypothesis supplies feasibility
and the two separate numerical margins on the ordered rectangle. -/
theorem rounding_field_box_geometry {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) (W : ℕ) (R c : ℝ) (hR : (W : ℝ) ≤ R)
    (hW : W ≤ b.K ∧ W ≤ b.g) (hI : b.K+W ≤ b.m) (hO : b.g+W ≤ b.N)
    (hField : ∀ X : Row a.n,
      |(prefixCount b.m X : ℝ)-b.K| ≤ R →
      |((X.card-prefixCount b.m X : ℕ) : ℝ)-b.g| ≤ R →
      (F.conditionalRows b X).Nonempty ∧ HiddenFieldMode.rec (motive := fun _ => Prop)
        (c*(b.K : ℝ) ≤ (F.insideSize : ℝ)-prefixCount b.m X ∧
          c*(b.g : ℝ) ≤ (F.outsideSize : ℝ)-(X.card-prefixCount b.m X : ℕ))
        (c*(b.K : ℝ) ≤ (b.m : ℝ)-prefixCount b.m X-F.insideSize ∧
          c*(b.g : ℝ) ≤ (b.N : ℝ)-(X.card-prefixCount b.m X : ℕ)-F.outsideSize) F.mode) :
    (F.insideSize ≤ b.m ∧ F.outsideSize ≤ b.N) ∧
    ∀ s t : ℕ, b.K-W ≤ s → s ≤ b.K+W → b.g-W ≤ t → t ≤ b.g+W →
      (∀ U ∈ slice b.m s, ∀ V ∈ slice b.N t,
        (F.conditionalRows b (rankPairRow b hm (U,V))).Nonempty) ∧
      HiddenFieldMode.rec (motive := fun _ => Prop)
        (c*(b.K : ℝ) ≤ (F.insideSize : ℝ)-s ∧ c*(b.g : ℝ) ≤ (F.outsideSize : ℝ)-t)
        (c*(b.K : ℝ) ≤ (b.m : ℝ)-s-F.insideSize ∧ c*(b.g : ℝ) ≤ (b.N : ℝ)-t-F.outsideSize) F.mode := by
  classical
  have hPt (s t : ℕ) (hs₁ : b.K-W ≤ s) (hs₂ : s ≤ b.K+W)
      (ht₁ : b.g-W ≤ t) (ht₂ : t ≤ b.g+W) (U : Row b.m) (hU : U ∈ slice b.m s)
      (V : Row b.N) (hV : V ∈ slice b.N t) :=
    hField (rankPairRow b hm (U,V)) (by
      rw [(rounding_rank_pair_cardinalities b hm U V).1,(mem_powersetCard.mp hU).2]
      apply (abs_le.mpr ?_).trans hR
      have h₁ : (b.K : ℝ) ≤ s+W := by exact_mod_cast (show b.K ≤ s+W by omega)
      have h₂ : (s : ℝ) ≤ b.K+W := by exact_mod_cast hs₂
      constructor <;> linarith)
      (by
        rw [(rounding_rank_pair_cardinalities b hm U V).2,(mem_powersetCard.mp hV).2]
        apply (abs_le.mpr ?_).trans hR
        have h₁ : (b.g : ℝ) ≤ t+W := by exact_mod_cast (show b.g ≤ t+W by omega)
        have h₂ : (t : ℝ) ≤ b.g+W := by exact_mod_cast ht₂
        constructor <;> linarith)
  have hCentral (U : Row b.m) (hU : U ∈ slice b.m b.K) (V : Row b.N) (hV : V ∈ slice b.N b.g) :
      (F.conditionalRows b (rankPairRow b hm (U,V))).Nonempty :=
    (hPt b.K b.g (by omega) (by omega) (by omega) (by omega) U hU V hV).1
  obtain ⟨U,hU⟩ := powersetCard_nonempty.mpr (show b.K ≤ (univ : Row b.m).card by
    rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨V,hV⟩ := powersetCard_nonempty.mpr (show b.g ≤ (univ : Row b.N).card by
    rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨X,hX⟩ := hCentral U hU V hV
  let e := rankPairEquiv b hm
  have hX' : rankPairRow b hm (e.symm X) = X := e.apply_symm_apply X
  rw [← hX',hidden_field_conditioning_coordinates] at hX
  obtain ⟨hX₁,hX₂⟩ := mem_product.mp hX
  have hMem {n d : ℕ} (X Y : Row n) (hY : Y ∈ hiddenPartRows F.mode d X) :
      Y ∈ slice n d := by
    unfold hiddenPartRows at hY
    generalize F.mode = mode at hY
    cases mode <;> exact (mem_filter.mp hY).1
  have hSize {n d : ℕ} (Y : Row n) (hY : Y ∈ slice n d) : d ≤ n :=
    (mem_powersetCard.mp hY).2 ▸ (card_le_univ Y).trans_eq (Fintype.card_fin n)
  refine ⟨⟨hSize _ (hMem _ _ hX₁),hSize _ (hMem _ _ hX₂)⟩,?_⟩
  intro s t hs₁ hs₂ ht₁ ht₂
  refine ⟨fun A hA B hB => (hPt s t hs₁ hs₂ ht₁ ht₂ A hA B hB).1,?_⟩
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr (show s ≤ (univ : Row b.m).card by
    rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨B,hB⟩ := powersetCard_nonempty.mpr (show t ≤ (univ : Row b.N).card by
    rw [card_univ,Fintype.card_fin]; omega)
  have H := (hPt s t hs₁ hs₂ ht₁ ht₂ A hA B hB).2
  rw [(rounding_rank_pair_cardinalities b hm A B).2,(rounding_rank_pair_cardinalities b hm A B).1,
    (mem_powersetCard.mp hA).2,(mem_powersetCard.mp hB).2] at H
  exact H

end WindowRanks
