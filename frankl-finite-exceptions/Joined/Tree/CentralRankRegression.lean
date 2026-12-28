module

public import Joined.Tree.CurvatureSliceMoments
public import Joined.Tree.DeletedNestedSlices

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowTree

/-- Given the observed smaller row, completing it uniformly to a
larger row multiplies its centered score by the ratio of the two
unobserved margins. -/
theorem centered_superset_score {α : Type*} [DecidableEq α] (A U : Finset α)
    (hU : U ⊆ A) (k : ℕ) (hk : U.card ≤ k) (hkA : k ≤ A.card) (hn : U.card < A.card)
    (c : α → ℝ) (hc : ∑ x ∈ A, c x = 0) :
    (𝔼 Y ∈ (A.powersetCard k).filter (fun Y => U ⊆ Y), ∑ x ∈ Y, c x) =
      ((A.card-k : ℕ) : ℝ)/((A.card-U.card : ℕ) : ℝ)*(∑ x ∈ U,c x) := by
  have hr : k-U.card ≤ (A \ U).card := by rw [card_sdiff_of_subset hU]; omega
  let Q := (∑ x ∈ U,c x)
  have hEq : (𝔼 Y ∈ (A.powersetCard k).filter (fun Y => U ⊆ Y), ∑ x ∈ Y, c x) =
      𝔼 V ∈ (A \ U).powersetCard (k-U.card), (Q + ∑ x ∈ V,c x) := by
    refine expect_bij' (fun Y _ => Y \ U) (fun V _ => U∪V) ?_ ?_ ?_ ?_ ?_
    · intro Y hY
      obtain ⟨hYa,hYc⟩ := mem_filter.mp hY
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ (mem_powersetCard.mp hYa).1,by
        rw [card_sdiff_of_subset hYc,(mem_powersetCard.mp hYa).2]⟩
    · intro V hV
      obtain ⟨hVa,hVc⟩ := mem_powersetCard.mp hV
      have hdis : Disjoint U V := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hVa hy)).2 hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hU (hVa.trans sdiff_subset),by
        rw [card_union_of_disjoint hdis,hVc,Nat.add_sub_of_le hk]⟩,subset_union_left⟩
    · intro Y hY
      exact union_sdiff_of_subset (mem_filter.mp hY).2
    · intro V hV
      have hd : V ⊆ A \ U := (mem_powersetCard.mp hV).1
      ext x
      simp only [mem_sdiff,mem_union]
      have hm : x ∈ V → x ∉ U := fun hx => (mem_sdiff.mp (hd hx)).2
      tauto
    · intro Y hY
      have hsub := (mem_filter.mp hY).2
      have hdis : Disjoint U (Y \ U) := disjoint_sdiff
      change (∑ x ∈ Y,c x) = _
      rw [← sum_union hdis,union_sdiff_of_subset hsub]
  rw [hEq,expect_add_distrib,expect_const (powersetCard_nonempty.mpr hr)]
  change Q+smean (A \ U) (k-U.card) (fun V => ∑ x ∈ V,c x) = _
  rw [conditional_disjoint_score_mean A U hU (k-U.card) hr c hc]
  dsimp only [Q]
  have hp : ((A.card-U.card : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hn).ne'
  field_simp
  push_cast [Nat.cast_sub hkA,Nat.cast_sub hn.le,Nat.cast_sub hk]
  ring

/-- At a negative offset the inside row has shrunk and the outside
row has grown. The conditional central score at that rank is the
sum of a margin-ratio inside score and a size-ratio outside score. -/
theorem central_rank_score_regression {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (O : Finset β) (k K g l : ℕ)
    (hk : k ≤ K) (hK : K < I.card) (hg : g ≤ l) (hl : l ≤ O.card) (hl₀ : 0 < l)
    (c : α → ℝ) (b : β → ℝ) (hc : ∑ x ∈ I,c x = 0)
    (f : Finset α → Finset β → ℝ) :
    (𝔼 X ∈ I.powersetCard K, 𝔼 Y ∈ O.powersetCard g, 𝔼 U ∈ X.powersetCard k,
      𝔼 V ∈ (O.powersetCard l).filter (fun V => Y ⊆ V),
        f U V*((∑ x ∈ X,c x)+(∑ y ∈ Y,b y))) =
      𝔼 U ∈ I.powersetCard k, 𝔼 V ∈ O.powersetCard l,
        f U V*(((I.card-K : ℕ) : ℝ)/((I.card-k : ℕ) : ℝ)*(∑ x ∈ U,c x)+
          (g : ℝ)/l*(∑ y ∈ V,b y)) := by
  let G (U : Finset α) (X : Finset α) (Y : Finset β) (V : Finset β) :=
    f U V*((∑ x ∈ X,c x)+(∑ y ∈ Y,b y))
  calc
    _ = 𝔼 X ∈ I.powersetCard K, 𝔼 U ∈ X.powersetCard k, 𝔼 Y ∈ O.powersetCard g,
        𝔼 V ∈ (O.powersetCard l).filter (fun V => Y ⊆ V), G U X Y V := by
      exact expect_congr rfl fun X _ => expect_comm ..
    _ = 𝔼 U ∈ I.powersetCard k, 𝔼 X ∈ (I.powersetCard K).filter (fun X => U ⊆ X),
        𝔼 Y ∈ O.powersetCard g, 𝔼 V ∈ (O.powersetCard l).filter (fun V => Y ⊆ V), G U X Y V :=
      (deleted_nested_slice_disintegration I k K hk _).symm
    _ = 𝔼 U ∈ I.powersetCard k, 𝔼 X ∈ (I.powersetCard K).filter (fun X => U ⊆ X),
        𝔼 V ∈ O.powersetCard l, 𝔼 Y ∈ V.powersetCard g, G U X Y V :=
      expect_congr rfl fun U _ => expect_congr rfl fun X _ => deleted_nested_slice_disintegration O g l hg _
    _ = 𝔼 U ∈ I.powersetCard k, 𝔼 V ∈ O.powersetCard l,
        𝔼 X ∈ (I.powersetCard K).filter (fun X => U ⊆ X), 𝔼 Y ∈ V.powersetCard g, G U X Y V :=
      expect_congr rfl fun U _ => expect_comm ..
    _ = _ := by
      refine expect_congr rfl fun U hu => expect_congr rfl fun V hv => ?_
      obtain ⟨hU,hUc⟩ := mem_powersetCard.mp hu
      have hVc := (mem_powersetCard.mp hv).2
      have he := centered_superset_score I U hU K (hUc ▸ hk) hK.le (hUc ▸ hk.trans_lt hK) c hc
      have hY : (V.powersetCard g).Nonempty := powersetCard_nonempty.mpr (hVc ▸ hg)
      have hX : ((I.powersetCard K).filter (fun X => U ⊆ X)).Nonempty := by
        have hroom : K-U.card ≤ (I \ U).card := by rw [card_sdiff_of_subset hU,hUc]; omega
        obtain ⟨W,hw⟩ := powersetCard_nonempty.mpr hroom
        obtain ⟨hwa,hwc⟩ := mem_powersetCard.mp hw
        have hd : Disjoint U W := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hwa hy)).2 hx
        refine ⟨U∪W,mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨union_subset hU (hwa.trans sdiff_subset),?_⟩,subset_union_left⟩⟩
        rw [card_union_of_disjoint hd,hUc,hwc,hUc,Nat.add_sub_of_le hk]
      simp only [G,← mul_expect,expect_add_distrib,expect_const hY,expect_const hX]
      have hy : (𝔼 Y ∈ V.powersetCard g, ∑ y ∈ Y,b y) = (g : ℝ)/l*(∑ y ∈ V,b y) := by
        change smean V g (fun Y => ∑ y ∈ Y,b y) = _
        rw [smean_linear (hVc ▸ hg),hVc]
      rw [he,hy,hUc]

end WindowTree
