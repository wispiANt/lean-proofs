module

public import Joined.NaturalRankTests

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

open Classical in
/-- Full reference rank before any target is exposed. Its natural
coordinates have the same passing density as the original rank. -/
theorem natural_rank_reference_density {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) (k l : ℕ) (hkl : k+l = a.d) :
    let Z : RowPair b.m b.N := (∅,∅)
    let V := complementInside b hm Z
    let U := complementOutside b hm Z
    let E := naturalRankFamily a V U D k l
    density (V.powersetCard k ×ˢ U.powersetCard l) (· ∈ E) = b.p D ((k : ℤ)-b.K) := by
  classical
  intro Z V U E
  let T := productSlice b.m b.N k l
  let A := acceptedRankPairs b hm D k l
  let e := complementPairEmbedding b hm
  have H := complement_product_map b hm Z k l
  have he (X : RowPair b.m b.N) : PartDisjoint Z X := by simp [PartDisjoint,Z]
  simp only [he,filter_true] at H
  change T.map e = V.powersetCard k ×ˢ U.powersetCard l at H
  rw [← H,density,filter_map,card_map,card_map,← accepted_rank_pair_density b hm D k l hkl]
  change ((T.filter ((· ∈ E) ∘ e)).card : ℝ)/T.card = density T (· ∈ A)
  have hE : T.filter ((· ∈ E) ∘ e) = T.filter (· ∈ A) := by
    apply filter_congr
    intro X hX
    have HX := mem_map_of_mem e hX
    rw [H] at HX
    simp only [E,naturalRankFamily,A,acceptedRankPairs,Function.comp_apply,mem_filter,
      HX,show X ∈ productSlice b.m b.N k l from hX,true_and]
    rw [complementPairRow b hm]
  rw [hE]
  rfl

open Classical in
theorem natural_rank_reference_tag_left {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) (k l : ℕ) (hkl : k+l = a.d) (x : Fin b.m) :
    let Z : RowPair b.m b.N := (∅,∅)
    let V := complementInside b hm Z
    let U := complementOutside b hm Z
    let E := naturalRankFamily a V U D k l
    let S := V.powersetCard k ×ˢ U.powersetCard l
    density (S.filter (fun X => (rankPairInside b hm x).val ∈ X.1)) (· ∈ E) =
      rankLink b D ((k : ℤ)-b.K) (rankPairInside b hm x) := by
  classical
  intro Z V U E S
  let T := productSlice b.m b.N k l
  let A := acceptedRankPairs b hm D k l
  let e := complementPairEmbedding b hm
  have H := complement_product_map b hm Z k l
  have he (X : RowPair b.m b.N) : PartDisjoint Z X := by simp [PartDisjoint,Z]
  simp only [he,filter_true] at H
  change T.map e = S at H
  have hE (X : RowPair b.m b.N) (hX : X ∈ T) : e X ∈ E ↔ X ∈ A := by
    have HX := mem_map_of_mem e hX
    rw [H] at HX
    change e X ∈ V.powersetCard k ×ˢ U.powersetCard l at HX
    simp only [E,naturalRankFamily,A,acceptedRankPairs,mem_filter,HX,
      show X ∈ productSlice b.m b.N k l from hX,true_and]
    rw [complementPairRow b hm]
  let R := T.filter (fun X => x ∈ X.1)
  have he' (X : RowPair b.m b.N) : (rankPairInside b hm x).val ∈ (e X).1 ↔ x ∈ X.1 :=
    mem_map' _
  have hR : R.map e = S.filter (fun X => (rankPairInside b hm x).val ∈ X.1) := by
    rw [← H,filter_map]
    have H' : T.filter (((fun X : Finset ℕ × Finset ℕ => (rankPairInside b hm x).val ∈ X.1)) ∘ e) = R :=
      filter_congr (fun X _ => he' X)
    rw [H']
  rw [← hR,density,filter_map,card_map,card_map,← rank_pair_left_tagged_probability b hm D k l hkl x]
  have H' : R.filter ((· ∈ E) ∘ e) = R.filter (· ∈ A) :=
    filter_congr (fun X hX => hE X (mem_filter.mp hX).1)
  rw [H']
  rfl
open Classical in
theorem natural_rank_reference_tag_right {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) (k l : ℕ) (hkl : k+l = a.d) (x : Fin b.N) :
    let Z : RowPair b.m b.N := (∅,∅)
    let V := complementInside b hm Z
    let U := complementOutside b hm Z
    let E := naturalRankFamily a V U D k l
    let S := V.powersetCard k ×ˢ U.powersetCard l
    density (S.filter (fun X => (rankPairOutside b hm x).val ∈ X.2)) (· ∈ E) =
      rankLink b D ((k : ℤ)-b.K) (rankPairOutside b hm x) := by
  classical
  intro Z V U E S
  let T := productSlice b.m b.N k l
  let A := acceptedRankPairs b hm D k l
  let e := complementPairEmbedding b hm
  have H := complement_product_map b hm Z k l
  have he (X : RowPair b.m b.N) : PartDisjoint Z X := by simp [PartDisjoint,Z]
  simp only [he,filter_true] at H
  change T.map e = S at H
  have hE (X : RowPair b.m b.N) (hX : X ∈ T) : e X ∈ E ↔ X ∈ A := by
    have HX := mem_map_of_mem e hX
    rw [H] at HX
    change e X ∈ V.powersetCard k ×ˢ U.powersetCard l at HX
    simp only [E,naturalRankFamily,A,acceptedRankPairs,mem_filter,HX,
      show X ∈ productSlice b.m b.N k l from hX,true_and]
    rw [complementPairRow b hm]
  let R := T.filter (fun X => x ∈ X.2)
  have he' (X : RowPair b.m b.N) : (rankPairOutside b hm x).val ∈ (e X).2 ↔ x ∈ X.2 :=
    mem_map' _
  have hR : R.map e = S.filter (fun X => (rankPairOutside b hm x).val ∈ X.2) := by
    rw [← H,filter_map]
    have H' : T.filter (((fun X : Finset ℕ × Finset ℕ => (rankPairOutside b hm x).val ∈ X.2)) ∘ e) = R :=
      filter_congr (fun X _ => he' X)
    rw [H']
  rw [← hR,density,filter_map,card_map,card_map,← rank_pair_tagged_probability b hm D k l hkl x]
  have H' : R.filter ((· ∈ E) ∘ e) = R.filter (· ∈ A) :=
    filter_congr (fun X hX => hE X (mem_filter.mp hX).1)
  rw [H']
  rfl

end WindowRanks
