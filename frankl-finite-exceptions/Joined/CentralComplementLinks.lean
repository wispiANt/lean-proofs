module

public import Joined.PartitionTransport
public import Joined.ProtectedCompletion

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

/-- The rank coordinates preserve right-tagged sampling as well as the
unconditioned uniform rank law. -/
theorem rank_pair_tagged_probability {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) (k l : ℕ) (hkl : k+l = a.d) (y : Fin b.N) :
    let S := productSlice b.m b.N k l
    let A := acceptedRankPairs b hm D k l
    density (S.filter (fun X => y ∈ X.2)) (· ∈ A) =
      rankLink b D ((k : ℤ)-b.K) (rankPairOutside b hm y) := by
  classical
  intro S A
  let e : RowPair b.m b.N ↪ Row a.n := ⟨rankPairRow b hm,rankPairRow_injective b hm⟩
  let j : ℤ := (k : ℤ)-b.K
  have he : S.map e = b.rank j := by
    apply eq_of_subset_of_card_le
    · rintro X hX
      obtain ⟨P,hP,rfl⟩ := mem_map.mp hX
      exact rankPairRow_mem_rank b hm hkl hP
    · rw [card_map,rank_card b hm k l hkl]
      simp [S,productSlice,slice,card_product,card_powersetCard]
  have hey (X : RowPair b.m b.N) : rankPairOutside b hm y ∈ e X ↔ y ∈ X.2 := by
    have h : rankPairOutside b hm y ∉ initialSegment a.n b.m :=
      mem_compl.mp (orderEmbOfFin_mem _ _ _)
    change rankPairOutside b hm y ∈ rankPairRow b hm X ↔ _
    have he : (rankPairOutside b hm y ∈ rankPairRow b hm X) ↔
        rankPairOutside b hm y ∈ rankPairRow b hm X \ initialSegment a.n b.m := by
      simp [h]
    rw [he,rankPairRow_outside]
    exact mem_map' _
  have htag :
      (S.filter (fun X => y ∈ X.2)).map e =
        (b.rank j).filter (fun X => rankPairOutside b hm y ∈ X) := by
    rw [← he,filter_map]
    have H : S.filter ((fun X => rankPairOutside b hm y ∈ X) ∘ e) =
        S.filter (fun X => y ∈ X.2) := filter_congr (fun X _ => hey X)
    rw [H]
  unfold rankLink density
  change _ = ((b.rank j).filter (fun X => rankPairOutside b hm y ∈ X ∧ X ∈ D)).card /
    (((b.rank j).filter (fun X => rankPairOutside b hm y ∈ X)).card : ℝ)
  rw [← filter_filter,← htag,filter_map,card_map,card_map]
  have hPass : (S.filter (fun X => y ∈ X.2)).filter (· ∈ A) =
      (S.filter (fun X => y ∈ X.2)).filter ((· ∈ D) ∘ e) := by
    apply filter_congr
    intro X hX
    have hXS : X ∈ S := (mem_filter.mp hX).1
    simp [A,acceptedRankPairs,Function.comp_apply,e,show X ∈ productSlice b.m b.N k l from hXS]
  rw [hPass]

open Classical in
theorem central_reference_missing_link {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) (hK : b.K ≤ a.d) (hg : 0 < b.g) (hk : b.K ≤ b.m)
    (hG : b.g ≤ b.N) (y : Fin b.N) :
    let Z : RowPair b.m b.N := (∅,∅)
    let V := complementInside b hm Z
    let U := complementOutside b hm Z
    let E := complementAccepted b hm Z D b.K b.g
    let S := V.powersetCard b.K ×ˢ U.powersetCard b.g
    let Y := (rankPairOutside b hm y).val
    density (S.filter (fun X => Y ∈ X.2)) (· ∉ E) =
      1-rankLink b D 0 (rankPairOutside b hm y) := by
  classical
  intro Z V U E S Y
  have hkl : b.K+b.g = a.d := Nat.add_sub_of_le hK
  have he := complement_tagged_right_density b hm Z D b.K b.g y true
  let T := (productSlice b.m b.N b.K b.g).filter (fun X => y ∈ X.2)
  have hEmpty (X : RowPair b.m b.N) : PartDisjoint Z X := by simp [PartDisjoint,Z]
  simp only [hEmpty,filter_true,iff_true] at he
  have ht : T.Nonempty := by
    obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr (show b.K ≤ (univ : Row b.m).card by simpa using hk)
    obtain ⟨B,hB⟩ := powersetCard_nonempty.mpr
      (show b.g-1 ≤ ((univ : Row b.N).erase y).card by
        rw [card_erase_of_mem (mem_univ y),card_univ,Fintype.card_fin]
        omega)
    obtain ⟨hBs,hBc⟩ := mem_powersetCard.mp hB
    have hy : y ∉ B := fun hy => (notMem_erase _ _) (hBs hy)
    exact ⟨(A,insert y B),mem_filter.mpr ⟨mem_product.mpr ⟨hA,mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_insert_of_notMem hy,hBc]; omega⟩⟩,mem_insert_self _ _⟩⟩
  have hp := rank_pair_tagged_probability b hm D b.K b.g hkl y
  simp only [sub_self] at hp
  change density (S.filter (fun X => Y ∈ X.2)) (· ∉ E) =
    density T (· ∉ acceptedRankPairs b hm D b.K b.g) at he
  rw [he,partition_density_complement T ht (· ∈ acceptedRankPairs b hm D b.K b.g)]
  exact congrArg (1-·) hp

open Classical in
theorem central_reference_missing_avoid {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) (hD : Shifted D) (hK : b.K ≤ a.d) (hk : b.K ≤ b.m)
    (hG : b.g < b.N) (y : Fin b.N) :
    let Z : RowPair b.m b.N := (∅,∅)
    let V := complementInside b hm Z
    let U := complementOutside b hm Z
    let E := complementAccepted b hm Z D b.K b.g
    let S := V.powersetCard b.K ×ˢ U.powersetCard b.g
    let Y := (rankPairOutside b hm y).val
    (∀ z ∈ U, Y ≤ z) →
    density (S.filter (fun X => Y ∉ X.2)) (· ∉ E) ≤ 1-b.p D 0 := by
  classical
  intro Z V U E S Y hmin
  have hkl : b.K+b.g = a.d := Nat.add_sub_of_le hK
  have hY : Y ∈ U := by
    apply mem_map_of_mem
    simp [Z]
  have hVC : V.card = b.m := by
    rw [show V = complementInside b hm Z from rfl,complement_inside_card]
    simp [Z]
  have hUC : U.card = b.N := by
    rw [show U = complementOutside b hm Z from rfl,complement_outside_card]
    simp [Z]
  have hUV : b.g ≤ (U.erase Y).card := by rw [card_erase_of_mem hY,hUC]; omega
  let T := S.filter (fun X => Y ∉ X.2)
  have hT : T = V.powersetCard b.K ×ˢ (U.erase Y).powersetCard b.g := by
    ext X
    simp only [T,S,mem_filter,mem_product,mem_powersetCard]
    constructor
    · rintro ⟨⟨ha,hb,hc⟩,hd⟩
      exact ⟨ha,fun x hx => mem_erase.mpr ⟨fun h => hd (h ▸ hx),hb hx⟩,hc⟩
    · rintro ⟨ha,hb,hc⟩
      exact ⟨⟨ha,hb.trans (erase_subset _ _),hc⟩,fun hy => (notMem_erase _ _) (hb hy)⟩
  have hT₀ : T.Nonempty := by
    rw [hT]
    exact (powersetCard_nonempty.mpr (by rwa [hVC])).product (powersetCard_nonempty.mpr hUV)
  have hs := shifted_avoid_least_outside b hm Z D hD b.K b.g Y hmin hUV
  change density S (· ∈ E) ≤ density T (· ∈ E) at hs
  change density T (· ∉ E) ≤ _
  rw [partition_density_complement T hT₀ (· ∈ E)]
  have he := complement_accepted_missing_eq b hm Z D b.K b.g
  have hEmpty (X : RowPair b.m b.N) : PartDisjoint Z X := by simp [PartDisjoint,Z]
  simp only [hEmpty,filter_true] at he
  have hprod : (productSlice b.m b.N b.K b.g).Nonempty :=
    (powersetCard_nonempty.mpr (by simpa using hk)).product (powersetCard_nonempty.mpr (by simpa using hG.le))
  rw [partition_density_complement _ (hT₀.mono (filter_subset _ _)) (· ∈ E),
    partition_density_complement _ hprod (· ∈ acceptedRankPairs b hm D b.K b.g),
    accepted_rank_pair_density b hm D b.K b.g hkl,sub_self] at he
  linarith only [hs,he]

end WindowRanks
