module

public import Joined.RankProtectedExposure

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

open Classical in
theorem rank_target_avoidance_cost {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) (hD : Shifted D) {n k l : ℕ} (hN : n+1 = b.N) (y : Fin b.N)
    (hk : k ≤ b.m) (hl : l ≤ n) (hkl : k+l = a.d) :
    let Z₀ : RowPair b.m b.N := (∅,∅)
    let Y := (rankPairOutside b hm y).val
    let U := complementOutside b hm Z₀
    let S := productSlice b.m n k l
    let G := S.filter fun Z => protectedPairTo hN y false Z ∈ acceptedRankPairs b hm D k l
    let ρ := b.p D ((k : ℤ)-b.K)
    (∀ z ∈ U, Y ≤ z) → 0 < ρ →
      G.Nonempty ∧ -Real.log ((G.card : ℝ)/S.card) ≤ -Real.log ρ := by
  classical
  intro Z₀ Y U S G ρ hmin hρ
  let V := complementInside b hm Z₀
  let E := complementAccepted b hm Z₀ D k l
  let C := V.powersetCard k ×ˢ U.powersetCard l
  let A := acceptedRankPairs b hm D k l
  let T := productSlice b.m b.N k l
  let Q := C.filter (fun X => Y ∉ X.2)
  have hY : Y ∈ U := by
    apply mem_map_of_mem
    simp [Z₀]
  have hVC : V.card = b.m := by
    rw [show V = complementInside b hm Z₀ from rfl,complement_inside_card]
    simp [Z₀]
  have hUC : U.card = n+1 := by
    rw [show U = complementOutside b hm Z₀ from rfl,complement_outside_card]
    simpa [Z₀] using hN.symm
  have hlU : l ≤ (U.erase Y).card := by rwa [card_erase_of_mem hY,hUC,Nat.add_sub_cancel]
  have hVC' : k ≤ V.card := hVC ▸ hk
  have hQC : Q = V.powersetCard k ×ˢ (U.erase Y).powersetCard l := by
    ext X
    simp only [Q,C,mem_filter,mem_product,mem_powersetCard]
    constructor
    · rintro ⟨⟨ha,hb,hc⟩,hd⟩
      exact ⟨ha,fun x hx => mem_erase.mpr ⟨fun h => hd (h ▸ hx),hb hx⟩,hc⟩
    · rintro ⟨ha,hb,hc⟩
      exact ⟨⟨ha,hb.trans (erase_subset _ _),hc⟩,fun hy => (notMem_erase _ _) (hb hy)⟩
  have hQne : Q.Nonempty := by
    rw [hQC]
    exact (powersetCard_nonempty.mpr hVC').product (powersetCard_nonempty.mpr hlU)
  have hCne : C.Nonempty := hQne.mono (filter_subset _ _)
  have hS₀ : S.Nonempty :=
    (powersetCard_nonempty.mpr (by simpa using hk)).product
      (powersetCard_nonempty.mpr (by simpa using hl))
  have hT₀ : T.Nonempty :=
    (powersetCard_nonempty.mpr (by simpa using hk)).product
      (powersetCard_nonempty.mpr (by simpa using show l ≤ b.N by omega))
  have hEnt : density S (· ∉ G) = density Q (· ∉ E) := by
    have H := protectedPairTo_reference_density hN y false (k := k) (l := l) A
    simp only [Bool.toNat_false,Nat.add_zero,Bool.false_eq_true,iff_false] at H
    have H' := complement_tagged_right_density b hm Z₀ D k l y false
    have hEmpty (X : RowPair b.m b.N) : PartDisjoint Z₀ X := by simp [PartDisjoint,Z₀]
    simp only [hEmpty,filter_true,Bool.false_eq_true,iff_false] at H'
    exact H.trans H'.symm
  have hp : density C (· ∈ E) = ρ := by
    have H := complement_accepted_missing_eq b hm Z₀ D k l
    have hEmpty (X : RowPair b.m b.N) : PartDisjoint Z₀ X := by simp [PartDisjoint,Z₀]
    simp only [hEmpty,filter_true] at H
    change density C (· ∉ E) = density T (· ∉ A) at H
    rw [partition_density_complement C hCne (· ∈ E),
      partition_density_complement T hT₀ (· ∈ A)] at H
    have H' : density T (· ∈ A) = ρ := accepted_rank_pair_density b hm D k l hkl
    linarith only [H,H']
  have htrim := shifted_avoid_least_outside b hm Z₀ D hD k l Y hmin hlU
  change density C (· ∈ E) ≤ density Q (· ∈ E) at htrim
  rw [partition_density_complement S hS₀ (· ∈ G),
    partition_density_complement Q hQne (· ∈ E)] at hEnt
  have hp' : ρ ≤ density S (· ∈ G) := by linarith only [hp,htrim,hEnt]
  have hG' : density S (· ∈ G) = (G.card : ℝ)/S.card := by
    have he : S.filter (· ∈ G) = G := by
      rw [filter_mem_eq_inter, inter_eq_right.mpr (show G ⊆ S from filter_subset _ _)]
    unfold density
    rw [he]
  rw [hG'] at hp'
  have hpG := hρ.trans_le hp'
  exact ⟨card_pos.mp (by
    by_contra! hz
    have hz' : G.card = 0 := by omega
    simp [hz'] at hpG), neg_le_neg (Real.log_le_log hρ hp')⟩

end WindowRanks
