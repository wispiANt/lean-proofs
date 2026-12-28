module

public import FixedProof.OrderRestriction
public import FixedProof.Scores.L39C

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

private theorem exists_disjoint_order_prefix {α : Type*} [DecidableEq α]
    {U X : Finset α} (P : Finset (Fin U.card))
    (hP : P.card ≤ (U \ X).card) : ∃ w : Od U, Disjoint X (w.im P) := by
  let w₀ : Od U := U.equivFin.symm
  obtain ⟨Y, hY, hn⟩ := exists_subset_card_eq hP
  have sub := hY.trans (sdiff_subset : U \ X ⊆ U)
  obtain ⟨e, moves⟩ := exists_perm_pair (U := U) (X := w₀.im P) (Y := w₀.im P)
    (X' := Y) (Y' := Y) (w₀.im_sub _) (w₀.im_sub _) sub sub
    (by rw [w₀.card_im, hn]) (by rw [w₀.card_im, hn])
    (by rw [inter_self, inter_self, w₀.card_im, hn])
  refine ⟨w₀.trans e, ?_⟩
  rw [im_trans w₀ e sub (fun x => (moves x).1)]
  exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hY hy)).2 hx

set_option maxHeartbeats 800000 in
/-- Proposition 60's partner field equals the conditional mean given
disjoint prefixes through the full clip. The room hypothesis ensures
that all ranks fit on the complements of the terminal row. -/
theorem partner_mean_of_disjoint_orders {α : Type*} [DecidableEq α]
    {U V X Y : Finset α} (hX : X ⊆ U) (hY : Y ⊆ V)
    {B L K E R j : ℤ} {p : ℝ} {r : ℕ}
    (room : Room 1 U.card V.card B L K E 0 p R)
    (hj : |j| ≤ B) (cX : (X.card : ℤ) = K + j) (cY : (Y.card : ℤ) = E - j)
    (f : ℤ → Finset α → Finset α → Prop) :
    -((r : ℝ) - 1) *
      (𝔼 w ∈ (univ : Finset (Od U)).filter (fun w => Disjoint X (w.im (pI U K L))),
        𝔼 w' ∈ (univ : Finset (Od V)).filter (fun w' => Disjoint Y (w'.im (pO V E (-B)))),
          (co f K E B L w w' : ℝ)) = FF r U V f K E B L X Y := by
  have totalI := card_compl_row hX cX
  have totalO := card_compl_row hY cY
  have hB : 0 ≤ B := room.hB
  have hL : 0 ≤ L := room.hL
  have hLB : L ≤ B := room.hLB
  have fits (l : ℤ) (hl : |l| ≤ B) :
      (pI (U \ X) K l).card = (pI U K l).card ∧
      (pO (V \ Y) E l).card = (pO V E l).card ∧
      (pI U K l).card ≤ (U \ X).card ∧ (pO V E l).card ≤ (V \ Y).card := by
    obtain ⟨hj₁, hj₂, hl₁, hl₂, hi, ho, -⟩ := room.one (j := j) (l := l) (by omega) (by omega)
    have i : K + l ≤ (U \ X).card := by rw [totalI]; omega
    have o : E - l ≤ (V \ Y).card := by rw [totalO]; omega
    have i' : (U \ X).card ≤ U.card := card_le_card sdiff_subset
    have o' : (V \ Y).card ≤ V.card := card_le_card sdiff_subset
    have pi : ((pI U K l).card : ℤ) = K + l := by
      unfold pI
      rw [card_iv le_rfl hl₁ (by omega), sub_zero]
    have po : ((pO V E l).card : ℤ) = E - l := by
      unfold pO
      rw [card_iv le_rfl hl₂ (by omega), sub_zero]
    have pc : ((pI (U \ X) K l).card : ℤ) = K + l := by
      unfold pI
      rw [card_iv le_rfl hl₁ i, sub_zero]
    have pd : ((pO (V \ Y) E l).card : ℤ) = E - l := by
      unfold pO
      rw [card_iv le_rfl hl₂ o, sub_zero]
    omega
  obtain ⟨w, hw⟩ := exists_disjoint_order_prefix (X := X) (pI U K L) (fits L (by rw [abs_of_nonneg hL]; exact hLB)).2.2.1
  obtain ⟨w', hw'⟩ := exists_disjoint_order_prefix (X := Y) (pO V E (-B))
    (fits (-B) (by rw [abs_neg, abs_of_nonneg hB])).2.2.2
  have rank (l : ℤ) (hl : l ∈ Ioc (-B) L) : |l| ≤ B := by
    have := mem_Ioc.mp hl
    exact abs_le.mpr ⟨by omega, by omega⟩
  rw [expect_cut_of_disjoint_prefix hX hY B L K E f w hw w' hw'
      (fun l hl => (fits l (rank l hl)).1) (fun l hl => (fits l (rank l hl)).2.1), FF]
  ring

end Last
