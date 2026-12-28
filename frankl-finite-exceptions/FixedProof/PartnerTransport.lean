module

public import FixedProof.PartnerAverage
public import FixedProof.Exchange.Model

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

noncomputable def orderLabelEmbedding {α : Type*} (U : Finset α) :
    Fin U.card ↪ α := U.equivFin.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

noncomputable def labelOrderEquiv {α : Type*} (U : Finset α) :
    Equiv.Perm (Fin U.card) ≃ Od U where
  toFun w := w.trans U.equivFin.symm
  invFun w := w.trans U.equivFin
  left_inv w := by ext i; simp
  right_inv w := by ext i; simp

/-- A prefix of the indexed order maps to the same prefix of its
order of labels. -/
theorem prefix_transport {α : Type*} [DecidableEq α] (U : Finset α)
    (w : Equiv.Perm (Fin U.card)) (l : ℤ) :
    (Exchange.orderPrefix w l).map (orderLabelEmbedding U) = (labelOrderEquiv U w).im (iv U.card 0 l) := by
  unfold Exchange.orderPrefix Od.im
  rw [map_eq_image, image_image]
  have hp : (univ.filter (fun x : Fin U.card => (x.val : ℤ) < l)) = iv U.card 0 l := by
    ext i
    simp only [iv, mem_filter, mem_univ, true_and, Nat.cast_nonneg, true_and]
  rw [hp]
  rfl

noncomputable def transportedOrderTest {α : Type*} [DecidableEq α]
    (U V : Finset α) (f : ℤ → Finset α → Finset α → Prop) : Exchange.Test U.card V.card :=
  fun l X Y => f l (X.map (orderLabelEmbedding U)) (Y.map (orderLabelEmbedding V))

/-- Nesting is preserved by relabelling the two ordered sides. -/
theorem transported_order_test_nested {α : Type*} [DecidableEq α]
    {U V : Finset α} {B L : ℕ} {f : ℤ → Finset α → Finset α → Prop}
    (h : Nest V B L f) : Exchange.Nested B L (transportedOrderTest U V f) := by
  intro j _ _ X Y x y hx hy accept
  unfold transportedOrderTest at accept ⊢
  rw [map_erase, map_insert]
  refine h.step j _ _ _ _ (mem_map.mpr ⟨x, hx, rfl⟩) ?_ ?_ accept
  · exact (V.equivFin.symm y).2
  · simpa using hy

theorem cutoff_order_transport {α : Type*} [DecidableEq α] (U V : Finset α)
    (B L : ℕ) (K E : ℤ) (f : ℤ → Finset α → Finset α → Prop)
    (w : Exchange.Orders U.card V.card) :
    Exchange.cutoff B L K E (transportedOrderTest U V f) w =
      co f K E B L (labelOrderEquiv U w.1) (labelOrderEquiv V w.2) := by
  unfold Exchange.cutoff co cut transportedOrderTest Exchange.inside Exchange.outside pI pO
  simp_rw [prefix_transport]

set_option maxHeartbeats 800000 in
/-- The clipped slack in the order model is precisely the slack in the
log-free integrality theorem after transport of the two side labels. -/
theorem partner_order_transport {α : Type*} [DecidableEq α] {U V : Finset α}
    (X : Finset (Fin U.card)) (Y : Finset (Fin V.card))
    {B L : ℕ} {K E R j : ℤ} {p : ℝ} (r : ℕ)
    (room : Room 1 U.card V.card B L K E 0 p R)
    (hj : |j| ≤ B) (cX : (X.card : ℤ) = K + j) (cY : (Y.card : ℤ) = E - j)
    (f : ℤ → Finset α → Finset α → Prop) :
    Exchange.partner r B L K E (transportedOrderTest U V f) X Y =
      FF r U V f K E B L (X.map (orderLabelEmbedding U)) (Y.map (orderLabelEmbedding V)) := by
  let X' := X.map (orderLabelEmbedding U)
  let Y' := Y.map (orderLabelEmbedding V)
  have sub {S : Finset α} (A : Finset (Fin S.card)) : A.map (orderLabelEmbedding S) ⊆ S := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := mem_map.mp hz
    exact (S.equivFin.symm i).2
  have hFF := partner_mean_of_disjoint_orders (sub X) (sub Y) room hj
    (by simpa only [card_map] using cX) (by simpa only [card_map] using cY) (r := r) f
  rw [← hFF, Exchange.partner]
  congr 1
  let I := (univ : Finset (Od U)).filter fun w => Disjoint X' (w.im (pI U K L))
  let O := (univ : Finset (Od V)).filter fun w => Disjoint Y' (w.im (pO V E (-B)))
  change _ = 𝔼 w ∈ I, 𝔼 w' ∈ O, (co f K E B L w w' : ℝ)
  rw [← expect_product']
  refine expect_equiv (Equiv.prodCongr (labelOrderEquiv U) (labelOrderEquiv V)) ?_ ?_
  · intro w
    simp only [mem_filter, mem_univ, true_and, mem_product, I, O, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
    unfold X' Y' pI pO Exchange.inside Exchange.outside
    rw [← prefix_transport, ← prefix_transport, disjoint_map, disjoint_map]
  · intro w _
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
    exact_mod_cast (cutoff_order_transport U V B L K E f w)

/-- Transport any function of a terminal row, its cutoff and its partner
mean to the exact sample space used by the log-free Lemma 45. -/
theorem terminal_partner_average_transport {α : Type*} [DecidableEq α]
    {U V : Finset α} (r : ℕ) {B L : ℕ} {K E R : ℤ} {p : ℝ}
    (room : Room 1 U.card V.card B L K E 0 p R)
    (f : ℤ → Finset α → Finset α → Prop)
    (G : ℤ → Finset α → Finset α → ℝ → ℝ) :
    Exchange.avg (fun w =>
      let T := Exchange.cutoff B L K E (transportedOrderTest U V f) w
      let X := Exchange.inside K T w
      let Y := Exchange.outside E T w
      G T (X.map (orderLabelEmbedding U)) (Y.map (orderLabelEmbedding V))
        (Exchange.partner r B L K E (transportedOrderTest U V f) X Y)) =
      E2 U V (fun w w' =>
        let T := co f K E B L w w'
        let X := w.im (pI U K T)
        let Y := w'.im (pO V E T)
        G T X Y (FF r U V f K E B L X Y)) := by
  unfold Exchange.avg E2
  rw [← expect_product']
  apply expect_equiv (Equiv.prodCongr (labelOrderEquiv U) (labelOrderEquiv V))
  · simp
  · intro w _
    let T := Exchange.cutoff B L K E (transportedOrderTest U V f) w
    have hi : -(B : ℤ) ≤ T := cut_ge _ _ _
    have hs : T ≤ L := cut_le _ (by omega)
    have hb : |T| ≤ (B : ℤ) := abs_le.mpr ⟨hi, hs.trans room.hLB⟩
    obtain ⟨ki, ko, _, _, hiFit, hoFit, -⟩ := room.one (j := T) (l := T) (by omega) (by omega)
    have hX : ((Exchange.inside K T w).card : ℤ) = K + T := by
      unfold Exchange.inside
      rw [← card_map (f := orderLabelEmbedding U), prefix_transport, Od.card_im,
        card_iv le_rfl ki (by omega), sub_zero]
    have hY : ((Exchange.outside E T w).card : ℤ) = E - T := by
      unfold Exchange.outside
      rw [← card_map (f := orderLabelEmbedding V), prefix_transport, Od.card_im,
        card_iv le_rfl ko (by omega), sub_zero]
    dsimp only
    rw [partner_order_transport _ _ r room hb hX hY f,
      cutoff_order_transport U V B L K E f w]
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Exchange.inside, Exchange.outside,
      prefix_transport, pI, pO]
    dsimp only [T]
    rw [cutoff_order_transport U V B L K E f w]

end Last
