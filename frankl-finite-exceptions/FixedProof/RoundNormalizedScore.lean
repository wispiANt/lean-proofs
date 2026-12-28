module

public import FixedProof.RoundOnOrders
public import FixedProof.ExchangeGeometry
public import FixedProof.CutoffOrderMoments

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

private theorem orderLabelEmbedding_univ {α : Type*} [DecidableEq α] (U : Finset α) :
    univ.map (orderLabelEmbedding U) = U := by
  ext x
  constructor
  · rintro hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (U.equivFin.symm i).2
  · intro hx
    refine mem_map.mpr ⟨U.equivFin ⟨x, hx⟩, mem_univ _, ?_⟩
    simp [orderLabelEmbedding]

private theorem sum_order_labels {α : Type*} [DecidableEq α] (U : Finset α) (g : α → ℝ) :
    (∑ i : Fin U.card, g (orderLabelEmbedding U i)) = ∑ x ∈ U, g x := by
  calc
    _ = ∑ x ∈ (univ : Finset (Fin U.card)).map (orderLabelEmbedding U), g x := by rw [sum_map]
    _ = _ := congrArg (fun I : Finset α => ∑ x ∈ I, g x) (orderLabelEmbedding_univ U)

private theorem score_order_parts {n m : ℕ} (c : Fin n → ℝ)
    (w : Exchange.Orders (IU n m).card (OV n m).card) (K E : ℤ) :
    Exchange.score (c ∘ orderLabelEmbedding (IU n m)) (c ∘ orderLabelEmbedding (OV n m))
      (Exchange.inside K 0 w) (Exchange.outside E 0 w) =
        lin c (((labelOrderEquiv (IU n m) w.1).im (pI (IU n m) K 0)) ∪
          ((labelOrderEquiv (OV n m) w.2).im (pO (OV n m) E 0))) := by
  calc
    _ = lin c ((Exchange.inside K 0 w).map (orderLabelEmbedding (IU n m))) +
          lin c ((Exchange.outside E 0 w).map (orderLabelEmbedding (OV n m))) := by
        simp only [Exchange.score, lin, sum_map, Function.comp_apply]
    _ = _ := by
      unfold Exchange.inside Exchange.outside pI pO
      rw [prefix_transport, prefix_transport]
      exact (sum_union (disjoint_of_subset_left (Od.im_sub _ _)
        (disjoint_of_subset_right (Od.im_sub _ _) disjoint_compl_right))).symm

set_option maxHeartbeats 1000000 in
/-- Convert the approximation on the original labelled chain to the
central score approximation in the indexed exchange model. -/
theorem score_clip_exchange_approx {r n m t u d K L : ℕ}
    {h η : ℝ} {F : Finset (Finset (Fin n))}
    (cut : Cut r n t u d m K h η F) (frame : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L) (c : Fin n → ℝ) :
    let I := IU n m
    let O := OV n m
    let B := (r - 1) * L
    let E := (d : ℤ) - K
    Exchange.avg (fun w => ((Exchange.cutoff B L K E (transportedOrderTest I O f.onOrders) w : ℝ) -
      Exchange.score (c ∘ orderLabelEmbedding I) (c ∘ orderLabelEmbedding O)
        (Exchange.inside K 0 w) (Exchange.outside E 0 w)) ^ 2) =
      avg n m (fun σ => ((f.cut σ : ℝ) - lin c (chain m d σ K)) ^ 2) := by
  intro I O B E
  let test := fun (w : Od I) (w' : Od O) =>
    ((co f.onOrders K E B L w w' : ℝ) - lin c (w.im (pI I K 0) ∪ w'.im (pO O E 0))) ^ 2
  have e : Exchange.avg (fun w => ((Exchange.cutoff B L K E (transportedOrderTest I O f.onOrders) w : ℝ) -
      Exchange.score (c ∘ orderLabelEmbedding I) (c ∘ orderLabelEmbedding O)
        (Exchange.inside K 0 w) (Exchange.outside E 0 w)) ^ 2) = E2 I O test := by
    unfold Exchange.avg E2
    rw [← expect_product']
    refine Fintype.expect_equiv (Equiv.prodCongr (labelOrderEquiv I) (labelOrderEquiv O)) _ _ ?_
    intro w
    rw [cutoff_order_transport, score_order_parts]
    rfl
  refine e.trans (avg_E2 cut.mn _ test (fun σ => ?_)).symm
  have part := chain_parts (K := K) (d := d) cut.mn σ (l := 0) (by positivity) (by
    simpa only [add_zero] using (show (K : ℤ) ≤ d by exact_mod_cast cut.hKd))
  rw [show rank K 0 = K by simp [rank]] at part
  rw [part, f.cut_eq_orders frame cut.mn σ]

set_option maxHeartbeats 1200000 in
/-- The log-free rounding conclusion for the normalized score on the
original labels, with the central absolute slack and its terminal-score
tail supplied on the composition order space. -/
theorem rounding_of_normalized_order_slack {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧
    ∀ {n m t u d K L : ℕ} {h η D p : ℝ} {R : ℤ} {F : Finset (Finset (Fin n))}
      (cut : Cut r n t u d m K h η F) (frame : Frame r n t u d m K L)
      (f : Test n m d K ((r - 1) * L) L) {c : Fin n → ℝ}
      (hc : Centred m c) (D1 : 1 ≤ D) (norm : normSq c ≤ D ^ 2)
      (quality : 5 * (r : ℝ) ^ 2 * η ≤ 1) (extra : 12 * r ^ 3 * L ≤ m)
      (hh : h ≤ ζ) (hD : D ≤ ζ * √(m : ℝ)) (hL : (L : ℝ) ≤ ζ * m)
      (approx : avg n m (fun σ => ((f.cut σ : ℝ) - lin c (chain m d σ K)) ^ 2) ≤ ζ * D ^ 2),
      let I := IU n m
      let O := OV n m
      let B := (r - 1) * L
      let E := (d : ℤ) - K
      let T := fun w v => co (U := I) (V := O) f.onOrders K E B L w v
      let X := fun w v => XT (U := I) (V := O) f.onOrders K E B L w v
      let Y := fun w v => YT (U := I) (V := O) f.onOrders K E B L w v
      let score := fun H R => lin c (H ∪ R) / √(m : ℝ)
      Room 1 I.card O.card B L K E 0 p R →
      E2 I O (fun w v => |(T w v : ℝ)| ^ 12) ≤ D ^ 12 →
      ∀ {a b : ℝ}, a + b ≤ ζ →
      E2 I O (fun w v => if |score (X w v) (Y w v)| ≤ 1 then
        |(T w v : ℝ) - FF r I O f.onOrders K E B L (X w v) (Y w v)| else 0) ≤ a →
      E2 I O (fun w v => (score (X w v) (Y w v)) ^ 2) ≤ b →
      (∑ x, (c x - round (c x)) ^ 2) ≤ ε * D ^ 2 := by
  obtain ⟨ζ', ζ'0, core⟩ := Exchange.integral_of_central_slack hr ε0
  refine ⟨ζ', ζ'0, ?_⟩
  intro n m t u d K L h η D p R F cut frame f c hc D1 norm quality extra hh hD hL approx
    I O B E T X Y score room moment a b budget central tail
  have hI : I.card = m := card_IU cut.mn
  have hO : O.card = n - m := card_OV cut.mn
  have geom := cut.exchange_geometry quality frame.hL extra
  have cg : Exchange.Geometry r I.card O.card L K E h := by
    change Exchange.Geometry r I.card O.card L K ((d : ℤ) - K) h
    rw [hI, hO]
    exact geom
  let ci := c ∘ orderLabelEmbedding I
  let coe := c ∘ orderLabelEmbedding O
  have ci0 : ∑ x, ci x = 0 := (sum_order_labels I c).trans hc.1
  have co0 : ∑ x, coe x = 0 := (sum_order_labels O c).trans hc.2
  have cn : (∑ x, ci x ^ 2) + (∑ y, coe y ^ 2) ≤ D ^ 2 := by
    exact ((congrArg₂ (· + ·) (sum_order_labels I (fun x => c x ^ 2)) (sum_order_labels O (fun x => c x ^ 2))).trans
      (sum_add_sum_compl I (fun x => c x ^ 2))).le.trans norm
  have ca := score_clip_exchange_approx cut frame f c
  let y := fun w : Exchange.Orders I.card O.card =>
    let j := Exchange.cutoff B L K E (transportedOrderTest I O f.onOrders) w
    score ((Exchange.inside K j w).map (orderLabelEmbedding I))
      ((Exchange.outside E j w).map (orderLabelEmbedding O))
  have hm := terminal_partner_average_transport r room f.onOrders (fun j _ _ _ => |(j : ℝ)| ^ (12 : ℕ))
  have hcentral := terminal_partner_average_transport r room f.onOrders
    (fun j H R p => if |score H R| ≤ 1 then |(j : ℝ) - p| else 0)
  have htail := terminal_partner_average_transport r room f.onOrders (fun _ H R _ => (score H R) ^ 2)
  have s := core (f := transportedOrderTest I O f.onOrders) (c := ci) (d := coe) (y := y) cg
    (transported_order_test_nested f.onOrders_nest) D1 ci0 co0 cn (hm.trans_le moment)
    hh (by rw [hI]; exact hD) (by rw [hI]; exact hL) (ca.trans_le approx)
    (hcentral.trans_le central) (htail.trans_le tail) budget
  change (∑ x, Exchange.distSq (ci x)) + (∑ y, Exchange.distSq (coe y)) ≤ _ at s
  have eq := (congrArg₂ (· + ·) (sum_order_labels I (fun x => Exchange.distSq (c x)))
    (sum_order_labels O (fun x => Exchange.distSq (c x)))).trans
    (sum_add_sum_compl I (fun x => Exchange.distSq (c x)))
  dsimp only [ci, coe, Function.comp_apply] at s
  rw [eq] at s
  exact s

end Last
