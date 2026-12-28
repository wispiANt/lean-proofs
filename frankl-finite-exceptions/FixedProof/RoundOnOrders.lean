module

public import FixedProof.ExchangeSlack
public import FixedProof.PartnerTransport

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

set_option maxHeartbeats 800000 in
/-- Apply the log-free rounding result to the very same terminal-row
slack bounded by Proposition 60. The central and tail inputs are
stated on the order model used by the composition package. -/
theorem integral_of_central_slack_on_orders {α : Type*} [DecidableEq α]
    {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {U V : Finset α} {L : ℕ} {K E R : ℤ} {h D p : ℝ}
      {f : ℤ → Finset α → Finset α → Prop}
      {c : Fin U.card → ℝ} {d : Fin V.card → ℝ}
      (s : Finset α → Finset α → ℝ) {a b : ℝ},
      let B := (r - 1) * L
      let test := transportedOrderTest U V f
      let T := fun w w' => co (U := U) (V := V) f K E B L w w'
      let X := fun w w' => w.im (pI U K (T w w'))
      let Y := fun w w' => w'.im (pO V E (T w w'))
      Exchange.Geometry r U.card V.card L K E h →
      Room 1 U.card V.card B L K E 0 p R → Nest V B L f →
      1 ≤ D → (∑ x, c x) = 0 → (∑ y, d y) = 0 →
      (∑ x, (c x) ^ 2) + (∑ y, (d y) ^ 2) ≤ D ^ 2 →
      E2 U V (fun w w' => |(T w w' : ℝ)| ^ 12) ≤ D ^ 12 →
      h ≤ δ → D ≤ δ * √(U.card : ℝ) → (L : ℝ) ≤ δ * U.card →
      Exchange.avg (fun w => ((Exchange.cutoff B L K E test w : ℝ) -
        Exchange.score c d (Exchange.inside K 0 w) (Exchange.outside E 0 w)) ^ 2) ≤ δ * D ^ 2 →
      E2 U V (fun w w' => by classical
        exact if |s (X w w') (Y w w')| ≤ 1 then
          |(T w w' : ℝ) - FF r U V f K E B L (X w w') (Y w w')| else 0) ≤ a →
      E2 U V (fun w w' => (s (X w w') (Y w w')) ^ 2) ≤ b →
      a + b ≤ δ →
      (∑ x, Exchange.distSq (c x)) + (∑ y, Exchange.distSq (d y)) ≤ ε * D ^ 2 := by
  obtain ⟨δ, δ0, round⟩ := Exchange.integral_of_central_slack hr hε
  refine ⟨δ, δ0, ?_⟩
  intro U V L K E R h D p f c d s a b B test T X Y
    geom room nested D1 ci coe norm moment hh hD hL approx central tail budget
  let y := fun w : Exchange.Orders U.card V.card =>
    let j := Exchange.cutoff B L K E test w
    s ((Exchange.inside K j w).map (orderLabelEmbedding U))
      ((Exchange.outside E j w).map (orderLabelEmbedding V))
  have hm := terminal_partner_average_transport r room f
    (fun j _ _ _ => |(j : ℝ)| ^ (12 : ℕ))
  have hc := terminal_partner_average_transport r room f
    (fun j X Y F => by classical exact if |s X Y| ≤ 1 then |(j : ℝ) - F| else 0)
  have ht := terminal_partner_average_transport r room f
    (fun _ X Y _ => (s X Y) ^ 2)
  refine round (f := test) (c := c) (d := d) (y := y) geom
    (transported_order_test_nested nested) D1 ci coe norm ?_ hh hD hL approx ?_ ?_ budget
  · exact hm.trans_le moment
  · exact hc.trans_le central
  · exact ht.trans_le tail

end Last
