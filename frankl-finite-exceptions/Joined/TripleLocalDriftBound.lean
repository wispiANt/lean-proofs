module

public import Joined.TrialContrastLine
public import Joined.TrialExchangeScore
public import Joined.TripleProductLine
public import Joined.TripleSignedExchange

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_local_drift_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X Y : Finset α) (U V : Finset β) (hX : X.Nonempty) (hV : V.Nonempty)
    (hxy : Disjoint X Y) (huv : Disjoint U V)
    (c : α → ℝ) (d : β → ℝ) (L : ℝ)
    (hc : ∀ x, |c x| ≤ L) (hd : ∀ y, |d y| ≤ L)
    (P : ℝ) (hP : 1 ≤ P) (p h : ℝ≥0) (C : ℝ) (hC : 0 ≤ C) (u v : ℝ × ℝ) :
    let M := C*(1+2*(((u.1-v.1)/2)^2*(p:ℝ)+((u.2-v.2)/2)^2*(h:ℝ)))
    let W := tripleProductWeight p h C u v
    |trialLocalDrift (fun X Y U V => W (trialPartScore c d P X U) (trialPartScore c d P Y V)) X Y U V| ≤
      M * (4*L/P)^2 + (M * (2/P)) * |(𝔼 x ∈ X, c x) - (𝔼 y ∈ V, d y)| := by
  intro M W
  have hp : 0 < P := by linarith
  let a := trialPartScore c d P X U
  let b := trialPartScore c d P Y V
  let w := a+b
  let f (r : ℝ) := W ((w+r)/2) ((w-r)/2)
  obtain ⟨h₁,h₂,h₃⟩ := triple_product_line p h C hC u v w
  have hM : 0 ≤ M := (abs_nonneg _).trans (h₂ 0)
  let total := 2*((∑ x ∈ X, c x) - ∑ y ∈ V, d y) - P*(a-b)
  let t (R : Finset α) (T : Finset β) :=
    (2*((∑ x ∈ R, c x) - ∑ y ∈ T, d y)-total)/P
  have he : t X V = a-b := by
    unfold t total
    field_simp
    ring
  have hstep := trial_exchange_contrast_drift X V hX hV c d P L total hp
    (fun x _ => hc x) (fun y _ => hd y) f (deriv f) M.toNNReal h₁ h₃
  have heq : trialLocalDrift (fun X Y U V => W (trialPartScore c d P X U) (trialPartScore c d P Y V)) X Y U V =
      -(𝔼 x ∈ X, 𝔼 y ∈ V, (f (t (X.erase x) (V.erase y)) - f (t X V))) := by
    rw [← expect_neg_distrib]
    unfold trialLocalDrift
    simp only [← expect_eq_sum_div_card]
    refine expect_congr rfl fun x hx => ?_
    rw [← expect_neg_distrib]
    refine expect_congr rfl fun y hy => ?_
    have hx' : x ∉ Y := disjoint_left.mp hxy hx
    have hy' : y ∉ U := disjoint_left.mp huv.symm hy
    have ht : t (X.erase x) (V.erase y) = (a + (d y-c x)/P) - (b + (c x-d y)/P) := by
      rw [show (a + (d y-c x)/P) - (b + (c x-d y)/P) = (a-b) + 2*(d y-c x)/P by ring,← he]
      unfold t
      rw [show (∑ u ∈ X.erase x, c u) = (∑ u ∈ X, c u)-c x by
        linarith only [sum_erase_add X c hx],
        show (∑ u ∈ V.erase y, d u) = (∑ u ∈ V, d u)-d y by
        linarith only [sum_erase_add V d hy]]
      ring
    have hb : trialPartScore c d P (insert x Y) (V.erase y) = b + (c x-d y)/P := by
      unfold b trialPartScore
      rw [sum_insert hx',show (∑ u ∈ V.erase y, d u) = (∑ u ∈ V, d u)-d y by
        linarith only [sum_erase_add V d hy]]
      ring
    rw [neg_sub,ht,he]
    simp only [trial_shift_at_boundary c d P X U x y hx hy',hb]
    unfold f w a
    congr 2 <;> ring
  rw [heq,abs_neg]
  refine hstep.trans ?_
  rw [Real.coe_toNNReal _ hM,add_comm,abs_sub_comm (𝔼 y ∈ V, d y),mul_assoc M (2/P)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (h₂ _) (by positivity))

end Window.Pairs
