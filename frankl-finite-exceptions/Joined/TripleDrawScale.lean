module

public import Joined.TripleDrawEstimate
public import Joined.TripleGaussianSamples

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_draw_scale {α β : Type*} (M : Finset α) (N : Finset β) (c : α → ℝ) (d : β → ℝ)
    (D E k l : ℕ) (t u P m y ρ a b B T e τ : ℝ)
    (h₁ : TripleDrawSize M.card D k t P m y ρ) (h₂ : TripleDrawSize N.card E l u P m y ρ)
    (hm : 0 ≤ m) (hm' : m ≤ 2) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hr : 1/P ≤ ρ) (ha : |a| ≤ 2) (hb : a*y = b) (hB : 1 ≤ B)
    (hT : 24*B ≤ T) (he : (1+T)/P ≤ e) (he' : 120*B*ρ ≤ e) (hτ : 0 ≤ τ) :
    let W := t/M.card * (∑ x ∈ M, c x^2)/P^2 + u/N.card * (∑ x ∈ N, d x^2)/P^2
    W ≤ B → m*(1-y)*a^2*W = τ^2 → TripleSampleScale M N c d D E k l a b P T e τ := by
  intro W hw ht
  let X := t/M.card * (∑ x ∈ M, c x^2)/P^2
  let Y := u/N.card * (∑ x ∈ N, d x^2)/P^2
  have hP : 2 ≤ P := by simpa using h₁.2.2.1
  have hpt := h₁.2.2.2.1
  have hpu := h₂.2.2.2.1
  have hp : 0 < P := by linarith
  have ht' : 0 < t := by linarith
  have hu' : 0 < u := by linarith
  have hx : 0 ≤ X := by unfold X; positivity
  have hy₀ : 0 ≤ Y := by unfold Y; positivity
  change X+Y ≤ B at hw
  have hc := triple_draw_estimate M c D k t P m y ρ a B h₁ hm hm' hy hy' hr ha hB
    (show X ≤ B by linarith)
  have hd := triple_draw_estimate N d E l u P m y ρ a B h₂ hm hm' hy hy' hr ha hB
    (show Y ≤ B by linarith)
  have hD := hpt.trans h₁.2.2.2.2.1
  have hE := hpu.trans h₂.2.2.2.2.1
  have hr' : 0 ≤ ρ := le_trans (by positivity) hr
  have hbb : 512*B*ρ^2 ≤ 24*e^2 := by
    have hB' : 0 < B := by linarith
    have hw' : (120*B*ρ)^2 ≤ e^2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right (show B ≤ B^2 by nlinarith) (sq_nonneg ρ),
      show 0 ≤ B*ρ^2 by positivity]
  simp only [TripleSampleScale,Nat.cast_ofNat]
  rw [← hb]
  refine ⟨h₁.1,h₂.1,by exact_mod_cast hP.trans hD,by exact_mod_cast hP.trans hE,
    h₁.2.1,h₂.2.1,ha,by linarith,hD,hE,he,hc.1.trans hT,hd.1.trans hT,
    hc.2.2.trans hbb,hd.2.2.trans hbb,hτ,?_⟩
  rw [← ht,show W = X+Y by rfl,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hc.2.1 hd.2.1).trans (by linarith))

end Window.Pairs
