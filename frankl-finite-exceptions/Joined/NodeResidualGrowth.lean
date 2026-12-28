module

public import Joined.NodeEventualGrowth

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open Filter Topology in
theorem node_residual_growth {ι : Type*} (f : Filter ι) (P : ι → ℝ) (hp : Tendsto P f atTop)
    (q Y C δ ε η k₀ : ℝ) (hq : 1 ≤ q) (hy : 2 ≤ Y) (hc : 0 < C)
    (hd : 0 < δ) (hd' : δ ≤ 1/20) (he : 0 < ε) (he' : ε ≤ δ/(100*q)) (hη : 0 < η) :
    ∀ᶠ i in f, let L := (↑⌊P i^(11/10:ℝ)⌋₊:ℝ)
      let H := 10*q*L
      64*Y ≤ P i ∧ 8000 ≤ P i^2 ∧ 40 ≤ δ*P i ∧ 12 ≤ (δ/40)^3*P i ∧
      2*C+1 ≤ δ*P i/(20*q) ∧ 2*C ≤ ε*P i/2 ∧ ε*P i+C ≤ δ*P i/10 ∧
      δ*P i+C ≤ L/2 ∧ 128*Y*H ≤ P i^2 ∧ (2+H+L)/P i^2 ≤ η ∧
      ∀ g : ℝ, P i^2 ≤ Y*g → 96 ≤ g ∧ k₀+L ≤ g := by
  have hq' : 0 < q := by linarith
  have hy' : 0 < Y := by linarith
  have h₁ (x y : ℝ) (h : 0 < y) : ∀ᶠ i in f, x ≤ y*P i := by
    filter_upwards [hp.eventually (eventually_ge_atTop (x/y))] with i hi
    exact (div_le_iff₀' h).mp hi
  have h₂ (x : ℝ) : ∀ᶠ i in f, x*P i^(11/10:ℝ) ≤ P i^2 := by
    filter_upwards [(node_eventual_growth f P hp (11/10) 2 x (by norm_num)).1] with i hi
    simpa using hi
  have hε : ε ≤ δ/100 := he'.trans (by gcongr;linarith)
  filter_upwards [hp.eventually (eventually_ge_atTop (64*Y)),hp.eventually (eventually_ge_atTop 8000),
    hp.eventually (eventually_ge_atTop k₀),h₁ 40 δ hd,h₁ 12 ((δ/40)^3) (by positivity),
    h₁ ((2*C+1)*(20*q)) δ hd,h₁ (4*C) ε he,h₁ (100*C) δ hd,
    h₂ (128*Y*(10*q)),h₂ ((3+10*q)/η),h₂ (2*Y)] with i hpY hp₀ hk hd₀ hd₁ ht hC hC' hH hR hg
  intro L H
  have hp' : 0 < P i := by linarith
  have hL : L ≤ P i^(11/10:ℝ) := Nat.floor_le (by positivity)
  have hP : P i ≤ P i^(11/10:ℝ) := Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  have hL' : P i^(11/10:ℝ) < L+1 := Nat.lt_floor_add_one _
  have hh : 10*q*L ≤ 10*q*P i^(11/10:ℝ) := by gcongr
  refine ⟨hpY,by nlinarith,hd₀,hd₁,(le_div_iff₀ (by positivity)).mpr ht,by linarith,?_,?_,?_,?_,?_⟩
  · linarith only [hd₀,hC',mul_le_mul_of_nonneg_right hε hp'.le]
  · linarith only [hP,hL',hC',hp₀,mul_le_mul_of_nonneg_right hd' hp'.le]
  · unfold H; linarith only [hH,mul_le_mul_of_nonneg_left hh (show 0 ≤ Y by positivity)]
  · rw [div_le_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,div_le_iff₀ hη] at hR
    unfold H;linarith only [hR,hh,hL,hp₀,hP]
  · intro g h
    have h' : 2*P i^(11/10:ℝ) ≤ g := by
      apply le_of_mul_le_mul_left _ hy'
      linarith only [hg,h]
    constructor <;> linarith

end Window.Pairs
