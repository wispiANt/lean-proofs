module

public import Joined.TripleGaussianTest
public import Joined.TripleProductLine
public import Joined.TripleTwoSamples

@[expose] public section

open MeasureTheory
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def TripleSampleScale {α β : Type*} (M : Finset α) (T : Finset β)
    (c : α → ℝ) (d : β → ℝ) (D E k l : ℕ) (a b P B e τ : ℝ) : Prop :=
  k ≤ D ∧ l ≤ E ∧ 2 ≤ D ∧ 2 ≤ E ∧ D ≤ M.card ∧ E ≤ T.card ∧
  |a| ≤ (↑(2:ℕ) : ℝ) ∧ 1 ≤ P ∧ P ≤ D ∧ P ≤ E ∧ (1+B)/P ≤ e ∧
  tripleNominal M D k c a P ≤ B ∧ tripleNominal T E l d a P ≤ B ∧
  tripleBiasCost M D k c a b P ≤ (↑(24:ℕ) : ℝ)*e^2 ∧ tripleBiasCost T E l d a b P ≤ (↑(24:ℕ) : ℝ)*e^2 ∧
  0 ≤ τ ∧ |tripleNominal M D k c a P + tripleNominal T E l d a P - τ^2| ≤ e

theorem triple_gaussian_samples (L B N : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
    (M : Finset α) (T : Finset β) (c : α → ℝ) (d : β → ℝ)
    (hc : ∑ x ∈ M, c x = 0) (hd : ∑ y ∈ T, d y = 0)
    (hcL : ∀ x ∈ M, |c x| ≤ L) (hdL : ∀ y ∈ T, |d y| ≤ L)
    (D E k l : ℕ) (a b P e τ : ℝ), TripleSampleScale M T c d D E k l a b P B e τ →
    ∀ (p h : ℝ≥0) (H : ℝ) (u v : ℝ × ℝ), 0 ≤ H → H ≤ N →
    p*u.1^2 + h*u.2^2 ≤ B →
    let x := trialPartScore c d P
    let F := tripleProductWeight p h H u v
    (𝔼 X ∈ M.powersetCard D, 𝔼 U ∈ T.powersetCard E,
      ((𝔼 Y ∈ X.powersetCard k, 𝔼 V ∈ U.powersetCard l, F (a*x Y V) (x X U)) -
        gaussianMean τ (fun z => F (b*x X U+z) (x X U)))^2) ≤ (C*e)^2 := by
  obtain ⟨C,hC,ht⟩ := triple_two_samples L B hL hB
  let K := N*((1+3*B)*(1+8*B^2))
  have hn : 0 < N := by linarith
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K*C,mul_pos hk hC,?_⟩
  intro α β _ _ M T c d hc hd hcL hdL D E k l a b P e τ hscale p h H u v hH hH' hb x F
  obtain ⟨h₁,h₂,hD,hE,hM,hT,ha,hP,hPD,hPE,he,hu,hv,hx,hy,hτ,hδ⟩ := hscale
  let f (X : Finset α) (U : Finset β) (z : ℝ) := F z (x X U)/K
  have hf (X U) : SmoothTest (f X U) ∧ LipschitzWith 1 (f X U) := by
    simpa only [f,F,tripleProductWeight,K,add_comm,Nat.cast_ofNat] using!
      triple_gaussian_test B N hB hN p h H u.1 u.2 (x X U*v.1) (x X U*v.2) hH hH' hb
  have hh := ht M T c d hc hd hcL hdL D E k l h₁ h₂ hD hE hM hT a b P e ha hP hPD hPE he
    hu hv hx hy f (fun X U => (hf X U).1) (fun X U => (hf X U).2) τ hτ hδ
  rw [mul_assoc,mul_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (sq_nonneg K))
  rw [mul_expect]
  refine expect_congr rfl fun X _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun U _ => ?_
  rw [← mul_pow]
  simp only [f,x,gaussianMean,integral_div,← expect_div,← sub_div,mul_div_cancel₀ _ hk.ne']

end Window.Pairs
