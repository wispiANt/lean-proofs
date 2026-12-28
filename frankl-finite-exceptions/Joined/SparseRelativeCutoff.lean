module

public import Joined.SparseCoreMass
public import Joined.SparseTailEnvelope
public import Joined.SparseTailMoment

@[expose] public section

/-! Relative estimates for both tails of the sparse split. -/

open Finset

noncomputable section

namespace Diffuse

/-- Omitting any subset past a standardized radius has exponentially
small relative Gaussian cost when starting inside the radius. -/
theorem split_gaussian_gap_core_omitted (s : Finset ℕ) (a δ T : ℝ)
    (ha : 0 ≤ a) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hs : ∀ j ∉ s, T ≤ a+δ*j) :
    let G (j : ℕ) := Real.exp (-(((a+δ*j)^2-a^2)/2))
    (∑' j, G j) - ∑ j ∈ s, G j ≤
      4*Real.exp (-((T^2-a^2)/4))*(∑' j, G j) := by
  intro G
  let H (j : ℕ) := Real.exp (-(((a+δ*j)^2-a^2)/8))
  let c := Real.exp (-((T^2-a^2)/4))
  have hG : Summable G := split_gaussian_gap_summable a δ 2 ha hδ (by norm_num)
  have hH : Summable H := split_gaussian_gap_summable a δ 8 ha hδ (by norm_num)
  have he := hG.sum_add_tsum_compl (s := s)
  rw [show (∑' j, G j) - (∑ j ∈ s, G j) =
      ∑' j : ↑(↑s : Set ℕ)ᶜ, G j.1 by rw [← he, add_sub_cancel_left]]
  have hdom : (∑' j : ↑(↑s : Set ℕ)ᶜ, G j.1) ≤ ∑' j : ℕ, c*H j := by
    refine (hG.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun j _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) ?_ (hH.mul_left _)
    intro j
    have hq := pow_le_pow_left₀ hT (hs j.1 j.2) 2
    have haw := pow_le_pow_left₀ ha (le_add_of_nonneg_right (show 0 ≤ δ*(j.1:ℝ) by positivity)) 2
    dsimp [G,H,c]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  rw [tsum_mul_left] at hdom
  refine hdom.trans ((mul_le_mul_of_nonneg_left (split_gaussian_gap_dilation a δ ha hδ)
    (Real.exp_nonneg _)).trans_eq ?_)
  change c*(4*(∑' j, G j)) = 4*c*(∑' j, G j)
  ring

/-- A quantitative comparison of the complete relative tail. The
remainder is expressed in units of the central atom at the tail start. -/
theorem split_relative_core_and_remainder (s : Finset ℕ)
    (a δ T ε R w : ℝ) (ha : 0 ≤ a) (hδ : 0 < δ) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hs : ∀ j ∉ s, T ≤ a+δ*j) (e : ℕ → ℝ)
    (hlocal : ∀ j ∈ s, |e j| ≤ ε*(1+(a+δ*j)^3))
    (hwidth : ∀ j ∈ s, 3*ε*(a+δ*j) ≤ 1/4)
    (hR₀ : 0 ≤ R) (hR : R ≤ w)
    (hsmall : 1536*ε*(1+a)+4*Real.exp (-((T^2-a^2)/4)) ≤ 1/2) :
    let A := ε*(1+a^3)
    let u := 1536*ε*(1+a)
    let v := 4*Real.exp (-((T^2-a^2)/4))
    let G := ∑' j : ℕ, Real.exp (-(((a+δ*j)^2-a^2)/2))
    let P := ∑ j ∈ s, Real.exp (-(((a+δ*j)^2-a^2)/2)+e j)
    Real.exp (-(A+2*(u+v))) * G ≤ P+R ∧ P+R ≤ Real.exp (A+u+w) * G := by
  intro A u v G P
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hG : 1 ≤ G := by
    have h := (split_gaussian_gap_summable a δ 2 ha hδ (by norm_num)).le_tsum 0
      (fun _ _ => Real.exp_nonneg _)
    change Real.exp (-(((a+δ*(0:ℕ))^2-a^2)/2)) ≤ G at h
    simpa using h
  have hmiss := split_gaussian_gap_core_omitted s a δ T ha hδ hT hs
  have ⟨hlo,hhi⟩ := split_tail_relative_core s a δ ε (v*G) ha hδ hε e hlocal hwidth hmiss
  change Real.exp (-A)*((1-u)*G-v*G) ≤ P at hlo
  rw [← sub_mul, ← mul_assoc] at hlo
  change P ≤ Real.exp A * ((1+u)*G) at hhi
  rw [← mul_assoc] at hhi
  have hr : R ≤ Real.exp A*w*G := calc
    R ≤ w := hR
    _ ≤ Real.exp A*w := by
      have h := mul_le_mul_of_nonneg_right (Real.one_le_exp hA) (hR₀.trans hR)
      simpa only [one_mul] using h
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (Real.exp_nonneg _) (hR₀.trans hR)) hG
  exact split_relative_tail_envelope G A u v w P R (by linarith) (by positivity)
    hsmall hlo hhi hR₀ hr

end Diffuse
