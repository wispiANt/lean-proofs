module

public import Joined.TrialOrderDifference
public import Joined.TrialUnshiftedFourier

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators

namespace Window.Pairs
section
attribute [local instance 1001] NormedField.toNormedCommRing
set_option maxHeartbeats 1000000

theorem trial_order_expect_re {Ω : Type*} (S : Finset Ω) (f : Ω → ℂ) :
    (𝔼 x ∈ S, f x).re = 𝔼 x ∈ S, (f x).re :=
  map_expect (Complex.reLm.restrictScalars ℚ≥0) f S

theorem trial_order_fourier_base {α β Λ : Type*} [MeasurableSpace Λ] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (h : Disjoint A C) (h' : Disjoint B D) (p q : α) (hp : p ∈ A) (hq : q ∉ A ∪ C)
    (hs : (A.card : ℝ) + ↑(C.card+1 : ℕ) ≤ (4/5 : ℝ) * Fintype.card α)
    (hab : (A.card : ℝ) ≤ 6 * ↑(C.card+1 : ℕ)) (hba : (↑(C.card+1 : ℕ) : ℝ) ≤ 6 * A.card)
    (hb : 0 < B.card) (hd : 0 < D.card)
    (f g : Finset α → Finset β → ℝ) (R T : ℝ) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hf : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 Y ∈ powersetCard B.card (univ : Finset β), f X Y ^ 2) ≤ R ^ 2)
    (hg : (𝔼 X ∈ powersetCard (C.card+1) (univ : Finset α),
      𝔼 Y ∈ powersetCard D.card (univ : Finset β), g X Y ^ 2) ≤ T ^ 2)
    (μ : Measure Λ) (ρ : Λ → ℂ) (hρ : Integrable ρ μ)
    (P Q : Finset α × Finset β → Λ → ℂ)
    (hP : ∀ a, AEStronglyMeasurable (P a) μ) (hQ : ∀ b, AEStronglyMeasurable (Q b) μ)
    (hPn : ∀ a ξ, ‖P a ξ‖ ≤ 1) (hQn : ∀ b ξ, ‖Q b ξ‖ ≤ 1) :
    let F (X Y : Finset α) (U V : Finset β) :=
      f X U * g Y V * (∫ ξ, ρ ξ * (P (X,U) ξ * Q (Y,V) ξ) ∂μ).re
    let E (t : α) := 𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
      F (A.map π.toEmbedding) ((insert t C).map π.toEmbedding)
        (B.map τ.toEmbedding) (D.map τ.toEmbedding)
    |E p - E q| ≤ 4 * (200 / ((A.card : ℝ) + ↑(C.card+1 : ℕ)) * R * T) *
      (∫ ξ, ‖ρ ξ‖ ∂μ) := by
  intro F E
  let G (X Y : Finset α) (U V : Finset β) :=
    (f X U : ℂ) * (g Y V : ℂ) * (∫ ξ, ρ ξ * (P (X,U) ξ * Q (Y,V) ξ) ∂μ)
  let Z (t : α) := 𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
    G (A.map π.toEmbedding) ((insert t C).map π.toEmbedding)
      (B.map τ.toEmbedding) (D.map τ.toEmbedding)
  have he (t : α) : E t = (Z t).re := by
    simp only [E, F, Z, G, trial_order_expect_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero]
  have hu := trial_unshifted_fourier_overlap univ univ A.card (C.card+1) B.card D.card
    (card_pos.mpr ⟨p,hp⟩) (Nat.succ_pos _) (by rw [card_univ]; exact hs)
    hab hba hb hd (by rw [← card_union_of_disjoint h']; exact card_le_card (subset_univ _))
    (fun X U => (f X U : ℂ)) (fun Y V => (g Y V : ℂ)) (R^2) (T^2)
    (sq_nonneg _) (sq_nonneg _)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hf)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hg)
    μ ρ hρ (fun X U => P (X,U)) (fun Y V => Q (Y,V)) (fun _ _ => hP _)
    (fun _ _ => hQ _) (fun _ _ => hPn _) (fun _ _ => hQn _)
  rw [he, he, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [show Z p - Z q = _ from trial_order_law_difference A C B D h h' p q hp hq G]
  simpa only [G, Real.sqrt_sq hR, Real.sqrt_sq hT] using hu

end
end Window.Pairs
