module

public import Joined.Location.LocationSubpower
public import Joined.Location.WeightedTransfer

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

/-- Finite weighted coupling bounds pass to the two limits needed for
precision once the accepted-score perturbation and the support-weighted
second moment are negligible on their respective scales. -/
theorem precision_transfer_limits {Ω : ℕ → Type*} [∀ i, DecidableEq (Ω i)]
    (S U : (i : ℕ) → Finset (Ω i))
    (p : (i : ℕ) → Ω i → ℝ) (f : (i : ℕ) → Ω i → Bool)
    (x y : (i : ℕ) → Ω i → ℝ) (b : ℕ → ℝ)
    (h₀ : ∀ᶠ i in atTop, ∀ a ∈ S i, 0 ≤ p i a)
    (hU : ∀ᶠ i in atTop, ∀ a ∈ S i, a ∉ U i →
      (if f i a then 0 ≤ x i a else x i a ≤ 0) ∧
      (if f i a then 0 ≤ y i a else y i a ≤ 0))
    (hSq : LittleO (fun i => ∑ a ∈ S i, p i a*(x i a-y i a)^2) b)
    (hProd : LittleO (fun i =>
      (∑ a ∈ S i ∩ U i, p i a)*(∑ a ∈ S i, p i a*(x i a-y i a)^2))
      (fun i => (b i)^2))
    (hTail : ∀ δ > 0, LittleO
      (fun i => ∑ a ∈ S i, p i a*(if x i a < -δ then if f i a then 1 else 0 else 0)) b) :
    LittleO (fun i => ∑ a ∈ S i, p i a*
      (_root_.Location.clippedLoss (f i a) (x i a)-_root_.Location.clippedLoss (f i a) (y i a))) b ∧
    ∀ δ > 0, LittleO
      (fun i => ∑ a ∈ S i, p i a*(if y i a < -δ then if f i a then 1 else 0 else 0)) b := by
  constructor
  · intro ε hε
    filter_upwards [h₀,hU,hProd (ε^2) (sq_pos_of_pos hε)] with i hp hu hMoment
    have h := _root_.Location.weighted_clippedLoss_diff_sq (S i) (U i) (p i) (f i) (x i) (y i) hp hu
    have h' := h.trans ((le_abs_self _).trans hMoment)
    rw [abs_of_nonneg (sq_nonneg (b i)), ← sq_abs (b i), ← mul_pow] at h'
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hε.le (abs_nonneg _))).1 h'
  · intro δ hδ ε hε
    have hhδ : 0 < δ/2 := by positivity
    have hε' : 0 < ε/2*(δ/2)^2 := by positivity
    filter_upwards [h₀,hTail (δ/2) hhδ (ε/2) (by positivity),hSq (ε/2*(δ/2)^2) hε']
      with i hp ht hs
    let F (a : Ω i) : ℝ := if f i a then 1 else 0
    have hF (a : Ω i) (_ : a ∈ S i) : F a ∈ Set.Icc (0:ℝ) 1 := by
      unfold F
      split <;> simp
    have h := _root_.Location.weighted_transfer_negative_tail (S i) (p i) F (x i) (y i) δ hδ hp hF
    have hL : 0 ≤ ∑ a ∈ S i, p i a*(if y i a < -δ then F a else 0) :=
      sum_nonneg fun a ha => mul_nonneg (hp a ha) (by split; exact (hF a ha).1; exact le_rfl)
    change |∑ a ∈ S i, p i a*(if y i a < -δ then F a else 0)| ≤ ε*|b i|
    rw [abs_of_nonneg hL]
    refine h.trans ?_
    have ht' := (le_abs_self _).trans ht
    change _ ≤ ε/2*|b i| at ht'
    have hs' : (∑ a ∈ S i, p i a*(x i a-y i a)^2)/(δ/2)^2 ≤ ε/2*|b i| := (div_le_iff₀ (sq_pos_of_pos hhδ)).2
      (((le_abs_self _).trans hs).trans_eq (by ring))
    have hsum := add_le_add ht' hs'
    have he : ε/2 * |b i| + ε/2 * |b i| = ε * |b i| := by ring
    simpa only [F] using hsum.trans_eq he

end Window.Location
