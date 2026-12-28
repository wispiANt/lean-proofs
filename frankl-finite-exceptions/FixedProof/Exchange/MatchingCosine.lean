module

public import FixedProof.Exchange.CutoffCosine
public import FixedProof.Exchange.MatchingAverage

@[expose] public section

/-! Uniform cosine bound for an independent noisy matching. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange

set_option maxHeartbeats 700000 in
theorem avg_cutoff_cosine {r m N L M : ℕ} {K E : ℤ} {h η θ ρ t p W Q S : ℝ} {f : Test m N}
    (geom : Geometry r m N L K E h) (nest : Nested ((r - 1) * L) L f)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hθ : 0 < θ) (hρ : 0 < ρ) (ht : 0 < t)
    (u : Equiv.Perm (Fin M) → Finset (Fin (M / 2)) → Orders m N)
    (Z : Equiv.Perm (Fin M) → Finset (Fin (M / 2)) → Orders m N → ℝ) :
    let B := (r - 1) * L
    let T := cutoff B L K E f
    let F := partner r B L K E f
    let v := fun j => valueAt F (K + j) (E - j)
    let Δ := fun σ A w => v (T (u σ A * w)) (u σ A * w) - v (T (u σ A * w)) w
    avg (fun w => min |(T w : ℝ) - v (T w) w| 1) ≤ η →
    EE (fun w => (maxMoment B L K E 1 F w)^2) +
      2 * √(EE (fun w => (maxMoment B L K E 2 F w)^2)) ≤ W →
    noiseAvg p (fun σ A => EE (fun w => (Δ σ A w - Z σ A w)^2)) ≤ Q →
    noiseAvg p (fun σ A => EE (fun w => Z σ A w^2)) ≤ S →
    noiseAvg p (fun σ A => EE (fun w => 1 - Real.cos (2 * Real.pi * Z σ A w))) ≤
      28 * η + 14 * (t + (1 / (4 * t)) * Q) + 14 * (ρ + 2) * θ + 2 / ρ^2 * S + (32 / θ^2) * W := by
  intro B T F v Δ hη hW hQ hS
  have h := noiseAvg_mono hp hp' (fun σ A =>
    cutoff_cosine geom nest hθ hρ (u σ A) (Z σ A) hη)
  simp only [noiseAvg_add, noiseAvg_mul, noiseAvg_const] at h
  have hq := (noiseAvg_abs_of_sq hp hp' ht (fun σ A w => Δ σ A w - Z σ A w)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hQ (by positivity)) t)
  exact h.trans (by
    have z₁ := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 14)
    have z₂ := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2 / ρ^2)
    have z₃ := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 32 / θ^2)
    linarith)

end Exchange
