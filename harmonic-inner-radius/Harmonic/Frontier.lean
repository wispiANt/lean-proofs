module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

open Metric Set Complex
open scoped ComplexConjugate
noncomputable section
namespace Harmonic

/-- Level-set maximum principle. No regularity of the level curve is required. -/
theorem level_max {w Q : ℂ → ℂ} {r ρ C : ℝ} (hr : 0 < r) (hp : 0 < ρ)
    (hw : ContinuousOn w (closedBall 0 r)) (hw0 : w 0 = 0)
    (hout : ∀ z : ℂ, ‖z‖ = r → ρ ≤ ‖w z‖)
    (hQ : DifferentiableOn ℂ Q (closedBall 0 r))
    (hC : ∀ z : ℂ, ‖z‖ ≤ r → ‖w z‖ = ρ → ‖Q z‖ ≤ C) :
    ‖Q 0‖ ≤ C := by
  let U := ball (0 : ℂ) r ∩ w ⁻¹' ball 0 ρ
  have hu : U ⊆ closedBall 0 r := fun _ hz => ball_subset_closedBall hz.1
  have hc : closure U ⊆ closedBall 0 r := closure_minimal hu isClosed_closedBall
  have ho : IsOpen U :=
    (hw.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_ball
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset (show U ⊆ ball 0 r from inter_subset_left))
    ⟨hQ.mono hu, hQ.continuousOn.mono hc⟩ _ (subset_closure ⟨mem_ball_self hr, by
      change w 0 ∈ ball 0 ρ
      rw [hw0]
      exact mem_ball_self hp⟩)
  intro z hz
  have hz' := hc hz.1
  rw [mem_closedBall, dist_zero_right] at hz'
  apply hC z hz'
  have hm : MapsTo w U (ball 0 ρ) := fun _ hx => hx.2
  have hh := hm.closure_of_continuousOn (hw.mono hc) hz.1
  rw [closure_ball _ hp.ne'] at hh
  rw [mem_closedBall, dist_zero_right] at hh
  refine le_antisymm hh (le_of_not_gt fun h => ?_)
  have hl : ‖z‖ < r := hz'.lt_of_ne fun he => (hout z he).not_gt h
  exact hz.2 (ho.interior_eq.symm ▸ (show z ∈ U from
    ⟨by simpa using hl, by change w z ∈ ball 0 ρ; simpa using h⟩))

/-- Eliminate the antiholomorphic variable on the level curve. Multiplying
by w² avoids any division by w at interior zeros. -/
theorem level_quadratic {w a b c S : ℂ → ℂ} {r ρ C : ℝ}
    (hr : 0 < r) (hp : 0 < ρ)
    (hw : DifferentiableOn ℂ w (closedBall 0 r)) (hw0 : w 0 = 0)
    (ha : DifferentiableOn ℂ a (closedBall 0 r))
    (hb : DifferentiableOn ℂ b (closedBall 0 r))
    (hc : DifferentiableOn ℂ c (closedBall 0 r))
    (hout : ∀ z : ℂ, ‖z‖ = r → ρ ≤ ‖w z‖)
    (hs : ∀ z : ℂ, ‖z‖ ≤ r → S z = a z + b z * (conj (w z) / (1 - (‖w z‖ : ℂ)^2))
      - c z * (conj (w z) / (1 - (‖w z‖ : ℂ)^2))^2)
    (hC : ∀ z : ℂ, ‖z‖ ≤ r → ‖S z‖ ≤ C) :
    ‖c 0‖ * ‖(ρ : ℂ)^2 / (1 - (ρ : ℂ)^2)‖^2 ≤ ρ^2 * C := by
  let d := (ρ : ℂ)^2 / (1 - (ρ : ℂ)^2)
  let Q := fun z => w z ^ 2 * a z + w z * b z * d - c z * d^2
  have hd : DifferentiableOn ℂ Q (closedBall 0 r) :=
    (((hw.pow 2).mul ha).add ((hw.mul hb).mul_const d)).sub (hc.mul_const _)
  have h0 : ‖Q 0‖ = ‖c 0‖ * ‖d‖^2 := by simp [Q, hw0, norm_pow]
  change ‖c 0‖ * ‖d‖^2 ≤ _
  rw [← h0]
  apply level_max hr hp hw.continuousOn hw0 hout hd
  intro z hz he
  have hd' : d = w z * (conj (w z) / (1 - (‖w z‖ : ℂ)^2)) := by
    rw [← mul_div_assoc, mul_conj, normSq_eq_norm_sq, ofReal_pow, he]
  have heq : Q z = w z ^ 2 * S z := by
    unfold Q
    rw [hd', hs z hz]
    ring
  rw [heq, norm_mul, norm_pow, he]
  exact mul_le_mul_of_nonneg_left (hC z hz) (sq_nonneg _)

end Harmonic
