module

public import FixedProof.Compose.RankErrorSum
public import FixedProof.Compose.SlackAssemble
public import FixedProof.RankDensity

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

open Last.Sc

set_option maxHeartbeats 300000 in
/-- Specialize the rank sum in Proposition 60 to the checked linear
share discrepancy of the original cut. -/
theorem signed_slack_at_rank_density {α : Type*} [DecidableEq α]
    {r : ℕ} {I O : Finset α} {f : ℤ → Finset α → Finset α → Prop}
    {K E B L R : ℤ} {p₁ D β B₁ B₂ B₃ w Q h : ℝ}
    (nest : Nest O B L f) (num : Num r I.card O.card B L K E p₁ R)
    (D1 : 1 ≤ D) (mom : E2 I O (fun u v => |(co f K E B L u v : ℝ)| ^ 12) ≤ D ^ 12)
    (h0 : 0 ≤ h) (w0 : 0 ≤ w) (Q0 : 0 ≤ Q) (Q1 : Q ≤ 1)
    (b₁ : 0 ≤ B₁) (b₂ : 0 ≤ B₂) (b₃ : 0 ≤ B₃) :
    signedSlackError I O f K E B L r D β p₁ B₁ B₂ B₃ w Q (rankDensityError I.card h) ≤
      128 * r * D ^ 2 * (β * (5 * B₁ * √Q + 10 * B₂ * Q)) +
      2048 * r * D ^ 2 / (p₁ ^ 4 * I.card) +
      3072 * r * D ^ 2 * (2 * B₁ * √(β * Q)) / (p₁ ^ 2 * √I.card) +
      ((r : ℝ) - 1) * (3 * √Q * (32 * D * ((68 * B₂ + 8 * B₃) * w + 6 * (B₁ + B₂) * (2 * h)) +
        64 * D ^ 2 * (6 * (B₁ + B₂) * (2 / I.card)))) := by
  have e (j : ℤ) (_ : j ∈ Ioc (-B) L) :
      0 ≤ rankDensityError I.card h j ∧
        rankDensityError I.card h j ≤ 2 * h + (2 / I.card) * (1 + |(j : ℝ)|) := by
    unfold rankDensityError
    exact ⟨by positivity, (by ring : 2 * h + 2 * (|(j : ℝ)| + 1) / I.card =
      2 * h + (2 / I.card) * (1 + |(j : ℝ)|)).le⟩
  have rankError := normal_rank_error_sum (ε := rankDensityError I.card h) nest num D1 mom w0 b₁ b₂ b₃ Q0 Q1
    (show 0 ≤ 2 * h by positivity) (show (0 : ℝ) ≤ 2 / (I.card : ℝ) by positivity) e
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by have := num.hr; omega)
  have eq : slackPartnerError w B₁ B₂ B₃ = E42 w B₁ B₂ B₃ := by
    funext a q
    unfold slackPartnerError E42
    push_cast
    rfl
  unfold signedSlackError
  rw [eq]
  push_cast
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left rankError (sub_nonneg.mpr r1))

end Last
