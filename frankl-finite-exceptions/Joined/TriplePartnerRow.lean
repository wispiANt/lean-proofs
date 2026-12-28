module

public import Joined.TrialConditionalSecond
public import Joined.TriplePartnerCalibration

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_partner_row (L B N : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hN : 1 ≤ N) :
    ∃ J : ℝ, 0 < J ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B₀ D : Finset β) (c : α → ℝ) (d : β → ℝ)
    (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (hcL : ∀ x, |c x| ≤ L) (hdL : ∀ y, |d y| ≤ L)
    (P b e τ : ℝ) (p h : ℝ≥0) (H : ℝ) (u v : ℝ × ℝ)
    (hq : p*v.1^2 + h*v.2^2 ≤ B) (hh : 0 ≤ H) (hhn : H ≤ N),
    let x := trialPartScore c d P
    let W := tripleProductWeight p h H u v
    TripleSampleScale univ univ c d (Fintype.card α-A.card) (Fintype.card β-B₀.card)
      C.card D.card 1 b P B e τ →
    ∀ (l r : ℤ) (_ : l ≤ 0) (_ : 0 ≤ r) (f : ℤ → Finset α → Finset β → Bool)
      (_ : ∀ i ∈ Icc l r, TrialFits A B₀ i) (_ : TrialRankTest l r A B₀ f) (R : ℝ),
    trialCutoffAverage A B₀ l r f (fun i => (i.natAbs : ℝ)^16) ≤ R^4*P^16 →
    let m := trialConditionalCutoff l r f (fun i => (i : ℝ))
    |(𝔼 X ∈ (univ : Finset α).powersetCard A.card, 𝔼 U ∈ (univ : Finset β).powersetCard B₀.card,
      m X U * (𝔼 Y ∈ (univ \ X).powersetCard C.card, 𝔼 V ∈ (univ \ U).powersetCard D.card, W (x X U) (x Y V))) -
      (𝔼 X ∈ (univ : Finset α).powersetCard A.card, 𝔼 U ∈ (univ : Finset β).powersetCard B₀.card,
      m X U * gaussianMean τ (fun z => W (x X U) (-b*x X U+z)))| ≤ (1+R^2)*P*(J*e) := by
  obtain ⟨J,hJ,hcal⟩ := triple_partner_calibration L B N hL hB hN
  refine ⟨J,hJ,?_⟩
  intro α β _ _ _ _ A C B₀ D c d hc hd hcL hdL P b e τ p h H u v hq hh hhn x W hs l r hl hr f hfit hf R hm m
  have hw := hcal A C B₀ D c d hc hd hcL hdL P b e τ p h H u v hq hh hhn hs
  obtain ⟨_,_,_,_,_,_,_,hP,_,_,he,_⟩ := hs
  have hp : 0 < P := by linarith
  have he' : 0 ≤ e := le_trans (by positivity) he
  have ht := (trial_conditional_second l r hl hr A B₀ f hfit hf P hP).2
  have hm' : trialCutoffAverage A B₀ l r f (fun i => (i.natAbs : ℝ)^16) / P^14 ≤ R^4 * P^2 := by
    rw [div_le_iff₀ (by positivity)]
    convert hm using 1
    ring
  let T := (univ : Finset α).powersetCard A.card ×ˢ (univ : Finset β).powersetCard B₀.card
  let F (s : Finset α × Finset β) := m s.1 s.2
  let G (s : Finset α × Finset β) :=
    (𝔼 Y ∈ (univ \ s.1).powersetCard C.card, 𝔼 V ∈ (univ \ s.2).powersetCard D.card, W (x s.1 s.2) (x Y V)) -
      gaussianMean τ (fun z => W (x s.1 s.2) (-b*x s.1 s.2+z))
  have hF : (𝔼 s ∈ T, F s ^ 2) ≤ ((1+R^2)*P)^2 := by
    rw [expect_product]
    apply ht.trans
    nlinarith [sq_nonneg (R*P)]
  have hG : (𝔼 s ∈ T, G s ^ 2) ≤ (J*e)^2 := by
    rw [expect_product]
    exact hw
  have hFG : |𝔼 s ∈ T, F s * G s| ≤ (1+R^2)*P*(J*e) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [sq_abs,mul_pow]
    exact (expect_mul_sq_le_sq_mul_sq T F G).trans
      (mul_le_mul hF hG (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [expect_product] at hFG
  simp only [F,G,mul_sub,expect_sub_distrib] at hFG
  exact hFG

end Window.Pairs
