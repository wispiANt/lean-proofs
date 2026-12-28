module

public import BoundProof.Bounded45.FixedRankRecovery

@[expose] public section

/-! Positive rank mass and exact recovery when the deficit tends to infinity. -/

namespace Bounded45

open Filter Finset First45
open scoped Topology

theorem divergingRank_positive {s : FamilySequence} {θ T c L : ℝ} {K : ℕ}
    (hθ : 0 < θ) (hL : 0 < L)
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T i) (hc : Tendsto s.populationRatio atTop (𝓝 c))
    (hd : Tendsto s.d atTop atTop) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop,
      b * (s.n i).choose (s.d i) ≤
        ((rk (s.n i) (s.d i) (s.n i - s.blockSize K i) K).card : ℝ) := by
  have hc₁ := divergingPopulationRatio_ge hr hlambda hd hdata hc
  have hc₀ : 0 < c := by linarith
  have hn := population_tendsto hr hdata
  obtain ⟨hm, hdn, hmn, hmean⟩ := divergingRankParameters hr hlambda hd hdata hc K
  let μ := c * (L + (K : ℝ))
  let p := μ ^ K / (K.factorial : ℝ) * Real.exp (-μ)
  have hlim := poissonRank_tendsto hd hm hn hdn hmn hmean K
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hpos : 0 < p := by dsimp [p]; positivity
  refine ⟨p / 2, by positivity, ?_⟩
  filter_upwards [tendsto_atTop.1 hd K, hmn.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    tendsto_atTop.1 hn 1, hlim.eventually_const_le (show p / 2 < p by linarith)] with i hdi hmi hni hi
  have hn₀ : (0 : ℝ) < s.n i := by exact_mod_cast (show 0 < s.n i by omega)
  have hmle : s.blockSize K i ≤ s.n i := by exact_mod_cast (div_le_one hn₀).mp hmi
  rw [rank_card hmle hdi, Nat.cast_mul]
  have hchoose : (0 : ℝ) < (s.n i).choose (s.d i) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le (s.n i) (s.k i))
  exact (le_div_iff₀ hchoose).1 hi

end Bounded45
