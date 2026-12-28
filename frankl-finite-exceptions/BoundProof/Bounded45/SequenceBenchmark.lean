module

public import BoundProof.Bounded45.RankDensity
public import BoundProof.Bounded45.RankParameters
public import BoundProof.Bounded45.FixedOptimum
public import BoundProof.Bounded45.Recovery
public import BoundProof.Bounded45.PoissonBenchmark

@[expose] public section

/-! Benchmark densities in the original family variables of Proposition 6.1. -/

namespace Bounded45

open Filter Finset First45 FranklLarge
open scoped Topology

noncomputable def FamilySequence.density (s : FamilySequence) (i : ℕ) : ℝ :=
  (s.F i).card / ((s.n i).choose (s.d i) : ℝ)

private theorem blockSize_tendsto {s : FamilySequence} {θ T : ℝ}
    (hr : Tendsto s.r atTop atTop) (hdata : ∀ᶠ i in atTop, s.Eligible θ T i) (K : ℕ) :
    Tendsto (s.blockSize K) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [tendsto_atTop.1 hr (100 * B), hdata] with i hri hi
  have ht := hi.1
  unfold FamilySequence.blockSize
  omega

private theorem compare_model {s : FamilySequence} {θ T : ℝ} {K i : ℕ}
    (hi : s.Eligible θ T i) (hm : s.blockSize K i ≤ s.n i) :
    ((model (s.n i) (s.d i) (s.n i - s.blockSize K i) K).card : ℝ) /
      (s.n i).choose (s.d i) ≤ s.density i := by
  have hC := hi.2.2.2.2.2.2.2.2 K hm
  have he := image_model (K := K) hi.2.2.1 hm
  have hcard := congrArg Finset.card he
  rw [card_image_of_injective _ co_inj] at hcard
  unfold FamilySequence.density
  rw [FamilySequence.d, ← hcard]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hC) (Nat.cast_nonneg _)

theorem fixedBenchmark_lower {s : FamilySequence} {θ T c L : ℝ} {d : ℕ}
    (hc₁ : 1 ≤ c) (hL : 0 < L) (hr : Tendsto s.r atTop atTop)
    (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T i)
    (hc : Tendsto s.populationRatio atTop (𝓝 c))
    (hd : ∀ᶠ i in atTop, s.d i = d) :
    0 < Chord.V d c L ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, Chord.V d c L - ε ≤ s.density i := by
  have hcap := fixedCapacity hc₁ hr hlambda hdata hc hd
  have hlc : 0 < c * L := mul_pos (by linarith) hL
  have hdpos : (0 : ℝ) < d := by linarith
  obtain ⟨hv, K, hKd, hK, hKeq⟩ :=
    fixedBenchmark_attained hc₁ hL (show c * L < d by linarith)
  have hn := population_tendsto hr hdata
  have hm := blockSize_tendsto hr hdata K
  have hdpos' : ∀ᶠ i in atTop, 0 < s.d i := hd.mono fun i hi => by
    rw [hi]
    exact_mod_cast hdpos
  have hinv : Tendsto (fun i => (1 : ℝ) / s.d i) atTop (𝓝 (1 / (d : ℝ))) :=
    tendsto_const_nhds.congr' (hd.mono fun i hi => by simp only [hi])
  let p : ℝ := c * (K + L) / d
  have hp : p < 1 := (div_lt_one hdpos).mpr hK
  have hmp : Tendsto (fun i => (s.blockSize K i : ℝ) / s.n i) atTop (𝓝 p) := by
    convert blockFraction_tendsto hr hlambda hc hinv hdpos' using 2
    dsimp [p]
    ring
  have hfeas : ∀ᶠ i in atTop, s.blockSize K i ≤ s.n i := by
    filter_upwards [hmp.eventually_lt_const hp, tendsto_atTop.1 hn 1] with i hi hni
    have hnpos : (0 : ℝ) < s.n i := by exact_mod_cast (show 0 < s.n i by omega)
    exact_mod_cast (div_lt_one hnpos).mp hi |>.le
  have hrest : Tendsto (fun i => s.n i - s.blockSize K i) atTop atTop := by
    have hR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
    have hfrac : Tendsto (fun i => 1 - (s.blockSize K i : ℝ) / s.n i) atTop (𝓝 (1 - p)) :=
      tendsto_const_nhds.sub hmp
    have hreal : Tendsto (fun i => ((s.n i - s.blockSize K i : ℕ) : ℝ)) atTop atTop := by
      apply (hR.atTop_mul_pos (sub_pos.mpr hp) hfrac).congr'
      filter_upwards [hfeas, tendsto_atTop.1 hn 1] with i hi hni
      have hn0 : (s.n i : ℝ) ≠ 0 := by exact_mod_cast (show s.n i ≠ 0 by omega)
      simp only [Function.comp_apply]
      rw [Nat.cast_sub hi, mul_sub, mul_one, mul_div_cancel₀ _ hn0]
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [tendsto_atTop.1 hreal (M : ℝ)] with i hi
    exact_mod_cast hi
  have hlimit := fixedModel_tendsto hm hrest hn hfeas hmp d K hKd.le
  change Tendsto _ atTop (𝓝 (Chord.candidate d c L K)) at hlimit
  rw [hKeq] at hlimit
  refine ⟨hv, fun ε hε => ?_⟩
  filter_upwards [hlimit.eventually_const_le (sub_lt_self _ hε), hfeas, hd, hdata] with i hi hmi hdi hsi
  rw [← hdi] at hi ⊢
  exact hi.trans (compare_model hsi hmi)

theorem divergingPopulationRatio_ge {s : FamilySequence} {θ T c L : ℝ}
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hd : Tendsto s.d atTop atTop) (hdata : ∀ᶠ i in atTop, s.Eligible θ T i)
    (hc : Tendsto s.populationRatio atTop (𝓝 c)) : 1 + θ ≤ c := by
  obtain ⟨_, _, ht, _⟩ := divergingRankParameters hr hlambda hd hdata hc 0
  simp only [FamilySequence.blockSize, mul_zero, add_zero] at ht
  have hlim : Tendsto (fun i => (1 + θ) * (1 - (s.t i : ℝ) / s.n i)) atTop (𝓝 (1 + θ)) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).const_mul (1 + θ)
  apply le_of_tendsto_of_tendsto hlim hc
  filter_upwards [tendsto_atTop.1 hr 4, hdata] with i hri hi
  have hk := hi.2.2.1
  have hlarge := hi.2.2.2.1
  have htn : s.t i < s.n i := by omega
  have hnpos : (0 : ℝ) < s.n i := by exact_mod_cast (show 0 < s.n i by omega)
  have hNpos : 0 < (s.n i : ℝ) - s.t i := sub_pos.mpr (by exact_mod_cast htn)
  have hb := (le_div_iff₀ hNpos).1 hi.2.2.2.2.1
  simp only [FamilySequence.populationRatio]
  rw [le_div_iff₀ hnpos, mul_assoc, sub_mul, div_mul_cancel₀ _ hnpos.ne', one_mul]
  exact hb

theorem poissonBenchmark_lower {s : FamilySequence} {θ T c L : ℝ}
    (hθ : 0 < θ) (hL : 0 < L) (hr : Tendsto s.r atTop atTop)
    (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L)) (hd : Tendsto s.d atTop atTop)
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T i)
    (hc : Tendsto s.populationRatio atTop (𝓝 c)) :
    0 < Chord.Vinf c L ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, Chord.Vinf c L - ε ≤ s.density i := by
  have hc₁ := divergingPopulationRatio_ge hr hlambda hd hdata hc
  have hc' : 1 < c := by linarith
  obtain ⟨K, hK⟩ := poissonBenchmark_attained hc' hL.le
  obtain ⟨hm, hdn, hmn, hmean⟩ := divergingRankParameters hr hlambda hd hdata hc K
  have hn := population_tendsto hr hdata
  have hlimit := poissonModel_tendsto hd hm hn hdn hmn
    (by simpa only [add_comm L (K : ℝ)] using hmean) K
  rw [← hK] at hlimit
  have hpos : 0 < Chord.Vinf c L := by
    rw [hK, Chord.poisCDF]
    apply mul_pos (Real.exp_pos _)
    have h0 : 0 ∈ range (K + 1) := mem_range.mpr (Nat.succ_pos _)
    exact sum_pos (fun j _ => by positivity) ⟨0, h0⟩
  refine ⟨hpos, fun ε hε => ?_⟩
  filter_upwards [hlimit.eventually_const_le (sub_lt_self _ hε),
    hmn.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    tendsto_atTop.1 hn 1, hdata] with i hi hmi hni hsi
  have hn₀ : (0 : ℝ) < s.n i := by exact_mod_cast (show 0 < s.n i by omega)
  have hmle : s.blockSize K i ≤ s.n i := by exact_mod_cast (div_le_one hn₀).mp hmi
  exact hi.trans (compare_model hsi hmle)

end Bounded45
