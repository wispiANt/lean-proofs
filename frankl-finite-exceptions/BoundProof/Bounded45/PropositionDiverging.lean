module

public import BoundProof.Bounded45.Assemble
public import BoundProof.Bounded45.InputUniverses
public import BoundProof.Bounded45.SequenceWeights
public import BoundProof.Bounded45.DivergingEmpiricalLimit
public import BoundProof.Bounded45.DivergingRankRecovery

@[expose] public section

/-! Proposition 6.1 with diverging deficit, conditional on (I_P). -/

namespace Bounded45

open Filter Finset First45
open scoped Topology BigOperators

set_option maxHeartbeats 1000000 in
private theorem contradiction_diverging {s : FamilySequence} {θ T c L : ℝ}
    (hIP : InequalityIP.{0}) (hθ : 0 < θ) (hL : 0 < L)
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T i)
    (hc : Tendsto s.populationRatio atTop (𝓝 c))
    (hd : Tendsto s.d atTop atTop) (hbad : ∀ i, ¬ s.InitialModel i) : False := by
  let V := Chord.Vinf c L
  have hV : 0 < V := (poissonBenchmark_lower hθ hL hr hlambda hd hdata hc).1
  have hc₁ := divergingPopulationRatio_ge hr hlambda hd hdata hc
  have hc' : 1 < c := by linarith
  let ε (i : ℕ) := V / 4 * (1 / ((i : ℝ) + 1))
  have hε (i : ℕ) : 0 < ε i := by dsimp [ε]; positivity
  have hεV (i : ℕ) : 2 * ε i < V := by
    have ht : 1 / ((i : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) (by positivity)
    have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ V / 4 by positivity)
    dsimp [ε]
    linarith
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (V / 4)
  have hn := population_tendsto hr hdata
  have hchoose (j : ℕ) : ∃ i ≥ j, 4 ≤ s.r i ∧ 0 < s.n i ∧ s.Eligible θ T i ∧
      ∃ G ⊆ s.mirrored i, ∃ w : ℕ → ℝ, Monotone w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
        (((s.mirrored i) \ G).card : ℝ) ≤ ε j * (s.n i).choose (s.d i) ∧
        (V - 2 * ε j) * (s.n i).choose (s.d i) ≤ (G.card : ℝ) ∧
        ∀ X ∈ G, (∑ x ∈ X, w x) ≤ ((∑ x ∈ range (s.n i), w x) - s.t i) / s.r i + ε j := by
    obtain ⟨_, h⟩ := diverging_eventually_weights hθ hL (hε j) (hεV j) hr hlambda hd hdata hc
    refine Eventually.exists (f := atTop) ?_
    filter_upwards [eventually_ge_atTop j, tendsto_atTop.1 hr 4, tendsto_atTop.1 hn 1,
      hdata, h] with i hij hri hni hi hweights
    obtain ⟨G, hG, w, hmono, hw, _, hmiss, hcount, hbound⟩ := hweights
    exact ⟨hij, hri, hni, hi, G, hG, w, hmono, hw, hmiss, hcount, hbound⟩
  choose f hf hrf hnf hdat G hG w hmono hw hmiss hcount htail using hchoose
  have hft : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  let u := s.subseq f
  have hur : Tendsto u.r atTop atTop := hr.comp hft
  have hulambda : Tendsto u.lambdaRatio atTop (𝓝 L) := hlambda.comp hft
  have huFam (i : ℕ) : Fam (u.r i) (u.t i) (u.n i) (u.d i) (u.mirrored i) := by
    have hi : u.Eligible θ T i := hdat i
    have ht : u.t i ≤ u.n i := by
      have hlarge := hi.2.2.2.1
      have hkn := hi.2.2.1
      have hpos : 4 ≤ u.r i := hrf i
      omega
    exact fam_co ht hi.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.1
  have hupow i : G i ⊆ (range (u.n i)).powersetCard (u.d i) := by
    intro X hX
    have hX' : X ∈ u.mirrored i := hG i hX
    exact mem_powersetCard.mpr ⟨(huFam i).sub X hX', (huFam i).card X hX'⟩
  have hudn i : u.d i ≤ u.n i := Nat.sub_le _ _
  obtain ⟨_, hsample, _, _⟩ := divergingRankParameters hr hlambda hd hdata hc 0
  obtain ⟨K, ψ, hψ, htotal, hloss⟩ :=
    divergingEmpiricalLimit (n := u.n) (d := u.d) (r := u.r) (t := u.t) hIP hc' hL hV hnf
      (fun i => by have hi : 4 ≤ u.r i := hrf i; omega) hudn (hn.comp hft) (hd.comp hft)
      (hsample.comp hft) (hc.comp hft) hulambda w hw G hupow hεlim hcount htail
  let v := u.subseq ψ
  have hvt := hψ.tendsto_atTop
  have hvc : Tendsto v.populationRatio atTop (𝓝 c) := hc.comp (hft.comp hvt)
  have hvData : ∀ᶠ i in atTop, v.Eligible θ T i := Eventually.of_forall fun i => hdat (ψ i)
  have hvd : Tendsto v.d atTop atTop := hd.comp (hft.comp hvt)
  have hvr : Tendsto v.r atTop atTop := hur.comp hvt
  have hvlambda : Tendsto v.lambdaRatio atTop (𝓝 L) := hulambda.comp hvt
  have hvMiss : ∀ᶠ i in atTop, (((v.mirrored i) \ G (ψ i)).card : ℝ) ≤
      2 * ε (ψ i) * (v.n i).choose (v.d i) := by
    refine Eventually.of_forall fun i => ?_
    have hi := hmiss (ψ i)
    exact hi.trans (mul_le_mul_of_nonneg_right (by linarith [hε (ψ i)])
      (Nat.cast_nonneg _))
  have hmodel := initialModel_of_rounding (s := v) hvr hvlambda hvData hvc
    (divergingRankGaps hθ hL hvr hvlambda hvd hvData hvc)
    (divergingRank_positive hθ hL hvr hvlambda hvData hvc hvd)
    (w ∘ ψ) (fun i => hmono (ψ i)) (G ∘ ψ) (hεlim.comp hvt)
    (Eventually.of_forall fun i => htail (ψ i)) hvMiss htotal hloss
  obtain ⟨i, hi⟩ := hmodel.exists
  exact hbad (f (ψ i)) hi

/-- Proposition 6.1 for diverging d, with the exact input (I_P) as a hypothesis. -/
theorem proposition6_1_diverging (hIP : InequalityIP) (s : FamilySequence)
    (θ T₁ lambda₀ : ℝ) (hθ : 0 < θ) (hlambda₀ : 1 / 100 ≤ lambda₀)
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 lambda₀))
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T₁ i) (hd : Tendsto s.d atTop atTop) :
    ∀ᶠ i in atTop, s.InitialModel i := by
  by_contra h
  obtain ⟨f, hf, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  let u := s.subseq f
  have hfu := hf.tendsto_atTop
  have hur : Tendsto u.r atTop atTop := hr.comp hfu
  have huData : ∀ᶠ i in atTop, u.Eligible θ T₁ i := hfu.eventually hdata
  obtain ⟨c, _, ψ, hψ, hlim⟩ := ratioSubsequence (populationRatio_mem hur huData)
  let v := u.subseq ψ
  have hvt := hψ.tendsto_atTop
  exact contradiction_diverging (s := v) (inequalityIP_small hIP) hθ (by linarith)
    (hur.comp hvt) ((hlambda.comp hfu).comp hvt) (hvt.eventually huData)
    hlim ((hd.comp hfu).comp hvt) (fun i => hbad (ψ i))

end Bounded45
