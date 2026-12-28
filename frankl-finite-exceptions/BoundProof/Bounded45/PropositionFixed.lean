module

public import BoundProof.Bounded45.InputUniverses
public import BoundProof.Bounded45.Assemble
public import BoundProof.Bounded45.SequenceWeights
public import BoundProof.Bounded45.FixedEmpiricalLimit
public import BoundProof.Bounded45.FixedRankRecovery

@[expose] public section

/-! Proposition 6.1 with fixed deficit, conditional on (I). -/

namespace Bounded45

open Filter Finset First45
open scoped Topology BigOperators

set_option maxHeartbeats 1000000 in
private theorem contradiction_fixed {s : FamilySequence} {θ T c L : ℝ} {d : ℕ}
    (hI : InequalityI.{0}) (hc₁ : 1 ≤ c) (hL : 0 < L)
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T i)
    (hc : Tendsto s.populationRatio atTop (𝓝 c))
    (hd : ∀ᶠ i in atTop, s.d i = d) (hbad : ∀ i, ¬ s.InitialModel i) : False := by
  let V := Chord.V d c L
  have hV : 0 < V := (fixedBenchmark_lower hc₁ hL hr hlambda hdata hc hd).1
  have hdpos : 1 ≤ d := by
    have hcap := fixedCapacity hc₁ hr hlambda hdata hc hd
    have hlc : 0 < c * L := mul_pos (by linarith) hL
    exact_mod_cast (show (1 : ℝ) ≤ d by linarith)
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
  have hchoose (j : ℕ) : ∃ i ≥ j, s.d i = d ∧ 4 ≤ s.r i ∧ 0 < s.n i ∧ s.Eligible θ T i ∧
      ∃ G ⊆ s.mirrored i, ∃ w : ℕ → ℝ, Monotone w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
        (((s.mirrored i) \ G).card : ℝ) ≤ ε j * (s.n i).choose (s.d i) ∧
        (V - 2 * ε j) * (s.n i).choose (s.d i) ≤ (G.card : ℝ) ∧
        ∀ X ∈ G, (∑ x ∈ X, w x) ≤ ((∑ x ∈ range (s.n i), w x) - s.t i) / s.r i + ε j := by
    have h := fixed_eventually_weights hc₁ hL (hε j) (hεV j) hr hlambda hd hdata hc
    refine Eventually.exists (f := atTop) ?_
    filter_upwards [eventually_ge_atTop j, hd, tendsto_atTop.1 hr 4, tendsto_atTop.1 hn 1,
      hdata, h] with i hij hdi hri hni hi hweights
    exact ⟨hij, hdi, hri, hni, hi, hweights⟩
  choose f hf hdf hrf hnf hdat G hG w hmono hw hmiss hcount htail using hchoose
  have hft : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  let u := s.subseq f
  have hud (i : ℕ) : u.d i = d := hdf i
  have hur : Tendsto u.r atTop atTop := hr.comp hft
  have huc : Tendsto (fun i => (u.r i : ℝ) * d / u.n i) atTop (𝓝 c) := by
    apply (hc.comp hft).congr
    intro i
    change (u.r i : ℝ) * u.d i / u.n i = _
    rw [hud]
  have hulambda : Tendsto u.lambdaRatio atTop (𝓝 L) := hlambda.comp hft
  have huFam (i : ℕ) : Fam (u.r i) (u.t i) (u.n i) (u.d i) (u.mirrored i) := by
    have hi : u.Eligible θ T i := hdat i
    have ht : u.t i ≤ u.n i := by
      have hlarge := hi.2.2.2.1
      have hkn := hi.2.2.1
      have hpos : 4 ≤ u.r i := hrf i
      omega
    exact fam_co ht hi.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.1
  have hupow i : G i ⊆ (range (u.n i)).powersetCard d := by
    intro X hX
    have hX' : X ∈ u.mirrored i := hG i hX
    exact mem_powersetCard.mpr ⟨(huFam i).sub X hX', ((huFam i).card X hX').trans (hud i)⟩
  have hudn i : d ≤ u.n i := hud i ▸ Nat.sub_le (u.n i) (u.k i)
  have huCount (i) : (V - 2 * ε i) * (u.n i).choose d ≤ ((G i).card : ℝ) := by
    rw [← hud i]
    exact hcount i
  obtain ⟨K, _, hK, ψ, hψ, htotal, hloss⟩ :=
    fixedEmpiricalLimit (n := u.n) (r := u.r) (t := u.t) hI hc₁ hL hdpos hV hnf (fun i => (by have hi : 4 ≤ u.r i := hrf i; omega)) hudn (hn.comp hft) huc hulambda
      w hw G hupow hεlim huCount htail
  let v := u.subseq ψ
  have hvt := hψ.tendsto_atTop
  have hvc : Tendsto v.populationRatio atTop (𝓝 c) := hc.comp (hft.comp hvt)
  have hvData : ∀ᶠ i in atTop, v.Eligible θ T i := Eventually.of_forall fun i => hdat (ψ i)
  have hvd : ∀ᶠ i in atTop, v.d i = d := Eventually.of_forall fun i => hud (ψ i)
  have hvMiss : ∀ᶠ i in atTop, (((v.mirrored i) \ G (ψ i)).card : ℝ) ≤
      2 * ε (ψ i) * (v.n i).choose (v.d i) := by
    refine Eventually.of_forall fun i => ?_
    have hi := hmiss (ψ i)
    exact hi.trans (mul_le_mul_of_nonneg_right (by linarith [hε (ψ i)])
      (Nat.cast_nonneg _))
  have hmodel := initialModel_of_fixed_rounding (s := v) hc₁ hL hK (hur.comp hvt) (hulambda.comp hvt)
    hvData hvc hvd (w ∘ ψ) (fun i => hmono (ψ i)) (G ∘ ψ) (hεlim.comp hvt)
    (Eventually.of_forall fun i => htail (ψ i)) hvMiss htotal hloss
  obtain ⟨i, hi⟩ := hmodel.exists
  exact hbad (f (ψ i)) hi

/-- Proposition 6.1 for fixed d, with the exact input (I) as a hypothesis. -/
theorem proposition6_1_fixed (hI : InequalityI) (s : FamilySequence)
    (θ T₁ lambda₀ : ℝ) (_hθ : 0 < θ) (hlambda₀ : 1 / 100 ≤ lambda₀)
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 lambda₀))
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T₁ i)
    (d : ℕ) (hd : ∀ᶠ i in atTop, s.d i = d) :
    ∀ᶠ i in atTop, s.InitialModel i := by
  by_contra h
  obtain ⟨f, hf, hbad⟩ := extraction_of_frequently_atTop
    (not_eventually.mp h)
  let u := s.subseq f
  have hfu := hf.tendsto_atTop
  have hur : Tendsto u.r atTop atTop := hr.comp hfu
  have huData : ∀ᶠ i in atTop, u.Eligible θ T₁ i := hfu.eventually hdata
  obtain ⟨c, hc, ψ, hψ, hlim⟩ := ratioSubsequence (populationRatio_mem hur huData)
  let v := u.subseq ψ
  have hvt := hψ.tendsto_atTop
  exact contradiction_fixed (s := v) (inequalityI_small hI) hc.1 (by linarith)
    (hur.comp hvt) ((hlambda.comp hfu).comp hvt) (hvt.eventually huData)
    hlim (hvt.eventually (hfu.eventually hd)) (fun i => hbad (ψ i))

end Bounded45
