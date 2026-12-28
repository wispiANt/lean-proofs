module

public import BoundProof.Bounded45.FixedExceptions
public import BoundProof.Bounded45.SequenceLocalisation
public import BoundProof.Bounded45.RoundedBlock

@[expose] public section

/-! Recover an exact model from the rounded fixed-deficit weight systems. -/

namespace Bounded45

open Filter Finset First45 FranklLarge
open scoped Topology BigOperators

private theorem fixedRank_positive {s : FamilySequence} {θ T c L : ℝ} {d K : ℕ}
    (hc₁ : 1 ≤ c) (hL : 0 < L) (hK : c * (K + L) < d)
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T i) (hc : Tendsto s.populationRatio atTop (𝓝 c))
    (hd : ∀ᶠ i in atTop, s.d i = d) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop,
      b * (s.n i).choose (s.d i) ≤
        ((rk (s.n i) (s.d i) (s.n i - s.blockSize K i) K).card : ℝ) := by
  have hKd := fixedCandidate_lt hc₁ hL hK.le
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn := population_tendsto hr hdata
  have hnR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  let p : ℝ := c * (K + L) / d
  have hp : p < 1 := (div_lt_one hdpos).mpr hK
  have hp₀ : 0 < p := by dsimp [p]; positivity
  have hpos : 0 < d := by omega
  have hinv : Tendsto (fun i => (1 : ℝ) / s.d i) atTop (𝓝 (1 / (d : ℝ))) :=
    tendsto_const_nhds.congr' (hd.mono fun i hi => by simp only [hi])
  have hmp : Tendsto (fun i => (s.blockSize K i : ℝ) / s.n i) atTop (𝓝 p) := by
    convert blockFraction_tendsto hr hlambda hc hinv (hd.mono fun _ hi => hi ▸ hpos) using 2
    dsimp [p]
    ring
  have hm : Tendsto (s.blockSize K) atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [tendsto_atTop.1 hr (100 * B), hdata] with i hri hi
    have ht := hi.1
    unfold FamilySequence.blockSize
    omega
  have hfeas : ∀ᶠ i in atTop, s.blockSize K i ≤ s.n i := by
    filter_upwards [hmp.eventually_lt_const hp, tendsto_atTop.1 hn 1] with i hi hni
    have hn0 : (0 : ℝ) < s.n i := by exact_mod_cast (show 0 < s.n i by omega)
    exact_mod_cast (div_lt_one hn0).mp hi |>.le
  have hrest : Tendsto (fun i => s.n i - s.blockSize K i) atTop atTop := by
    have hfrac : Tendsto (fun i => 1 - (s.blockSize K i : ℝ) / s.n i) atTop (𝓝 (1 - p)) :=
      tendsto_const_nhds.sub hmp
    have hreal : Tendsto (fun i => ((s.n i - s.blockSize K i : ℕ) : ℝ)) atTop atTop := by
      apply (hnR.atTop_mul_pos (sub_pos.mpr hp) hfrac).congr'
      filter_upwards [hfeas, tendsto_atTop.1 hn 1] with i hi hni
      have he : (s.n i : ℝ) ≠ 0 := by exact_mod_cast (show s.n i ≠ 0 by omega)
      simp only [Function.comp_apply]
      rw [Nat.cast_sub hi, mul_sub, mul_one, mul_div_cancel₀ _ he]
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [tendsto_atTop.1 hreal (B : ℝ)] with i hi
    exact_mod_cast hi
  have hlim := fixedRank_tendsto hm hrest hn hnR hfeas hmp d K hKd.le
  have hV : 0 < (d.choose K : ℝ) * p ^ K * (1 - p) ^ (d - K) := by
    have hcpos : (0 : ℝ) < d.choose K := by exact_mod_cast Nat.choose_pos hKd.le
    positivity
  refine ⟨(d.choose K : ℝ) * p ^ K * (1 - p) ^ (d - K) / 2, by positivity, ?_⟩
  filter_upwards [hfeas, hd, hlim.eventually_const_le (show
    (d.choose K : ℝ) * p ^ K * (1 - p) ^ (d - K) / 2 <
      (d.choose K : ℝ) * p ^ K * (1 - p) ^ (d - K) by linarith)] with i hi hdi hb
  rw [hdi, rank_card hi hKd.le, Nat.cast_mul]
  have hnpos : (0 : ℝ) < (s.n i).choose d := by
    exact_mod_cast Nat.choose_pos (hdi ▸ Nat.sub_le (s.n i) (s.k i) : d ≤ s.n i)
  exact (le_div_iff₀ hnpos).1 hb

/-- When the rounded systems approach a viable rank, Theorem R gives the
exact initial model. This step is shared by the two deficit regimes. -/
theorem initialModel_of_rounding {s : FamilySequence} {θ T c L : ℝ} {K : ℕ}
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T i) (hc : Tendsto s.populationRatio atTop (𝓝 c))
    (hGap : ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 4 ∧
      ∀ᶠ i in atTop, RankGap α (s.r i) (s.t i) (s.n i - s.t i) (s.d i) K ∧
        (s.d i : ℝ) - K ≤ 3 / 5 * ((s.n i : ℝ) - (s.blockSize K i : ℝ)))
    (hRank : ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop,
      b * (s.n i).choose (s.d i) ≤
        ((rk (s.n i) (s.d i) (s.n i - s.blockSize K i) K).card : ℝ))
    (w : ℕ → ℕ → ℝ) (hw : ∀ i, Monotone (w i)) (G : ℕ → Finset (Finset ℕ))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hweights : ∀ᶠ i in atTop, ∀ X ∈ G i,
      (∑ x ∈ X, w i x) ≤ ((∑ x ∈ range (s.n i), w i x) - s.t i) / s.r i + ε i)
    (hmiss : ∀ᶠ i in atTop, (((s.mirrored i) \ G i).card : ℝ) ≤
      2 * ε i * (s.n i).choose (s.d i))
    (htotal : Tendsto (fun i => (∑ x ∈ range (s.n i), w i x) / s.r i) atTop (𝓝 (K + L)))
    (hloss : Tendsto (fun i => roundingError (w i) (range (s.n i)) / s.r i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, s.InitialModel i := by
  obtain ⟨α, hα, hα₄, hgap⟩ := hGap
  obtain ⟨δ, hδ, r₀, hrec⟩ := initialModel_of_denseRank α hα hα₄
  obtain ⟨b, hb, hrank⟩ := hRank
  let U i := range (s.n i)
  let m' i := ((U i).filter fun x => 1 / 2 ≤ w i x).card
  let m i := s.blockSize K i
  let e i := roundingError (w i) (U i) / s.r i
  have hrounded : Tendsto (fun i => (m' i : ℝ) / s.r i) atTop (𝓝 (K + L)) := by
    have hbound : ∀ i, |(m' i : ℝ) / s.r i - (∑ x ∈ U i, w i x) / s.r i| ≤ e i := by
      intro i
      rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (s.r i) : (0 : ℝ) ≤ s.r i), abs_sub_comm]
      exact div_le_div_of_nonneg_right (roundedSize_error_le (U i) (w i)) (Nat.cast_nonneg _)
    have hErr : Tendsto (fun i => (m' i : ℝ) / s.r i - (∑ x ∈ U i, w i x) / s.r i) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      · simpa only [neg_zero] using hloss.neg
      · exact hloss
      · exact fun i => (abs_le.mp (hbound i)).1
      · exact fun i => (abs_le.mp (hbound i)).2
    simpa only [U, sub_add_cancel, zero_add] using hErr.add htotal
  have hm := blockSize_div_r hr hlambda K
  have hdev : Tendsto (fun i => |(m' i : ℝ) / s.r i - (m i : ℝ) / s.r i|) atTop (𝓝 0) := by
    simpa only [m, add_comm L (K : ℝ), sub_self, abs_zero] using (hrounded.sub hm).abs
  have hgaplimit : Tendsto (fun i => (m' i : ℝ) / s.r i - s.lambdaRatio i + e i + ε i + 1 / 10)
      atTop (𝓝 ((K : ℝ) + 1 / 10)) := by
    simpa only [e, add_sub_cancel_right, add_zero] using
      ((((hrounded.sub hlambda).add hloss).add hε).add_const (1 / 10 : ℝ))
  have htiny : Tendsto (fun i => 2 * ε i + s.populationRatio i *
      (e i / (1 / 10) + |(m' i : ℝ) / s.r i - (m i : ℝ) / s.r i|)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div, add_zero, e] using
      (hε.const_mul 2).add (hc.mul ((hloss.div_const (1 / 10)).add hdev))
  filter_upwards [hdata, hgap, hrank, hweights, hmiss, tendsto_atTop.1 hr (max 4 r₀),
    hgaplimit.eventually_lt_const (show (K : ℝ) + 1 / 10 < K + 1 by linarith),
    htiny.eventually_le_const (mul_pos hδ hb)] with i hi hgi hri hwi hmi hr₀' hgap' hsmall
  have hr₄ := (le_max_left _ _).trans hr₀'
  have hrr : 0 < s.r i := by omega
  have hrrR : (0 : ℝ) < s.r i := by exact_mod_cast hrr
  have ht : s.t i ≤ s.n i := by have := hi.2.2.2.1; have := hi.2.2.1; omega
  have hPm : m i < s.n i := by have := hgi.1.rank_lt; dsimp [m, FamilySequence.blockSize]; omega
  have hFam : Fam (s.r i) (s.t i) (s.n i) (s.d i) (s.mirrored i) :=
    fam_co ht hi.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.1
  have hsub : s.mirrored i ⊆ (range (s.n i)).powersetCard (s.d i) :=
    fun X hX => mem_powersetCard.mpr ⟨hFam.sub X hX, hFam.card X hX⟩
  have hnear := nearModel_of_rounding hrr (by norm_num : (0 : ℝ) < 1 / 10)
    (Nat.sub_le _ _) hPm.le (hw i) hsub hwi
    (by simpa only [m', U, e, FamilySequence.lambdaRatio, sub_div] using hgap')
  let B := model (s.n i) (s.d i) (s.n i - m i) K
  let R := rk (s.n i) (s.d i) (s.n i - m i) K
  have hcoef :
      (s.d i : ℝ) / s.n i * roundingError (w i) (U i) / (1 / 10) +
        (s.d i : ℝ) * |(m' i : ℝ) - m i| / s.n i =
      s.populationRatio i * (e i / (1 / 10) +
        |(m' i : ℝ) / s.r i - (m i : ℝ) / s.r i|) := by
    rw [← sub_div, abs_div, abs_of_pos hrrR]
    by_cases hn : (s.n i : ℝ) = 0
    · simp [FamilySequence.populationRatio, hn]
    · simp only [FamilySequence.populationRatio, e]
      field_simp

  change (((s.mirrored i) \ B).card : ℝ) ≤ _ at hnear
  change (((s.mirrored i) \ B).card : ℝ) ≤
    (((s.mirrored i) \ G i).card : ℝ) +
      ((s.d i : ℝ) / s.n i * roundingError (w i) (U i) / (1 / 10) +
        (s.d i : ℝ) * |(m' i : ℝ) - m i| / s.n i) * (s.n i).choose (s.d i) at hnear
  rw [hcoef] at hnear
  have hclose : (((s.mirrored i) \ B).card : ℝ) ≤ δ * R.card := by
    have hz := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg ((s.n i).choose (s.d i)))
    have hz' := mul_le_mul_of_nonneg_left hri hδ.le
    dsimp only [R] at *
    nlinarith only [hnear, hmi, hz, hz']
  let bf := frankl (s.k i) K (initial (s.n i) (m i))
  let rkf := rankSets (s.k i) K (initial (s.n i) (m i))
  have hbf : bf.image (co (n := s.n i)) = B := image_model hi.2.2.1 hPm.le
  have hrkf : rkf.image (co (n := s.n i)) = R := image_rank hi.2.2.1 hPm.le
  have hcmp : bf.card ≤ (s.F i).card := hi.2.2.2.2.2.2.2.2 K hPm.le
  have hcmp' : B.card ≤ (s.mirrored i).card := by
    rw [← hbf, FamilySequence.mirrored, card_image_of_injective _ co_inj,
      card_image_of_injective _ co_inj]
    exact hcmp
  have hRB : R ⊆ B := fun X hX => by
    obtain ⟨hs, hd, hj⟩ := mem_rk.mp hX
    exact mem_model.mpr ⟨hs, hd, hj.le⟩
  have hdensity := rankDensity_of_oneSided hcmp' hRB hclose
  rw [← hrkf, FamilySequence.mirrored, ← image_inter (s.F i) rkf co_inj,
    card_image_of_injective _ co_inj, card_image_of_injective _ co_inj] at hdensity
  have hkd : s.k i + s.d i = s.n i := by have := hi.2.2.1; dsimp [FamilySequence.d]; omega
  have hKdi : K < s.d i := by
    have hg := hgi.1.rank_le
    have hnrd := hi.2.1
    have ht₀ : 0 < s.t i := by have := hi.1; omega
    by_contra! he
    have he' : K = s.d i := le_antisymm hg he
    dsimp [m, FamilySequence.blockSize] at hPm
    rw [he'] at hPm
    omega
  have hleft := hgi.1.left
  have hright := hgi.1.right
  rw [Nat.cast_sub ht] at hright
  have hext : ((s.n i : ℝ) - s.t i - (s.r i : ℝ) * K) = (s.n i : ℝ) - (m i : ℝ) := by
    dsimp [m, FamilySequence.blockSize]
    push_cast
    ring
  rw [hext] at hright
  refine ⟨K, hPm.le, hrec (s.r i) (s.t i) (s.k i) (s.d i) (s.n i) K
    ((le_max_right 4 r₀).trans hr₀') hi.1 hkd hKdi hPm ?_ ?_ ?_
    (s.F i) hi.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.1 hcmp hdensity⟩
  · exact hleft
  · simpa only [m, FamilySequence.blockSize, Nat.cast_add, Nat.cast_mul] using hright
  · simpa only [m, FamilySequence.blockSize, Nat.cast_add, Nat.cast_mul] using hgi.2


/-- The fixed-deficit instance of the recovery step. -/
theorem initialModel_of_fixed_rounding {s : FamilySequence} {θ T c L : ℝ} {d K : ℕ}
    (hc₁ : 1 ≤ c) (hL : 0 < L) (hK : c * (K + L) < d)
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T i) (hc : Tendsto s.populationRatio atTop (𝓝 c))
    (hd : ∀ᶠ i in atTop, s.d i = d)
    (w : ℕ → ℕ → ℝ) (hw : ∀ i, Monotone (w i)) (G : ℕ → Finset (Finset ℕ))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hweights : ∀ᶠ i in atTop, ∀ X ∈ G i,
      (∑ x ∈ X, w i x) ≤ ((∑ x ∈ range (s.n i), w i x) - s.t i) / s.r i + ε i)
    (hmiss : ∀ᶠ i in atTop, (((s.mirrored i) \ G i).card : ℝ) ≤
      2 * ε i * (s.n i).choose (s.d i))
    (htotal : Tendsto (fun i => (∑ x ∈ range (s.n i), w i x) / s.r i) atTop (𝓝 (K + L)))
    (hloss : Tendsto (fun i => roundingError (w i) (range (s.n i)) / s.r i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, s.InitialModel i := by
  exact initialModel_of_rounding hr hlambda hdata hc
    (fixedRankGaps hc₁ hL hK hr hlambda hdata hc hd)
    (fixedRank_positive hc₁ hL hK hr hlambda hdata hc hd) w hw G hε hweights hmiss htotal hloss

end Bounded45
