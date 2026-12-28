module

public import Joined.Local.Sequence

@[expose] public section

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong WindowMean WindowLocal Window.Pairs
open scoped Topology BigOperators Pointwise

namespace WindowJoin

/-- All outcomes of the design are equally likely. -/
def EvenMass {a : Parameters} {b : Split a} (D : Design b) : Prop :=
  ∀ x y : D.Outcome, D.mass x = D.mass y

theorem evenMass_of_one {a : Parameters} {b : Split a} (D : Design b) (hw : ∀ x, D.w x = 1)
    (hv : ∀ y, D.v y = 1) : EvenMass D := by
  intro x y
  simp only [Design.mass, nodeDesignMass, hw, hv, prod_const_one]

/-- (33.2) with the gain, for uniform designs. -/
def UniformGain (s : Sequence) (K : ℕ → ℕ) (p : (i : ℕ) → PrecisionScore (s.params i).n) :
    Prop :=
  ∃ A C H₁ κ δ₁ : ℝ, 0 < A ∧ 0 < κ ∧ 0 < δ₁ ∧ δ₁ ≤ 1/20 ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → 12000 < Q → Even Q → ∃ β d : ℝ, 0 < β ∧ ∀ η : ℝ, 0 < η →
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      ∃ (X : Parts b) (D : Design b), EvenMass D ∧ ScoreFacts b (s.family i) (p i) C ∧
        D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ ∧
      ∃ (t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C,H₁,d⟩) (G : RowVertex → D.Outcome → ℝ),
        t.Good ∧ (∀ j ∈ t.leaves, j.1.card = 2 → t.IsGain j (G j)) ∧
        meanFactor b (p i) * (testMean b (s.family i) (p i) Q δ + 0) + κ * t.totalGain G ≤
          (A / (δ^2 * (Q : ℝ)^9) + A * δ + η) * (p i).budget b + 12 / Q

/-- The statement on the leaves with the gain, for uniform designs. -/
def UniformStep (s : Sequence) (K : ℕ → ℕ) (p : (i : ℕ) → PrecisionScore (s.params i).n) :
    Prop :=
  ∀ H₁ C : ℝ, 0 ≤ H₁ → 1 ≤ C → ∃ A₂ δ₁ κ : ℝ, 0 < A₂ ∧ 0 < δ₁ ∧ δ₁ ≤ 1/20 ∧ 0 < κ ∧
  ∀ δ, 0 < δ → δ < δ₁ → ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → 12000 < Q → Even Q →
  ∃ β d T₀ : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 ≤ T₀ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    ∀ X : Parts b, ScoreFacts b (s.family i) (p i) C →
    ∃ D : Design b, EvenMass D ∧ D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ ∧
    ∀ t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C,H₁,d⟩, t.Good →
      ∃ G : RowVertex → D.Outcome → ℝ, (∀ j ∈ t.leaves, j.1.card = 2 → t.IsGain j (G j)) ∧
      LeafGoals t T₀ (meanFactor b (p i) * (testMean b (s.family i) (p i) Q δ + 0) +
        κ * t.totalGain G) ((A₂*δ + η)*(p i).budget b)

/-- (33.2) with the gain from the leaf statement with the gain. -/
theorem uniformGain_of_step {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    (hl : UniformStep s K p) : UniformGain s K p := by
  obtain ⟨A₁,H₁,C,hA₁,hH,hC,htree⟩ := tree_bound h.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.1
  obtain ⟨A₂,δ₁,κ,hA₂,hδ₁,hδ₁',hκ,hl⟩ := hl H₁ C hH hC
  refine ⟨A₁+A₂,C,H₁,κ,δ₁,by positivity,hκ,hδ₁,hδ₁',?_⟩
  intro δ hδ hδ'
  obtain ⟨Q₀,hl⟩ := hl δ hδ hδ'
  refine ⟨Q₀,?_⟩
  intro Q hQ hQ' he
  obtain ⟨β,d,T₀,hβ,hβ',hT,hl⟩ := hl Q hQ hQ' he
  refine ⟨β,d,hβ,fun η hη => ?_⟩
  obtain ⟨C',-,hbud⟩ := budget_le_slope h
  filter_upwards [hl (η/2) (by positivity), hbud,
    htree Q β δ d T₀ (by omega) he hβ hβ' hδ (hδ'.trans_le hδ₁') hT (η/2) (by positivity)]
    with i hl hb ht b
  obtain ⟨X,hX,ht⟩ := ht
  obtain ⟨D,hu₀,hD,hl⟩ := hl X hX
  obtain ⟨t,hg,ht⟩ := ht D hD
  obtain ⟨G,hG,g₁,g₂,u,hu,hu',h₁,h₂,hle⟩ := hl t hg
  refine ⟨X,D,hu₀,hX,hD,t,G,hg,hG,?_⟩
  have e₁ := mul_le_mul_of_nonneg_left (ht g₁ h₁) (sub_nonneg.mpr hu')
  have e₂ := mul_le_mul_of_nonneg_left (ht g₂ h₂) hu
  refine hle.trans ((add_le_add_left (add_le_add e₁ e₂) _).trans ?_)
  have hB : 0 ≤ (p i).budget b := by linarith [hb.1]
  have hq : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have h₃ : 0 ≤ A₂/(δ^2*(Q:ℝ)^9)*(p i).budget b := by positivity
  have h₄ : 0 ≤ A₁*δ*(p i).budget b := by positivity
  rw [add_div]
  linarith only [h₃,h₄]

/-- With zero shift the averaged gain tends to zero in the marked case: for every `η` some
fixed `δ` and `Q` have averaged gain at most `η` eventually. This is 33.3 and 33.4(b). -/
theorem uniform_gain_small {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    (hc : Tendsto (slopeCost s K p) atTop (𝓝 0)) (hg : UniformGain s K p) :
    ∃ C H₁ : ℝ, ∀ η : ℝ, 0 < η → ∃ (δ β d : ℝ) (Q : ℕ), 0 < δ ∧ δ < 1/20 ∧ 12000 < Q ∧ Even Q ∧
      0 < β ∧ ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      ∃ (X : Parts b) (D : Design b), EvenMass D ∧ ScoreFacts b (s.family i) (p i) C ∧
        D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ ∧
      ∃ (t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C,H₁,d⟩) (G : RowVertex → D.Outcome → ℝ),
        t.Good ∧ (∀ j ∈ t.leaves, j.1.card = 2 → t.IsGain j (G j)) ∧ t.totalGain G ≤ η := by
  obtain ⟨A,C,H₁,κ,δ₁,hA,hκ,hδ₁,hδ₁',hg⟩ := hg
  obtain ⟨C₀,hC₀,hbud⟩ := budget_le_slope h
  refine ⟨C,H₁,fun η hη => ?_⟩
  have hC₀' : 0 < C₀ := by linarith
  set ζ := κ*η/(13*C₀) with hζdef
  have hζ : 0 < ζ := by positivity
  have hζη : 13*C₀*ζ = κ*η := by rw [hζdef]; field_simp
  set δ := min (δ₁/2) (ζ/A)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδδ : δ < δ₁ := (min_le_left _ _).trans_lt (by linarith)
  have hAδ : A*δ ≤ ζ := by
    have := mul_le_mul_of_nonneg_left (min_le_right (δ₁/2) (ζ/A)) hA.le
    rwa [mul_div_cancel₀ _ hA.ne'] at this
  obtain ⟨Q₀,hg⟩ := hg δ hδ hδδ
  obtain ⟨n₁,hn₁⟩ := exists_nat_ge (12/ζ + A/(δ^2*ζ))
  set Q := 2*(Q₀+n₁+12001)
  have hQn : (12/ζ + A/(δ^2*ζ)) ≤ (Q:ℝ) := hn₁.trans (by exact_mod_cast (show n₁ ≤ Q by omega))
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQ0 : (0:ℝ) < Q := by linarith
  have hq₁ : 12/(Q:ℝ) ≤ ζ := by
    rw [div_le_iff₀ hQ0]
    have h1 : 12/ζ ≤ Q := by linarith [show 0 ≤ A/(δ^2*ζ) by positivity]
    rw [div_le_iff₀ hζ] at h1; linarith
  have hq₂ : A/(δ^2*(Q:ℝ)^9) ≤ ζ := by
    have h1 : A/(δ^2*ζ) ≤ Q := by linarith [show 0 ≤ 12/ζ by positivity]
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    refine h1.trans ?_
    have h2 : (Q:ℝ) ≤ (Q:ℝ)^9 := le_self_pow₀ hQ1 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ δ^2*ζ by positivity)
    linarith
  obtain ⟨β,d,hβ,hg⟩ := hg Q (by omega) (by omega) ⟨Q₀+n₁+12001,by omega⟩
  have hδ20 : δ < 1/20 := hδδ.trans_le hδ₁'
  refine ⟨δ,β,d,Q,hδ,hδ20,by omega,⟨Q₀+n₁+12001,by omega⟩,hβ,?_⟩
  obtain ⟨_,-,hF⟩ := long_facts h
  filter_upwards [hg ζ hζ, hbud, test_mean_lower h (by omega : 0 < Q) hδ hδ20 ζ hζ, hF (1/12) (by norm_num),
    hc.eventually (gt_mem_nhds hζ), hc.eventually (gt_mem_nhds one_pos),
    location_cStar_bounds h.1 h.2.2.1 h.2.2.2.2.1]
    with i hg hb hlow hF hs hs₁ hcs b
  obtain ⟨X,D,hu₀,hX,hD,t,G,ht,hG,hle⟩ := hg
  refine ⟨X,D,hu₀,hX,hD,t,G,ht,hG,?_⟩
  obtain ⟨hB1,hB2⟩ := hb
  have hsl : 0 ≤ slopeCost s K p i := mul_nonneg hF.alpha_pos.le (sq_nonneg _)
  have hB3 : (p i).budget b ≤ 2*C₀ := by nlinarith only [hB2,hs₁,hC₀']
  have hm0 : 0 ≤ meanFactor b (p i) := Real.sqrt_nonneg _
  have hm2 : meanFactor b (p i) ≤ 2 := by
    unfold meanFactor
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    have hK : (0:ℝ) < b.K := lt_of_lt_of_le one_pos hF.K_pos
    have h1 : (1 - 1/((s.params i).r:ℝ))*(p i).scale^2/b.K ≤ 1/12 := by
      rw [div_le_iff₀ hK]
      have h2 : (1 - 1/((s.params i).r:ℝ)) ≤ 1 := by
        linarith [show 0 ≤ 1/((s.params i).r:ℝ) by positivity]
      exact (mul_le_of_le_one_left (sq_nonneg _) h2).trans hF.scale_le
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ b.cStar by linarith [hcs.1])
    linarith [hcs.2]
  have h1 : -(2*(ζ+ζ*(2*C₀))) ≤ meanFactor b (p i) * (testMean b (s.family i) (p i) Q δ + 0) := by
    have h2 : -(ζ+ζ*(2*C₀)) ≤ testMean b (s.family i) (p i) Q δ + 0 := by
      have := mul_le_mul_of_nonneg_left hB3 hζ.le
      have hlow' : -slopeCost s K p i - ζ*(p i).budget b ≤ testMean b (s.family i) (p i) Q δ := hlow
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hm0
    have h4 := mul_le_mul_of_nonneg_right hm2 (show 0 ≤ ζ+ζ*(2*C₀) by positivity)
    linarith
  have h5 : (A/(δ^2*(Q:ℝ)^9) + A*δ + ζ)*(p i).budget b ≤ 3*ζ*(2*C₀) :=
    mul_le_mul (by linarith) hB3 (by linarith) (by positivity)
  have h6 : κ*t.totalGain G ≤ κ*η := by
    rw [← hζη]
    have h7 : ζ ≤ ζ*C₀ := le_mul_of_one_le_right hζ.le hC₀
    linarith only [hle,h1,h5,hq₁,h7]
  exact le_of_mul_le_mul_left h6 hκ

open Classical in
/-- **(33.3), (33.4)(b) in the form of the first stop.** If the averaged gain is small, some pair of rows
with the same number of designated labels has gain at most `ε` in the sense of `trialGain`, outside a
set of outcomes of mass at most `ε`. The weight has values in `[0,2]` and is at least `exp (-256)` on
`[-4,4]`. -/
theorem uniform_pair_small {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    (hc : Tendsto (slopeCost s K p) atTop (𝓝 0)) (hg : UniformGain s K p) :
    ∃ C H₁ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ (δ β d : ℝ) (Q : ℕ), 0 < δ ∧ δ < 1/20 ∧ 12000 < Q ∧ Even Q ∧
      0 < β ∧ ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      ∃ (X : Parts b) (D : Design b), EvenMass D ∧ ScoreFacts b (s.family i) (p i) C ∧
        D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ ∧
      ∃ t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C,H₁,d⟩, t.Good ∧
        (∀ x y, leafWeight t x y ∈ Set.Icc (0:ℝ) 2 ∧
          (|y| ≤ 4 → Real.exp (-256) ≤ leafWeight t x y)) ∧
      ∃ j ∈ t.leaves, j.1.card = 2 ∧ ∃ i₁ ∈ j.1, ∃ i₂ ∈ j.1, i₁ ≠ i₂ ∧ ∃ z ≤ b.g,
        (t.recipients {i₁}).card = z ∧ (t.recipients {i₂}).card = z ∧
        ∑ x with ∃ N ≤ lowClip b + lowClip b, ε < leafGain t z i₁ i₂ N x, D.mass x ≤ ε := by
  obtain ⟨C, H₁, hg⟩ := uniform_gain_small h hc hg
  refine ⟨C, H₁, fun ε hε => ?_⟩
  obtain ⟨δ, β, d, Q, hδ, hδ', hQ, he, hβ, hg⟩ := hg (ε^2/4) (by positivity)
  refine ⟨δ, β, d, Q, hδ, hδ', hQ, he, hβ, ?_⟩
  obtain ⟨_, -, hF⟩ := long_facts h
  filter_upwards [hg, hF (1/96) (by norm_num), h.1.2.1.eventually_ge_atTop (20*Q),
    location_cStar_bounds h.1 h.2.2.1 h.2.2.2.2.1] with i hg hF hr hcs b
  obtain ⟨X, D, hu₀, hX, hD, t, G, ht, hG, hη⟩ := hg
  have hP : 0 < b.P := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos hF.K_pos)
  have hr' : 20*Q ≤ (s.params i).r := by exact_mod_cast hr
  have hr1 : (240000:ℝ) ≤ (s.params i).r := by exact_mod_cast (show 240000 ≤ (s.params i).r by omega)
  refine ⟨X, D, hu₀, hX, hD, t, ht, fun x y => ?_, ?_⟩
  · refine contrast_weight_bounds ?_ ?_ ?_ ?_ ?_ y
    · exact one_div_nonneg.mpr (by linarith)
    · rw [div_le_one (by linarith)]; linarith
    · linarith [hcs.1]
    · linarith [hcs.2]
    · have hin : univ.map (t.σ x.1) ⊆ initialSegment (s.params i).n b.m := by
        rw [ht.map_σ, ← X.map_φ]; exact map_subset_map.mpr (subset_univ _)
      have hout : univ.map (t.τ x.2) ⊆ (initialSegment (s.params i).n b.m)ᶜ := by
        rw [ht.map_τ, ← X.map_ψ]; exact map_subset_map.mpr (subset_univ _)
      have hC : 0 ≤ C := (abs_nonneg _).trans (hX.bound (t.σ x.1 ⟨0, ?_⟩))
      · refine (node_variance_le (t.σ x.1) (t.τ x.2) _ hin hout (p i).coeff hX.inside hX.outside
          (by linarith : (1:ℝ) ≤ (s.params i).r) hP hC hX.bound hX.energy).trans ?_
        have hK : b.P^2 = K i := Real.sq_sqrt (Nat.cast_nonneg _)
        rw [hK, div_le_iff₀ (lt_of_lt_of_le one_pos hF.K_pos)]
        exact hF.scale_le
      · have h1 : (s.params i).r * b.K ≤ D.Aᶜ.card := ht.scales.2.2.2.2.1
        have h2 : (1:ℝ) ≤ K i := hF.K_pos
        have h3 : 1 ≤ b.K := by exact_mod_cast h2
        exact lt_of_lt_of_le (Nat.mul_pos (by omega) h3) h1
  · obtain ⟨j, hj, hj2, i₁, h1, i₂, h2, hne, z, hz, hz₁, hz₂, hle⟩ := choose_pair ht hP
      (show 0 < Q by omega) (by omega) ((Nat.le_div_iff_mul_le (show 0 < Q by omega)).mpr hr') hG hη hε
    refine ⟨j, hj, hj2, i₁, h1, i₂, h2, hne, z, hz, hz₁, hz₂, hle.trans (le_of_eq ?_)⟩
    field_simp

theorem uniform_pair_data {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    (hc : Tendsto (slopeCost s K p) atTop (𝓝 0)) (hg : UniformGain s K p) :
    ∃ C H₁ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ (Q : ℕ) (δ : ℝ), 0 < Q ∧ 0 < δ ∧ δ < 1/20 ∧
      ∀ᶠ i in atTop, ∃ E : PairData (s.params i) (Split.pure (s.params i) (K i)) (s.family i) (p i) C H₁ ε,
        E.Q = Q ∧ E.δ = δ ∧ EvenMass E.D := by
  classical
  obtain ⟨C, H₁, hP⟩ := uniform_pair_small h hc hg
  refine ⟨C, H₁, fun ε hε => ?_⟩
  obtain ⟨δ, β, d, Q, hδ, hδ', hQ, he, hβ, hP⟩ := hP ε hε
  refine ⟨Q, δ, by omega, hδ, hδ', ?_⟩
  filter_upwards [hP] with i hP
  obtain ⟨X, D, hu₀, hX, hD, t, ht, hw, j, hj, hj2, i₁, h1, i₂, h2, hne, z, -, hz₁, hz₂, hle⟩ := hP
  refine ⟨⟨Q, δ, β, d, X, D, t, j, i₁, i₂, z, univ.filter fun x => ∃ N ≤ _, ε < leafGain t z i₁ i₂ N x,
    hQ, he, hδ, hδ', hβ, hX, hD, ht, hj, hj2, h1, h2, hne, ?_, hz₁, hz₂, fun x => ⟨?_, ?_⟩, hw,
    ht.mass_nonneg, ht.mass_one, hle, fun x hx N hN => ?_⟩,
    rfl, rfl, hu₀⟩
  · rw [← hz₁]; exact ((ht.pools j hj).1 i₁ h1).1
  · have := leafTests_valid ht hX hj h1 x
    rwa [hz₁] at this
  · have := leafTests_valid ht hX hj h2 x
    rwa [hz₂] at this
  · by_contra hn
    exact hx (mem_filter.mpr ⟨mem_univ _, N, hN, not_le.mp hn⟩)

end WindowJoin
