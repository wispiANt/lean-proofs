module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Joined.ContrastMixtureJets
public import Joined.GaussianAbsorption
public import Joined.GaussianPair
public import Joined.Mean.Deduction
public import Joined.NodeLeafMoments
public import Joined.NodeLeafSizes
public import Joined.NodePairLaw
public import Joined.NodeVariance
public import Joined.PairDefinitions
public import Joined.PairFiniteInputs
public import Joined.ProfileLiftJets
public import Joined.SmoothShiftTransfer
public import Joined.Trial
public import Joined.TrialCentralSwap
public import Joined.TrialConditionalSecond
public import Joined.TrialDerivativeTest
public import Joined.TrialDesignLoss
public import Joined.TrialDesignMixture
public import Joined.TrialFixedSum
public import Joined.TrialOddTest
public import Joined.TrialPartnerGaussian
public import Joined.TrialRankDifference
public import Joined.TrialRankWeight
public import Joined.TrialRowSampleScale
public import Joined.TrialSamplePair
public import Joined.TrialSignedMarginal

@[expose] public section

/-! (33.2) with its nonnegative gain term for the free experiment of the designs. The gain of
a pair is `Σ_z E p_z(1 - p_z)` for the trial with weight `h_{4c}`, `c = c_*`, on the free labels
of one outcome of the design. `GainInequality` is the statement for §33.5. It follows from the
leaf statement with gain, `GainStep`, and implies `MeanInequality` and gain → 0. -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs
open scoped Topology BigOperators Pointwise

namespace WindowMean

section Trial
variable {m N : ℕ}

/-- The probability that the trial succeeds, on the aggregate of the order `c`. -/
noncomputable def splitProb (s t z : ℤ) (d : TrialOrders (Fin m) (Fin N) →
    TrialOrders (Fin m) (Fin N) → ℤ → ℝ) (X Y : TrialOrders (Fin m) (Fin N) → ℤ)
    (c : TrialOrders (Fin m) (Fin N)) : ℝ :=
  let orders := trialOrdersAt (Fin m) (Fin N) s t
  ∑ o ∈ orders, if decide (z - X (c*o) ≤ Y (c*o)) then
    trialMass orders (fun o => d c o (X (c*o))) o else 0

theorem splitProb_mem (s t z : ℤ) (d : TrialOrders (Fin m) (Fin N) →
    TrialOrders (Fin m) (Fin N) → ℤ → ℝ) (hd : ∀ c o i, 0 ≤ d c o i)
    (X Y : TrialOrders (Fin m) (Fin N) → ℤ) (c : TrialOrders (Fin m) (Fin N)) :
    0 ≤ splitProb s t z d X Y c ∧ splitProb s t z d X Y c ≤ 1 := by
  have h := trial_mass_probability (trialOrdersAt (Fin m) (Fin N) s t)
    (fun o => d c o (X (c*o))) (trial_order_preserves s t).1 fun o _ => hd _ _ _
  unfold splitProb
  refine ⟨sum_nonneg fun o ho => ?_,(sum_le_sum fun o ho => ?_).trans h.2.le⟩
  · split_ifs
    · exact h.1 o ho
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact h.1 o ho

/-- The success probability `p_z` of the trial of two disjoint central rows. -/
noncomputable def trialProb (A₁ A₂ : Row m) (B₁ B₂ : Row N) (c₁ : Fin m → ℝ)
    (c₂ : Fin N → ℝ) (P : ℝ) (weight : ℝ → ℝ) (X Y : ℤ → TrialOrders (Fin m) (Fin N) → ℤ)
    (z : ℤ) (c : TrialOrders (Fin m) (Fin N)) : ℝ :=
  splitProb ((A₁.card : ℤ)+A₂.card+z) ((B₁.card : ℤ)+B₂.card-z) z
    (trialSplitWeight A₁ A₂ B₁ B₂ c₁ c₂ P (fun t w => weight t * w) z) (X z) (Y z) c

theorem trialProb_mem (A₁ A₂ : Row m) (B₁ B₂ : Row N) (c₁ : Fin m → ℝ)
    (c₂ : Fin N → ℝ) {P : ℝ} (hP : 0 < P) {weight : ℝ → ℝ} (hw : ∀ t, 0 ≤ weight t)
    (X Y : ℤ → TrialOrders (Fin m) (Fin N) → ℤ) (z : ℤ) (c : TrialOrders (Fin m) (Fin N)) :
    0 ≤ trialProb A₁ A₂ B₁ B₂ c₁ c₂ P weight X Y z c ∧
      trialProb A₁ A₂ B₁ B₂ c₁ c₂ P weight X Y z c ≤ 1 := by
  refine splitProb_mem _ _ _ _ (fun c o i => ?_) _ _ _
  simp only [trialSplitWeight,trialRankWeight]
  rw [← mul_sub,sub_sub_cancel]
  exact mul_nonneg hP.le (mul_nonneg (hw _) (by positivity))

/-- The gain of two disjoint central rows `(A₁,B₁)`, `(A₂,B₂)` whose cutoffs on the two ends of
the order of an aggregate are `X z`, `Y z`. -/
noncomputable def splitGain (A₁ A₂ : Row m) (B₁ B₂ : Row N) (l h : ℤ) (c₁ : Fin m → ℝ)
    (c₂ : Fin N → ℝ) (P : ℝ) (weight : ℝ → ℝ) (X Y : ℤ → TrialOrders (Fin m) (Fin N) → ℤ) : ℝ :=
  ∑ z ∈ Icc (l+l) (h+h), 𝔼 c, trialProb A₁ A₂ B₁ B₂ c₁ c₂ P weight X Y z c *
    (1 - trialProb A₁ A₂ B₁ B₂ c₁ c₂ P weight X Y z c)

theorem splitGain_nonneg (A₁ A₂ : Row m) (B₁ B₂ : Row N) (l h : ℤ) (c₁ : Fin m → ℝ)
    (c₂ : Fin N → ℝ) {P : ℝ} (hP : 0 < P) {weight : ℝ → ℝ} (hw : ∀ t, 0 ≤ weight t)
    (X Y : ℤ → TrialOrders (Fin m) (Fin N) → ℤ) :
    0 ≤ splitGain A₁ A₂ B₁ B₂ l h c₁ c₂ P weight X Y :=
  sum_nonneg fun z _ => expect_nonneg fun c _ =>
    mul_nonneg (trialProb_mem _ _ _ _ _ _ hP hw _ _ _ _).1
      (sub_nonneg.mpr (trialProb_mem _ _ _ _ _ _ hP hw _ _ _ _).2)

end Trial

variable {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
  {p : PrecisionScore a.n} {k : Constants}

/-- `G x` is the gain of the pair leaf `i` on the free labels of the outcome `x`: two disjoint
central rows of fixed positions, the tests with the repeats of the two rows prescribed, and
the weight `h_{4c}` with the variance of the free labels. -/
def Tree.IsGain (t : Tree D X B p k) (i : RowVertex) (G : D.Outcome → ℝ) : Prop :=
  ∃ (i₁ i₂ : ℕ) (A₁ A₂ : Row (D.Aᶜ.card)) (B₁ B₂ : Row ((univ.map D.label)ᶜ.card)),
    i₁ ∈ i.1 ∧ i₂ ∈ i.1 ∧ i₁ ≠ i₂ ∧ A₁.card = b.K ∧ A₂.card = b.K ∧
    B₁.card + (t.recipients {i₁}).card = b.g ∧ B₂.card + (t.recipients {i₂}).card = b.g ∧
    Disjoint A₁ A₂ ∧ Disjoint B₁ B₂ ∧ ∀ x,
    let l := -((10*k.Q*lowClip b : ℕ) : ℤ)
    let h := (lowClip b : ℤ)
    let test (j : ℕ) := nodeTrial (t.σ x.1) (t.τ x.2) (t.slots {j} x) (10*k.Q*lowClip b) t.rows
    ∃ U V : ℤ → TrialOrders (Fin (D.Aᶜ.card)) (Fin ((univ.map D.label)ᶜ.card)) → ℤ,
      (∀ z ∈ Icc (l+l) (h+h), TrialReads A₁ B₁ true l h ((A₁.card : ℤ)+A₂.card+z)
        ((B₁.card : ℤ)+B₂.card-z) (test i₁) (U z)) ∧
      (∀ z ∈ Icc (l+l) (h+h), TrialReads A₂ B₂ false l h ((A₁.card : ℤ)+A₂.card+z)
        ((B₁.card : ℤ)+B₂.card-z) (test i₂) (V z)) ∧
      G x = splitGain A₁ A₂ B₁ B₂ l h (nodeCentered (t.σ x.1) p.coeff)
        (nodeCentered (t.τ x.2) p.coeff) b.P (contrastWeight (1/((a.r:ℝ)-1)) (4*b.cStar)
          (nodeVariance (t.σ x.1) (t.τ x.2) p.coeff a.r b.P)) U V

theorem Tree.IsGain.nonneg {t : Tree D X B p k} {i : RowVertex} {G : D.Outcome → ℝ}
    (h : t.IsGain i G) (hP : 0 < b.P) (x : D.Outcome) : 0 ≤ G x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := h
  obtain ⟨_,_,_,_,h⟩ := h x
  rw [h]
  exact splitGain_nonneg _ _ _ _ _ _ _ _ hP
    (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) _ _

/-- The averaged gain: the sum over the pair leaves of the mean over the outcomes, over `r`. -/
noncomputable def Tree.totalGain (t : Tree D X B p k) (G : RowVertex → D.Outcome → ℝ) : ℝ :=
  (∑ i ∈ t.leaves with i.1.card = 2, ∑ x, D.mass x * G i x) / a.r

/-- **(33.2) with the gain**, for one shift. `κ` depends on nothing but the sequence. -/
def GainInequality (s : Sequence) (K : ℕ → ℕ) (p : (i : ℕ) → PrecisionScore (s.params i).n)
    (shift : ℕ → ℕ → ℝ) : Prop :=
  ∃ A C H₁ κ δ₁ : ℝ, 0 < A ∧ 0 < κ ∧ 0 < δ₁ ∧ δ₁ ≤ 1/20 ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → 12000 < Q → Even Q → ∃ β d : ℝ, 0 < β ∧ ∀ η : ℝ, 0 < η →
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      ∃ (X : Parts b) (D : Design b), ScoreFacts b (s.family i) (p i) C ∧
        D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ ∧
      ∃ (t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C,H₁,d⟩) (G : RowVertex → D.Outcome → ℝ),
        t.Good ∧ (∀ j ∈ t.leaves, j.1.card = 2 → t.IsGain j (G j)) ∧
        meanFactor b (p i) * (testMean b (s.family i) (p i) Q δ + shift Q i) + κ * t.totalGain G ≤
          (A / (δ^2 * (Q : ℝ)^9) + A * δ + η) * (p i).budget b + 12 / Q

theorem Tree.totalGain_nonneg {t : Tree D X B p k} (ht : t.Good) (hP : 0 < b.P)
    {G : RowVertex → D.Outcome → ℝ} (hG : ∀ j ∈ t.leaves, j.1.card = 2 → t.IsGain j (G j)) :
    0 ≤ t.totalGain G :=
  div_nonneg (sum_nonneg fun j hj => sum_nonneg fun x _ => mul_nonneg (ht.mass_nonneg x)
    ((hG j (mem_filter.mp hj).1 (mem_filter.mp hj).2).nonneg hP x)) (Nat.cast_nonneg _)

/-- The statement on the leaves with the gain: `LeafStep` with `κ` times the averaged gain
added to the target. -/
def GainStep (s : Sequence) (K : ℕ → ℕ) (p : (i : ℕ) → PrecisionScore (s.params i).n)
    (shift : ℕ → ℕ → ℝ) : Prop :=
  ∀ H₁ C : ℝ, 0 ≤ H₁ → 1 ≤ C → ∃ A₂ δ₁ κ : ℝ, 0 < A₂ ∧ 0 < δ₁ ∧ δ₁ ≤ 1/20 ∧ 0 < κ ∧
  ∀ δ, 0 < δ → δ < δ₁ → ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → 12000 < Q → Even Q →
  ∃ β d T₀ : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 ≤ T₀ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    ∀ X : Parts b, ScoreFacts b (s.family i) (p i) C →
    ∃ D : Design b, D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ ∧
    ∀ t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C,H₁,d⟩, t.Good →
      ∃ G : RowVertex → D.Outcome → ℝ, (∀ j ∈ t.leaves, j.1.card = 2 → t.IsGain j (G j)) ∧
      LeafGoals t T₀ (meanFactor b (p i) * (testMean b (s.family i) (p i) Q δ + shift Q i) +
        κ * t.totalGain G) ((A₂*δ + η)*(p i).budget b)

/-- The leaf statement with gain contains the one without. -/
theorem GainStep.leafStep {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    {shift : ℕ → ℕ → ℝ} (hl : GainStep s K p shift) : LeafStep s K p shift := by
  intro H₁ C hH hC
  obtain ⟨A₂,δ₁,κ,hA,hδ₁,hδ₁',hκ,hl⟩ := hl H₁ C hH hC
  refine ⟨A₂,δ₁,hA,hδ₁,hδ₁',fun δ hδ hδ' => ?_⟩
  obtain ⟨Q₀,hl⟩ := hl δ hδ hδ'
  refine ⟨Q₀,fun Q hQ hQ' he => ?_⟩
  obtain ⟨β,d,T₀,hβ,hβ',hT,hl⟩ := hl Q hQ hQ' he
  refine ⟨β,d,T₀,hβ,hβ',hT,fun η hη => ?_⟩
  obtain ⟨_,-,hF⟩ := long_facts h
  filter_upwards [hl η hη, hF 1 one_pos] with i hl hF b X hX
  obtain ⟨D,hD,hl⟩ := hl X hX
  refine ⟨D,hD,fun t ht => ?_⟩
  obtain ⟨G,hG,g₁,g₂,u,hu,hu',h₁,h₂,hle⟩ := hl t ht
  have hP : 0 < b.P := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos hF.K_pos)
  refine ⟨g₁,g₂,u,hu,hu',h₁,h₂,le_trans ?_ hle⟩
  linarith only [mul_nonneg hκ.le (t.totalGain_nonneg ht hP hG)]

/-- (33.2) with the gain from the leaf statement with the gain. -/
theorem gain_of_leaves {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    {shift : ℕ → ℕ → ℝ} (hl : GainStep s K p shift) : GainInequality s K p shift := by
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
  obtain ⟨D,hD,hl⟩ := hl X hX
  obtain ⟨t,hg,ht⟩ := ht D hD
  obtain ⟨G,hG,g₁,g₂,u,hu,hu',h₁,h₂,hle⟩ := hl t hg
  refine ⟨X,D,hX,hD,t,G,hg,hG,?_⟩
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
theorem gain_small {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    (hc : Tendsto (slopeCost s K p) atTop (𝓝 0)) (hg : GainInequality s K p fun _ _ => 0) :
    ∃ C H₁ : ℝ, ∀ η : ℝ, 0 < η → ∃ (δ β d : ℝ) (Q : ℕ), 0 < δ ∧ δ < 1/20 ∧ 12000 < Q ∧ Even Q ∧
      0 < β ∧ ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      ∃ (X : Parts b) (D : Design b), ScoreFacts b (s.family i) (p i) C ∧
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
  obtain ⟨X,D,hX,hD,t,G,ht,hG,hle⟩ := hg
  refine ⟨X,D,hX,hD,t,G,ht,hG,?_⟩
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

end WindowMean
