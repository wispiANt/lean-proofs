module

public import Joined.Local.Orders
public import Joined.Long.StopLimit

@[expose] public section

open Finset Filter Window WindowRanks WindowLong WindowMean Window.Pairs
open scoped BigOperators

namespace WindowLocal

variable {a : Parameters} {b : Split a}

theorem trial_mass_split {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ) (pass : Ω → Prop)
    [DecidablePred pass] :
    (∑ o ∈ S, if pass o then trialMass S w o else 0) = splitProbability S w pass := by
  classical
  have hn : trialNormalizer S w = ∑ o ∈ S, (S.card : ℝ)⁻¹ * w o := by
    rw [trialNormalizer, ← mul_sum, div_eq_inv_mul]
  unfold splitProbability
  dsimp only
  rw [← hn]
  refine sum_congr rfl fun o _ => ?_
  have h1 : (1 ≤ trialNormalizer S w + trialNormalizer S w) ↔ 1/2 ≤ trialNormalizer S w := by
    constructor <;> intro h <;> linarith
  unfold trialMass
  simp only [h1]
  by_cases h : pass o
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
    split_ifs
    · rw [div_mul_eq_div_div, div_eq_inv_mul (w o)]
    · rfl
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- The cutoff is determined by the reads. -/
theorem cutoff_of_reads (hm : b.m ≤ a.n) {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L)
    (u : Fin f.count) {A : Row b.m} {B : Row b.N} (hA : A.card = b.K) (hB : B.card = b.g)
    {s t : ℤ} {F : ℤ → Row b.m → Row b.N → Bool}
    (hF : ∀ i ∈ Icc (-(M:ℤ)) L, ∀ X Y, F i X Y = f.test u i (rankPairRow b hm (X, Y)))
    {U : TrialOrders (Fin b.m) (Fin b.N) → ℤ}
    (hU : TrialReads A B true (-(M:ℤ)) L s t F U) (p : TrialOrders (Fin b.m) (Fin b.N)) :
    f.cutoff (chainOrder b p) u = U p := by
  classical
  obtain ⟨h1, h2⟩ := hU p
  have h1 := mem_Icc.mp h1
  have h3 (i : ℤ) (hi : i ∈ Icc (-(M:ℤ)) L) :
      f.test u i ((chainOfOrders (chainOrder b p)).row i) = true ↔ i ≤ U p := by
    have := h2 i hi
    dsimp only at this
    rwa [hF i hi, show ((trialRead A B true s t p i).1, (trialRead A B true s t p i).2) =
      trialRead A B true s t p i from rfl, front_read hm hA hB] at this
  unfold PrivateRankTests.cutoff clippedCutoff
  refine le_antisymm (max'_le _ _ _ fun i hi => ?_) (le_max' _ _ ?_)
  · rcases mem_insert.mp hi with rfl | hi
    · exact h1.1
    · obtain ⟨hi, h⟩ := (@mem_filter _ _ (_) _ _).mp hi
      have := mem_Ioc.mp hi
      exact (h3 i (mem_Icc.mpr ⟨this.1.le, this.2⟩)).mp h
  · rcases h1.1.eq_or_lt with h | h
    · rw [← h]; exact mem_insert_self _ _
    · exact mem_insert_of_mem ((@mem_filter _ _ (_) _ _).mpr ⟨mem_Ioc.mpr ⟨h, h1.2⟩,
        (h3 _ (mem_Icc.mpr h1)).mpr le_rfl⟩)

/-- The test of the second row at every integer offset: it passes below the lower clip, fails
above the upper clip, and in between is the test `G`. -/
def clippedTest (lo hi : ℤ) (G : ℤ → Row a.n → Bool) (j : ℤ) (X : Row a.n) : Prop :=
  j < lo ∨ (j ≤ hi ∧ G j X = true)

/-- The success probabilities agree on each aggregate. -/
theorem trial_prob_eq (hm : b.m ≤ a.n) {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L)
    (u : Fin f.count) {A₁ A₂ : Row b.m} {B₁ B₂ : Row b.N} (hA₁ : A₁.card = b.K)
    (hA₂ : A₂.card = b.K) (hB₁ : B₁.card = b.g) (hB₂ : B₂.card = b.g) {P : ℝ} (hP : 0 < P)
    (c : Fin a.n → ℝ) (weight : ℝ → ℝ) {F₁ F₂ : ℤ → Row b.m → Row b.N → Bool}
    {G : ℤ → Row a.n → Bool}
    (hF₁ : ∀ i ∈ Icc (-(M:ℤ)) L, ∀ X Y, F₁ i X Y = f.test u i (rankPairRow b hm (X, Y)))
    (hF₂ : ∀ i ∈ Icc (-(M:ℤ)) L, ∀ X Y, F₂ i X Y = G i (rankPairRow b hm (X, Y)))
    {U V : ℤ → TrialOrders (Fin b.m) (Fin b.N) → ℤ} {z : ℤ}
    (hU : TrialReads A₁ B₁ true (-(M:ℤ)) L ((A₁.card : ℤ)+A₂.card+z) ((B₁.card : ℤ)+B₂.card-z)
      F₁ (U z))
    (hV : TrialReads A₂ B₂ false (-(M:ℤ)) L ((A₁.card : ℤ)+A₂.card+z) ((B₁.card : ℤ)+B₂.card-z)
      F₂ (V z)) (p : TrialOrders (Fin b.m) (Fin b.N)) :
    trialProb A₁ A₂ B₁ B₂ (fun x => c (rankPairInside b hm x)) (fun y => c (rankPairOutside b hm y))
      P weight U V z p =
    trialProbability b f u hm c P weight (clippedTest (-(M:ℤ)) L G) z
      (aggregateRow b hm (chainOrder b p) z) := by
  classical
  have hs : (A₁.card : ℤ)+A₂.card+z = 2 * (b.K : ℤ) + z := by rw [hA₁, hA₂]; ring
  have ht : (B₁.card : ℤ)+B₂.card-z = 2 * (b.g : ℤ) - z := by rw [hB₁, hB₂]; ring
  have hsc (X : Row b.m) (Y : Row b.N) : score c (rankPairRow b hm (X, Y)) =
      (∑ x ∈ X, c (rankPairInside b hm x)) + ∑ y ∈ Y, c (rankPairOutside b hm y) := by
    unfold score rankPairRow
    rw [sum_union, sum_map, sum_map]
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x, -, rfl⟩ := mem_map.mp hz
    obtain ⟨y, -, h⟩ := mem_map.mp hz'
    have h1 : rankPairInside b hm x ∈ initialSegment a.n b.m := orderEmbOfFin_mem _ _ x
    have h2 : rankPairOutside b hm y ∈ (initialSegment a.n b.m)ᶜ := orderEmbOfFin_mem _ _ y
    exact (mem_compl.mp h2) (h ▸ h1)
  have hcut (q) : f.cutoff (chainOrder b q) u = U z q :=
    cutoff_of_reads hm f u hA₁ hB₁ hF₁ hU q
  set S := trialOrdersAt (Fin b.m) (Fin b.N) ((A₁.card : ℤ)+A₂.card+z) ((B₁.card : ℤ)+B₂.card-z)
    with hS
  -- the weight
  have hw (o : TrialOrders (Fin b.m) (Fin b.N)) :
      trialSplitWeight A₁ A₂ B₁ B₂ (fun x => c (rankPairInside b hm x))
        (fun y => c (rankPairOutside b hm y)) P (fun t w => weight t * w) z p o (U z (p*o)) =
      weight (score c ((chainOfOrders (chainOrder b (p*o))).row (f.cutoff (chainOrder b (p*o)) u)) / P -
        score c (aggregateRow b hm (chainOrder b (p*o)) z \
          (chainOfOrders (chainOrder b (p*o))).row (f.cutoff (chainOrder b (p*o)) u)) / P) := by
    rw [hcut, ← back_read hm hA₂ hB₂ hs ht, ← front_read hm hA₁ hB₁ ((A₁.card : ℤ)+A₂.card+z)
      ((B₁.card : ℤ)+B₂.card-z)]
    have e1 := hsc (trialRead A₁ B₁ true ((A₁.card : ℤ)+A₂.card+z) ((B₁.card : ℤ)+B₂.card-z)
      (p*o) (U z (p*o))).1 (trialRead A₁ B₁ true ((A₁.card : ℤ)+A₂.card+z)
      ((B₁.card : ℤ)+B₂.card-z) (p*o) (U z (p*o))).2
    have e2 := hsc (trialRead A₂ B₂ false ((A₁.card : ℤ)+A₂.card+z) ((B₁.card : ℤ)+B₂.card-z)
      (p*o) (z - U z (p*o))).1 (trialRead A₂ B₂ false ((A₁.card : ℤ)+A₂.card+z)
      ((B₁.card : ℤ)+B₂.card-z) (p*o) (z - U z (p*o))).2
    rw [Prod.mk.eta] at e1 e2
    rw [e1, e2]
    simp only [trialSplitWeight, trialRankWeight, trialPartScore]
    rw [← mul_sub, sub_sub_cancel]
    field_simp
  -- the second test
  have hp (q : TrialOrders (Fin b.m) (Fin b.N)) : z - U z q ≤ V z q ↔
      clippedTest (-(M:ℤ)) L G (z - f.cutoff (chainOrder b q) u)
        (aggregateRow b hm (chainOrder b q) z \
          (chainOfOrders (chainOrder b q)).row (f.cutoff (chainOrder b q) u)) := by
    rw [hcut, ← back_read hm hA₂ hB₂ hs ht]
    obtain ⟨h1, h2⟩ := hV q
    have h1 := mem_Icc.mp h1
    unfold clippedTest
    by_cases h3 : z - U z q < -(M:ℤ)
    · exact iff_of_true (by omega) (Or.inl h3)
    by_cases h4 : z - U z q ≤ L
    · have h5 := h2 (z - U z q) (mem_Icc.mpr ⟨by omega, h4⟩)
      dsimp only at h5
      rw [hF₂ _ (mem_Icc.mpr ⟨by omega, h4⟩), Prod.mk.eta] at h5
      rw [← h5]
      tauto
    · exact iff_of_false (by omega) (by tauto)
  have hmem (o) := (same_aggregate hm hs ht p o).symm
  unfold trialProb splitProb
  dsimp only
  rw [← hS]
  refine Eq.trans (Eq.trans (sum_congr rfl fun o _ => ?_) (trial_mass_split S
    (fun o => trialSplitWeight A₁ A₂ B₁ B₂ (fun x => c (rankPairInside b hm x))
      (fun y => c (rankPairOutside b hm y)) P (fun t w => weight t * w) z p o (U z (p*o)))
    fun o => z - U z (p*o) ≤ V z (p*o))) ?_
  · exact if_congr decide_eq_true_iff rfl rfl
  unfold trialProbability
  dsimp only
  -- transport along `o ↦ chainOrder (p*o)`
  let e : TrialOrders (Fin b.m) (Fin b.N) ≃ ChainOrders b := (Equiv.mulLeft p).trans (chainOrder b)
  have hmap : (univ.filter fun o : ChainOrders b => aggregateRow b hm o z =
      aggregateRow b hm (chainOrder b p) z) = S.map e.toEmbedding := by
    ext o
    rw [mem_map_equiv, mem_filter, hS, hmem]
    have : chainOrder b (p * e.symm o) = o := e.apply_symm_apply o
    rw [this]
    simp
  rw [hmap]
  unfold splitProbability
  dsimp only
  rw [sum_map, sum_map, card_map]
  have hw' (o) := hw o
  refine sum_congr rfl fun o ho => ?_
  have hag : aggregateRow b hm (chainOrder b (p*o)) z = aggregateRow b hm (chainOrder b p) z :=
    (hmem o).mp ho
  have he : e.toEmbedding o = chainOrder b (p*o) := rfl
  have hsum : ∑ ω ∈ S, (S.card : ℝ)⁻¹ * trialSplitWeight A₁ A₂ B₁ B₂
        (fun x => c (rankPairInside b hm x)) (fun y => c (rankPairOutside b hm y)) P
        (fun t w => weight t * w) z p ω (U z (p*ω)) =
      ∑ x ∈ S, (S.card : ℝ)⁻¹ * weight (score c ((chainOfOrders (e.toEmbedding x)).row
        (f.cutoff (e.toEmbedding x) u)) / P - score c (aggregateRow b hm (e.toEmbedding x) z \
          (chainOfOrders (e.toEmbedding x)).row (f.cutoff (e.toEmbedding x) u)) / P) :=
    sum_congr rfl fun ω _ => by rw [hw ω]; rfl
  rw [hsum, hw o, he, ← hag]
  congr 1
  by_cases h : z - U z (p*o) ≤ V z (p*o)
  · rw [ite_eq_left h, ite_eq_left ((hp (p*o)).mp h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((hp (p*o)).mpr h')]

/-- **The bridge of the gains.** -/
theorem trial_gain_le (hm : b.m ≤ a.n) {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L)
    (u : Fin f.count) {A₁ A₂ : Row b.m} {B₁ B₂ : Row b.N} (hA₁ : A₁.card = b.K)
    (hA₂ : A₂.card = b.K) (hB₁ : B₁.card = b.g) (hB₂ : B₂.card = b.g) {P : ℝ} (hP : 0 < P)
    (c : Fin a.n → ℝ) {weight : ℝ → ℝ} (hw : ∀ t, 0 ≤ weight t)
    {F₁ F₂ : ℤ → Row b.m → Row b.N → Bool} {G : ℤ → Row a.n → Bool}
    (hF₁ : ∀ i ∈ Icc (-(M:ℤ)) L, ∀ X Y, F₁ i X Y = f.test u i (rankPairRow b hm (X, Y)))
    (hF₂ : ∀ i ∈ Icc (-(M:ℤ)) L, ∀ X Y, F₂ i X Y = G i (rankPairRow b hm (X, Y)))
    {U V : ℤ → TrialOrders (Fin b.m) (Fin b.N) → ℤ}
    (hU : ∀ z ∈ Icc (-(M:ℤ) + -(M:ℤ)) (L+L), TrialReads A₁ B₁ true (-(M:ℤ)) L
      ((A₁.card : ℤ)+A₂.card+z) ((B₁.card : ℤ)+B₂.card-z) F₁ (U z))
    (hV : ∀ z ∈ Icc (-(M:ℤ) + -(M:ℤ)) (L+L), TrialReads A₂ B₂ false (-(M:ℤ)) L
      ((A₁.card : ℤ)+A₂.card+z) ((B₁.card : ℤ)+B₂.card-z) F₂ (V z))
    {N : ℕ} (hN : N ≤ M + M ∧ (N : ℤ) ≤ L + L) :
    trialGain b f u hm c P weight (clippedTest (-(M:ℤ)) L G) N ≤
      splitGain A₁ A₂ B₁ B₂ (-(M:ℤ)) L (fun x => c (rankPairInside b hm x))
        (fun y => c (rankPairOutside b hm y)) P weight U V := by
  unfold trialGain splitGain
  have hsub : Icc (-(N:ℤ)) N ⊆ Icc (-(M:ℤ) + -(M:ℤ)) (L+L) :=
    Icc_subset_Icc (by omega) (by omega)
  refine (sum_congr rfl fun z hz => ?_).trans_le
    (sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => expect_nonneg fun p _ => ?_)
  · rw [← Fintype.expect_equiv (chainOrder b) _ _ fun _ => rfl]
    refine expect_congr rfl fun p _ => ?_
    rw [trial_prob_eq hm f u hA₁ hA₂ hB₁ hB₂ hP c weight hF₁ hF₂ (hU z (hsub hz)) (hV z (hsub hz))]
  · have h := trialProb_mem A₁ A₂ B₁ B₂ (fun x => c (rankPairInside b hm x))
      (fun y => c (rankPairOutside b hm y)) hP hw U V z p
    exact mul_nonneg h.1 (sub_nonneg.mpr h.2)

end WindowLocal
