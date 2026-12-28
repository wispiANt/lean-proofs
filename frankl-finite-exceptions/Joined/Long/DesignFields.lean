module

public import Joined.Long.DesignRounding
public import Joined.Long.FactorRounding

@[expose] public section

/-! From the extended 24.4 on the free labels of a design to the free pair estimate of
§33.5. A design is a set of holes and a set of repeats. The statement is needed only outside
a small fraction of the designs. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowLong

abbrev DesignSets (n : ℕ) := Finset (Fin n) × Finset (Fin n)

/-- All designs of the prescribed sizes. -/
def designSets (a : Parameters) (K z : ℕ) : Finset (DesignSets a.n) :=
  let I := initialSegment a.n (Split.pure a K).m
  I.powersetCard (holes a z) ×ˢ Iᶜ.powersetCard (repeats a z)

/-- For the designs `H i` there is an experiment on the free labels which satisfies the
conditions of the extended 24.4 and whose coefficients on the free labels of either part are
those of `q` up to a constant. -/
def DesignRecovery (s : Sequence) (K : ℕ → ℕ) (q : (i : ℕ) → PrecisionScore (s.params i).n)
    (H : (i : ℕ) → DesignSets (s.params i).n) : Prop :=
  ∃ (D : CutoffExperiment) (F : (i : ℕ) → FactorFields (D.a i)) (τ : ℕ → ℤ → ℝ)
    (C κ c₁ : ℝ) (S R e : ℕ → ℝ),
    1 ≤ C ∧ 0 < κ ∧ 0 < c₁ ∧ FactorRecovery D F τ C κ c₁ S R e ∧
    ∀ᶠ i in atTop,
      let I := initialSegment (s.params i).n (Split.pure (s.params i) (K i)).m
      S i ≤ C * (q i).scale ∧ ((D.a i).r : ℝ) ≤ C * (s.params i).r ∧
      ∀ M ∈ [I \ (H i).1, Iᶜ \ (H i).2], ∃ (φ : Fin (s.params i).n → Fin (D.a i).n) (μ : ℝ),
        Set.InjOn φ M ∧ ∀ x ∈ M, D.coeff i (φ x) = (q i).coeff x - μ

/-- The fields of §33.5: outside a fraction `ε` of the designs the free experiment satisfies
the conditions of the extended 24.4. This is what remains of Lemma 33.5. -/
def Stmt_33_5_fields (δ₀ : ℝ) : Prop :=
  ∀ s K q, LongCounterexample δ₀ s K q → Tendsto (slopeCost s K q) atTop (𝓝 0) →
    ∃ z : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∃ good : (i : ℕ) → Finset (DesignSets (s.params i).n),
      (∀ᶠ i in atTop, ((designSets (s.params i) (K i) (z i) \ good i).card : ℝ) ≤
        ε * (designSets (s.params i) (K i) (z i)).card) ∧
      ∀ H : (i : ℕ) → DesignSets (s.params i).n,
        (∀ᶠ i in atTop, H i ∈ designSets (s.params i) (K i) (z i) ∧ H i ∈ good i) →
        DesignRecovery s K q H

theorem intDist_sub_le (u v : ℝ) : intDist (u - v) ≤ 2 * intDist u + 2 * intDist v := by
  refine (intDist_le _ (round u - round v)).trans ?_
  unfold intDist; push_cast
  nlinarith only [sq_nonneg ((u - round u) + (v - round v))]

theorem intDist_le_sq (u : ℝ) : intDist u ≤ u^2 := by
  simpa using intDist_le u 0

/-- The pair sum over a set from the distances to a common constant. -/
theorem pair_sum_le {n : ℕ} (M : Finset (Fin n)) (c : Fin n → ℝ) (μ : ℝ) :
    ∑ x ∈ M, ∑ y ∈ M, intDist (c x - c y) ≤ 4 * M.card * ∑ x ∈ M, intDist (c x - μ) := by
  refine (sum_le_sum fun x _ => sum_le_sum (g := fun y => 2 * intDist (c x - μ) +
    2 * intDist (c y - μ)) fun y _ => ?_).trans_eq ?_
  · have := intDist_sub_le (c x - μ) (c y - μ)
    rwa [sub_sub_sub_cancel_right] at this
  · simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring

theorem design_room {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K q) :
    ∀ᶠ i in atTop, ∀ z, let I := initialSegment (s.params i).n (Split.pure (s.params i) (K i)).m
      holes (s.params i) z ≤ I.card ∧ repeats (s.params i) z ≤ Iᶜ.card ∧
      0 < (s.params i).r ∧ 0 < (q i).scale ∧
      ∑ x, ((q i).coeff x)^2 = (s.params i).r * (q i).scale^2 := by
  obtain ⟨C, -, hF⟩ := long_facts h
  filter_upwards [hF 1 one_pos] with i hF z
  set a := s.params i
  set b := Split.pure a (K i) with hb
  have hα := hF.alpha_pos
  have hβ := hF.beta_pos
  have hm : (0:ℝ) ≤ b.m := Nat.cast_nonneg _
  have hIcard : (initialSegment a.n b.m).card = b.m := card_initialSegment hF.m_le
  have hOcard : (initialSegment a.n b.m)ᶜ.card = b.N := by
    rw [card_compl, Fintype.card_fin, hIcard]; rfl
  refine ⟨?_, ?_, by exact_mod_cast hF.r_pos, hF.scale_pos, hF.sum_sq⟩
  · have h2 := hF.alpha_eq
    have h3 : b.α * b.m ≤ 1 * b.m := mul_le_mul_of_nonneg_right (by linarith [hF.rates]) hm
    have h1 : (a.t : ℝ) ≤ b.m := by linarith
    have h1' : a.t ≤ b.m := by exact_mod_cast h1
    change holes a z ≤ (initialSegment a.n b.m).card
    rw [hIcard]; unfold holes; omega
  · have h2 := hF.beta_eq
    have h3 : b.β * b.N ≤ 1 * b.N :=
      mul_le_mul_of_nonneg_right (by linarith [hF.rates]) hF.N_pos.le
    have h1 : ((a.t : ℝ) + a.u) ≤ b.N := by linarith
    have h1' : (a.t : ℤ) + a.u ≤ b.N := by exact_mod_cast h1
    change repeats a z ≤ (initialSegment a.n b.m)ᶜ.card
    rw [hOcard]; unfold repeats; omega

/-- The rounding of one sequence of designs. -/
theorem design_pairs {s : Sequence} {K : ℕ → ℕ} {q : (i : ℕ) → PrecisionScore (s.params i).n}
    {H : (i : ℕ) → DesignSets (s.params i).n} (h : DesignRecovery s K q H) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, let I := initialSegment (s.params i).n (Split.pure (s.params i) (K i)).m
      ∀ M ∈ [I \ (H i).1, Iᶜ \ (H i).2],
        ∑ x ∈ M, ∑ y ∈ M, intDist ((q i).coeff x - (q i).coeff y) ≤
          4 * M.card * (η * ((s.params i).r * (q i).scale^2)) := by
  obtain ⟨D, F, τ, C, κ, c₁, S, R, e, hC, hκ, hc₁, hR, hmap⟩ := h
  have hlim := (factor_field_rounding hR hC hκ hc₁).eventually
    (gt_mem_nhds (show (0:ℝ) < η / C^3 by positivity))
  filter_upwards [hlim, hmap, hR.rates.one_le, hR.valid.rate] with i hl hm hS hr I M hM
  obtain ⟨hSs, hrr, hφ⟩ := hm
  obtain ⟨φ, μ, hinj, hco⟩ := hφ M hM
  have hC0 : 0 < C := by linarith
  have hS0 : 0 < S i := by linarith [hS.1]
  have hr0 : 0 < ((D.a i).r : ℝ) := by
    by_contra hc
    have h1 : ((D.a i).r : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
    have h2 := hr.1.1
    rw [h1, zero_mul] at h2; norm_num at h2
  rw [div_lt_iff₀ (by positivity)] at hl
  refine (pair_sum_le M _ μ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h1 : ∑ x ∈ M, intDist ((q i).coeff x - μ) ≤ ∑ y, integerDistanceSq (D.coeff i y) := by
    classical
    rw [← sum_congr rfl fun x hx => congrArg intDist (hco x hx),
      ← sum_image (f := fun y => intDist (D.coeff i y)) hinj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => intDist_nonneg _
  refine h1.trans (hl.le.trans ?_)
  have h2 : (S i)^2 ≤ C^2 * (q i).scale^2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hS0.le hSs 2
  have h3 := mul_le_mul hrr h2 (sq_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  field_simp

/-- Uniformity over the good designs, from the statement for every sequence of them. -/
theorem design_uniform {s : Sequence} {K z : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n}
    {good : (i : ℕ) → Finset (DesignSets (s.params i).n)}
    (hne : ∀ᶠ i in atTop, ∃ H ∈ designSets (s.params i) (K i) (z i), H ∈ good i)
    (h : ∀ H : (i : ℕ) → DesignSets (s.params i).n,
      (∀ᶠ i in atTop, H i ∈ designSets (s.params i) (K i) (z i) ∧ H i ∈ good i) →
      DesignRecovery s K q H) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ H ∈ designSets (s.params i) (K i) (z i), H ∈ good i →
      let I := initialSegment (s.params i).n (Split.pure (s.params i) (K i)).m
      ∀ M ∈ [I \ H.1, Iᶜ \ H.2],
        ∑ x ∈ M, ∑ y ∈ M, intDist ((q i).coeff x - (q i).coeff y) ≤
          4 * M.card * (η * ((s.params i).r * (q i).scale^2)) := by
  classical
  let P (i : ℕ) (H : DesignSets (s.params i).n) : Prop :=
    let I := initialSegment (s.params i).n (Split.pure (s.params i) (K i)).m
    ∀ M ∈ [I \ H.1, Iᶜ \ H.2],
      ∑ x ∈ M, ∑ y ∈ M, intDist ((q i).coeff x - (q i).coeff y) ≤
        4 * M.card * (η * ((s.params i).r * (q i).scale^2))
  let G (i : ℕ) (H : DesignSets (s.params i).n) : Prop :=
    H ∈ designSets (s.params i) (K i) (z i) ∧ H ∈ good i
  let H (i : ℕ) : DesignSets (s.params i).n :=
    if h1 : ∃ H, G i H ∧ ¬ P i H then h1.choose
    else if h2 : ∃ H, G i H then h2.choose else (∅, ∅)
  have hG : ∀ᶠ i in atTop, G i (H i) := by
    filter_upwards [hne] with i hi
    have h2 : ∃ H, G i H := by obtain ⟨H, h1, h2⟩ := hi; exact ⟨H, h1, h2⟩
    by_cases h1 : ∃ H, G i H ∧ ¬ P i H
    · simp only [H, dite_eq_left h1]; exact h1.choose_spec.1
    · simp only [H, dite_eq_right h1, dite_eq_left h2]; exact h2.choose_spec
  filter_upwards [design_pairs (h H hG) hη] with i hi H' h1 h2
  by_contra hc
  have h3 : ∃ H, G i H ∧ ¬ P i H := ⟨H', ⟨h1, h2⟩, hc⟩
  have h4 : H i = h3.choose := by simp only [H, dite_eq_left h3]
  exact h3.choose_spec.2 (h4 ▸ hi)

/-- Averaging one part over all designs when most of the pairs of designs are good. -/
theorem average_good_designs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (hB : B.Nonempty) (good : Finset (α × β)) (X : α → ℝ)
    {ε U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hbad : (((A ×ˢ B) \ good).card : ℝ) ≤ ε * (A ×ˢ B).card)
    (hall : ∀ x ∈ A, X x ≤ V) (hgood : ∀ x ∈ A, ∀ y ∈ B, (x, y) ∈ good → X x ≤ U) :
    ∑ x ∈ A, X x ≤ A.card * (U + ε * V) := by
  set E := A.filter fun x => ∀ y ∈ B, (x, y) ∉ good with hE
  have h1 : E ×ˢ B ⊆ (A ×ˢ B) \ good := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    obtain ⟨hp3, hp4⟩ := mem_filter.mp hp1
    exact mem_sdiff.mpr ⟨mem_product.mpr ⟨hp3, hp2⟩, hp4 _ hp2⟩
  have hBc : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have h2 : (E.card : ℝ) ≤ ε * A.card := by
    have h3 : ((E ×ˢ B).card : ℝ) ≤ ε * (A ×ˢ B).card :=
      (Nat.cast_le.mpr (card_le_card h1)).trans hbad
    rw [card_product, card_product] at h3
    push_cast at h3
    exact le_of_mul_le_mul_right (by linarith) hBc
  have h3 (x) (hx : x ∈ A) : X x ≤ U + if x ∈ E then V else 0 := by
    split_ifs with h4
    · linarith [hall x hx]
    · have h5 : ∃ y ∈ B, (x, y) ∈ good := by
        by_contra hc; push Not at hc
        exact h4 (mem_filter.mpr ⟨hx, hc⟩)
      obtain ⟨y, hy, hg⟩ := h5
      linarith [hgood x hx y hy hg]
  refine (sum_le_sum h3).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_mem, sum_const, nsmul_eq_mul,
    inter_eq_right.mpr (filter_subset _ _)]
  nlinarith only [mul_le_mul_of_nonneg_right h2 hV]

/-- The free pair estimate of §33.5 from the fields on the free labels. -/
theorem free_pairs_of_fields {δ₀ : ℝ} (hfields : Stmt_33_5_fields δ₀) : Stmt_33_5_free δ₀ := by
  classical
  intro s K q h hc η hη
  obtain ⟨z, hz⟩ := hfields s K q h hc
  obtain ⟨good, hbad, hgood⟩ := hz (min (1/2) (η/8)) (by positivity)
  refine ⟨z, ?_⟩
  have hroom := design_room h
  have hne : ∀ᶠ i in atTop, ∃ H ∈ designSets (s.params i) (K i) (z i), H ∈ good i := by
    filter_upwards [hbad, hroom] with i hb hr
    obtain ⟨h1, h2, -⟩ := hr (z i)
    have hpos : (designSets (s.params i) (K i) (z i)).Nonempty :=
      nonempty_product.mpr ⟨powersetCard_nonempty.mpr h1, powersetCard_nonempty.mpr h2⟩
    by_contra hcon; push Not at hcon
    rw [sdiff_eq_self_of_disjoint (disjoint_left.mpr hcon)] at hb
    have h3 : (0:ℝ) < (designSets (s.params i) (K i) (z i)).card := by exact_mod_cast hpos.card_pos
    have h4 := min_le_left (1/2 : ℝ) (η/8)
    nlinarith only [hb, h3, mul_le_mul_of_nonneg_right h4 h3.le]
  filter_upwards [design_uniform hne hgood (show 0 < η/8 by positivity), hbad, hroom] with i hu hb hr
  obtain ⟨h1, h2, hr0, hs0, hsum⟩ := hr (z i)
  set a := s.params i
  set I := initialSegment a.n (Split.pure a (K i)).m with hI
  set V := (a.r : ℝ) * (q i).scale^2 with hV
  have hV0 : 0 ≤ V := by positivity
  have hA := powersetCard_nonempty.mpr h1
  have hB := powersetCard_nonempty.mpr h2
  have htriv (M N : Finset (Fin a.n)) (hN : N ⊆ M) :
      ∑ x ∈ N, ∑ y ∈ N, intDist ((q i).coeff x - (q i).coeff y) ≤ 4 * M.card * V := by
    refine (pair_sum_le N _ 0).trans ?_
    refine mul_le_mul (by exact_mod_cast Nat.mul_le_mul_left 4 (card_le_card hN)) ?_
      (sum_nonneg fun _ _ => intDist_nonneg _) (by positivity)
    rw [← hsum]
    refine (sum_le_sum fun x _ => intDist_le_sq _).trans ?_
    simp only [sub_zero]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have hle (M N : Finset (Fin a.n)) (hN : N ⊆ M) :
      4 * (N.card : ℝ) * (η/8 * V) ≤ 4 * M.card * (η/8 * V) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 4 (card_le_card hN))
      (by positivity)
  have hfin (M : Finset (Fin a.n)) (k : ℕ)
      (hX : ∑ H ∈ M.powersetCard k, ∑ x ∈ M \ H, ∑ y ∈ M \ H,
          intDist ((q i).coeff x - (q i).coeff y) ≤
        (M.powersetCard k).card * (4 * M.card * (η/8 * V) + min (1/2) (η/8) * (4 * M.card * V))) :
      ∑ H ∈ M.powersetCard k, ∑ x ∈ M \ H, ∑ y ∈ M \ H,
          intDist ((q i).coeff x - (q i).coeff y) ≤
        (M.powersetCard k).card * (η * M.card * V) := by
    refine hX.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have := mul_le_mul_of_nonneg_right (min_le_right (1/2 : ℝ) (η/8))
      (show 0 ≤ 4 * (M.card : ℝ) * V by positivity)
    linarith
  intro b' I' p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine hfin I _ ?_
    exact average_good_designs _ _ hB (good i) _ (by positivity) (by positivity) hb
      (fun H _ => htriv I _ sdiff_subset) (fun H hH H' hH' hg =>
        (hu (H, H') (mem_product.mpr ⟨hH, hH'⟩) hg _ List.mem_cons_self).trans
          (hle I _ sdiff_subset))
  · refine hfin Iᶜ _ ?_
    refine average_good_designs _ (I.powersetCard (holes a (z i))) hA
      ((good i).map (Equiv.prodComm _ _).toEmbedding) _ (by positivity) (by positivity) ?_
      (fun H _ => htriv Iᶜ _ sdiff_subset) (fun H hH H' hH' hg => ?_)
    · have e1 : (Iᶜ.powersetCard (repeats a (z i))) ×ˢ (I.powersetCard (holes a (z i))) =
          (designSets a (K i) (z i)).map (Equiv.prodComm _ _).toEmbedding := by
        ext ⟨x, y⟩; simp [designSets, hI, and_comm]
      rw [e1, ← Finset.map_sdiff, card_map, card_map]; exact hb
    · have hg' : (H', H) ∈ good i := by simpa using hg
      exact (hu (H', H) (mem_product.mpr ⟨hH', hH⟩) hg' _
        (List.mem_cons_of_mem _ List.mem_cons_self)).trans (hle Iᶜ _ sdiff_subset)

/-- Theorem X2 from the mean bound (33.2) at the two tilts and the fields of §33.5. -/
theorem long_transition_of_fields {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1/20)
    (hfull : Stmt_mean_full δ₀) (hmark : Stmt_mean_marked δ₀)
    (hfields : Stmt_33_5_fields δ₀) : Stmt_X2 δ₀ :=
  long_transition_of_free_pairs hδ hδ' hfull hmark (free_pairs_of_fields hfields)

end WindowLong
