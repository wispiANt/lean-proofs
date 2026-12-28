module

public import Joined.DenseBoundaryTheorem
public import Joined.Short.WidthRecovery
public import Joined.Window.DiffuseReduction

@[expose] public section

/-! §28.3, conclusion: acceptance up to `o(S)` at a nearby width makes the family a block. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowShort

/-- The accepted rows at the central ranks of `K` are, up to `o(S)`, those of
nonpositive offset at the width `K'`. -/
structure AcceptedAt (s : Sequence) (K K' : ℕ → ℕ) (S : ℕ → ℝ) : Prop where
  move : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, |(K' i : ℝ) - K i| ≤ C * (S i)^2
  far : ∀ ζ : ℝ, 0 < ζ → ∀ B : ℝ, 0 < B → ∀ᶠ i in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ B * S i →
    density ((Split.pure (s.params i) (K i)).rank j) (fun X => X ∉ s.family i ∧
      ((Split.pure (s.params i) (K' i)).offset X : ℝ) ≤ -(ζ * S i)) ≤ ζ
  near : ∀ M : ℝ, ∀ ζ : ℝ, 0 < ζ → ∀ B : ℝ, 0 < B → ∀ᶠ i in atTop, S i ≤ M →
    ∀ j : ℤ, |(j : ℝ)| ≤ B * S i →
    density ((Split.pure (s.params i) (K i)).rank j) (fun X => X ∉ s.family i ∧
      (Split.pure (s.params i) (K' i)).offset X ≤ 0) ≤ ζ

theorem AcceptedAt.subseq {s : Sequence} {K K' : ℕ → ℕ} {S : ℕ → ℝ}
    (h : AcceptedAt s K K' S) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    AcceptedAt (s.subseq φ) (K ∘ φ) (K' ∘ φ) (S ∘ φ) := by
  obtain ⟨C, hC, hm⟩ := h.move
  exact ⟨⟨C, hC, hφ.tendsto_atTop.eventually hm⟩,
    fun ζ hζ B hB => hφ.tendsto_atTop.eventually (h.far ζ hζ B hB),
    fun M ζ hζ B hB => hφ.tendsto_atTop.eventually (h.near M ζ hζ B hB)⟩

theorem density_mono_event {Ω : Type*} {S : Finset Ω} {E F : Ω → Prop} [DecidablePred E]
    [DecidablePred F] (h : ∀ x ∈ S, E x → F x) : density S E ≤ density S F := by
  unfold density
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun x hx => ?_))
    (Nat.cast_nonneg _)
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h₁, h x h₁ h₂⟩

theorem density_compl {Ω : Type*} {S : Finset Ω} (hS : S.Nonempty) (E : Ω → Prop)
    [DecidablePred E] : density S (fun x => ¬ E x) = 1 - density S E := by
  unfold density
  have h := card_filter_add_card_filter_not (s := S) E
  have hp : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hp.ne']
  have : ((S.filter E).card : ℝ) + (S.filter fun x => ¬ E x).card = S.card := by exact_mod_cast h
  linarith

variable {s : Sequence} {K K' : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ}

theorem scale_littleO (hs : s.Base) (hP : PureWidths s K) (hA : AssumptionA s K c₁)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : AcceptedAt s K K' S) :
    Tendsto (fun i => |(K' i : ℝ) - K i| * (Split.pure (s.params i) (K i)).H^2) atTop (𝓝 0) ∧
      LittleO (fun i => (K' i : ℝ) - K i) (fun i => K i) := by
  obtain ⟨C, hC, hv⟩ := h.move
  have hH := central_scale hs hP hA
  have hvH : Tendsto (fun i => |(K' i : ℝ) - K i| * (Split.pure (s.params i) (K i)).H^2)
      atTop (𝓝 0) := by
    have h₁ : Tendsto (fun i => C * (S i * (Split.pure (s.params i) (K i)).H)^2) atTop (𝓝 0) := by
      simpa using (hSH.pow 2).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ h₁
    filter_upwards [hv] with i hv
    refine (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans (le_of_eq (by ring))
  refine ⟨hvH, ?_⟩
  intro τ hτ
  filter_upwards [hvH.eventually (gt_mem_nhds hτ), hH.2, hA.1.eventually_ge_atTop 1]
    with i h h' hK
  have hK₀ : (0 : ℝ) < K i := by exact_mod_cast hK
  have hKinv : 1 / (K i : ℝ) ≤ (Split.pure (s.params i) (K i)).H^2 := by
    have hp := h'.2.2.1
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (Split.pure (s.params i) (K i)).P)
      (show 1 / (Split.pure (s.params i) (K i)).P ≤ _ from le_add_of_nonneg_left h'.2.1) 2
    rwa [div_pow, one_pow, show (Split.pure (s.params i) (K i)).P^2 = (K i : ℝ) from
      Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have h₂ := (mul_le_mul_of_nonneg_left hKinv (abs_nonneg ((K' i : ℝ) - K i))).trans h.le
  rw [mul_one_div, div_le_iff₀ hK₀] at h₂
  rwa [abs_of_pos hK₀]

/-- Bounded scale: the central rank of `K'` is accepted, and §23.1 applies. -/
theorem block_of_bounded_scale (hs : s.Base) (hc₁ : 0 < c₁)
    (hP : PureWidths s K) (hP' : PureWidths s K') (hA : AssumptionA s K c₁)
    (hClose : RelClose s K) (hS : ∀ᶠ i in atTop, 1 ≤ S i) {M : ℝ} (hM : ∀ᶠ i in atTop, S i ≤ M)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : AcceptedAt s K K' S) : s.EventuallyBlock := by
  obtain ⟨C, hC, hv⟩ := h.move
  obtain ⟨hvH, hMove⟩ := scale_littleO hs hP hA hSH h
  have hA' := width_move_assumption hc₁ hs hP hP' hA hMove
  obtain ⟨_, _, hW⟩ := width_change c₁ hc₁
  have hClose' := relClose_move s K K' hClose ((hW s K K' hs hP hP' hA hMove).2 hvH)
  have hrej := some_rank_accepted hs hc₁ hP hP' hA hS hSH hC hv
    (J' := fun _ => {0}) (κ := 1) one_pos (by
      filter_upwards [hS] with i hS
      refine ⟨singleton_nonempty 0, fun l hl => ?_⟩
      rw [mem_singleton.mp hl]; simp; linarith) (by
      intro ζ hζ B hB
      filter_upwards [h.near M (ζ / max M 1) (by positivity) B hB, hS, hM] with i h hS hM j hj
      refine (density_mono_event fun X _ hX => ⟨hX.1, (mem_singleton.mp hX.2).le⟩).trans
        ((h hM j hj).trans ?_)
      rw [card_singleton, Nat.cast_one, mul_one]
      exact div_le_div_of_nonneg_left hζ.le (by linarith) (hM.trans (le_max_left _ _)))
  have hp : Tendsto (fun i => (Split.pure (s.params i) (K' i)).p (s.family i) 0) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hrej (ε / 2) (by positivity), (central_scale hs hP' hA').2] with i hr hW
    obtain ⟨l, hl, hr⟩ := hr
    rw [mem_singleton.mp hl] at hr
    have hW₀ := hW.2.2.2.1
    have hne : ((Split.pure (s.params i) (K' i)).rank 0).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      change 0 < (Split.pure (s.params i) (K' i)).W 0 at hW₀
      unfold Split.W at hW₀
      rw [hne] at hW₀; simp at hW₀
    rw [density_compl hne] at hr
    have he : (Split.pure (s.params i) (K' i)).p (s.family i) 0 =
        density ((Split.pure (s.params i) (K' i)).rank 0) (fun X => X ∈ s.family i) := by
      unfold Split.p density; rw [filter_mem_eq_inter]
    have h₁ : density ((Split.pure (s.params i) (K' i)).rank 0) (fun X => X ∈ s.family i) ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg _)
    rw [Real.dist_eq, he, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hBS : BoundarySetting s K' (c₁ / 4) := by
    refine ⟨?_, hs.2.1, hs.2.2, hP', hA', hClose'⟩
    filter_upwards [hP'] with i hi
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hs.1 i
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇ _ hi.2.le⟩
  filter_upwards [dense_boundary s K' (c₁ / 4) (by positivity) hBS hp, hP'] with i hi hi'
  exact ⟨K' i, hi'.2.le, hi⟩

/-- Growing scale: the transition at `K'` is `o(S)`. -/
theorem transition_littleO (hs : s.Base) (hc₁ : 0 < c₁) {δ₀ : ℝ} (hδ : 0 < δ₀)
    (hP : PureWidths s K) (hP' : PureWidths s K') (hA : AssumptionA s K c₁)
    (hS : Tendsto S atTop atTop)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : AcceptedAt s K K' S) : LittleO (ShortWidth s δ₀ K') S := by
  obtain ⟨C, hC, hv⟩ := h.move
  intro κ hκ
  let J' (i : ℕ) : Finset ℤ := (Icc ⌈κ / 2 * S i⌉₊ ⌊κ * S i⌋₊).map
    ⟨fun l : ℕ => -(l : ℤ), fun _ _ h => by simpa using h⟩
  have hJ' (i : ℕ) (l : ℤ) : l ∈ J' i → ∃ k : ℕ, κ / 2 * S i ≤ k ∧ k ≤ ⌊κ * S i⌋₊ ∧
      l = -(k : ℤ) := by
    intro hl
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hl
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hk
    exact ⟨k, Nat.ceil_le.mp h₁, h₂, rfl⟩
  have hbig : ∀ᶠ i in atTop, max 1 (8 / κ) ≤ S i := hS.eventually_ge_atTop _
  have hcard : ∀ᶠ i in atTop, κ / 4 * S i ≤ (J' i).card := by
    filter_upwards [hbig] with i hS
    have hS₁ : 1 ≤ S i := (le_max_left _ _).trans hS
    have hS₂ : 8 ≤ κ * S i := by
      have := (le_max_right _ _).trans hS
      rw [div_le_iff₀ hκ] at this; linarith
    have h₁ := Nat.ceil_lt_add_one (show 0 ≤ κ / 2 * S i by positivity)
    have h₂ := Nat.lt_floor_add_one (κ * S i)
    have h₃ : ⌈κ / 2 * S i⌉₊ ≤ ⌊κ * S i⌋₊ + 1 := by
      exact_mod_cast (show (⌈κ / 2 * S i⌉₊ : ℝ) ≤ ⌊κ * S i⌋₊ + 1 by linarith)
    dsimp only [J']
    rw [card_map, Nat.card_Icc, Nat.cast_sub h₃]
    push_cast
    linarith
  have hrej := some_rank_accepted hs hc₁ hP hP' hA
    (by filter_upwards [hbig] with i h using (le_max_left _ _).trans h) hSH hC hv
    (J' := J') (κ := κ) hκ (by
      filter_upwards [hbig, hcard] with i hS hcard
      have hS₁ : 1 ≤ S i := (le_max_left _ _).trans hS
      refine ⟨card_pos.mp ?_, fun l hl => ?_⟩
      · exact_mod_cast (show (0 : ℝ) < (J' i).card from lt_of_lt_of_le (by positivity) hcard)
      · obtain ⟨k, _, h₂, rfl⟩ := hJ' i l hl
        push_cast
        rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        exact (Nat.cast_le.mpr h₂).trans (Nat.floor_le (by positivity))) (by
      intro ζ hζ B hB
      let ζ' := min (κ / 2) (ζ * κ / 4)
      filter_upwards [h.far ζ' (by positivity) B hB, hbig, hcard] with i h hS hcard j hj
      have hS₁ : 1 ≤ S i := (le_max_left _ _).trans hS
      refine (density_mono_event fun X _ hX => ⟨hX.1, ?off⟩).trans ((h j hj).trans ?size)
      case off =>
        obtain ⟨k, h₁, _, h₃⟩ := hJ' i _ hX.2
        rw [h₃]; push_cast
        have := mul_le_mul_of_nonneg_right (min_le_left (κ / 2) (ζ * κ / 4))
          (show 0 ≤ S i by linarith)
        change ζ' * S i ≤ _ at this
        linarith
      case size =>
        refine (min_le_right _ _).trans ?_
        rw [le_div_iff₀ (by linarith)]
        have := mul_le_mul_of_nonneg_left hcard hζ.le
        linarith)
  filter_upwards [hrej δ₀ hδ, hbig] with i hr hS
  have hS₁ : 1 ≤ S i := (le_max_left _ _).trans hS
  obtain ⟨l, hl, hr⟩ := hr
  obtain ⟨k, h₁, h₂, rfl⟩ := hJ' i l hl
  have hk : 1 ≤ k := by
    have : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) h₁
    exact_mod_cast this
  have htr : (Split.pure (s.params i) (K' i)).transition (s.family i) δ₀ ≤ k := by
    refine Nat.sInf_le ⟨hk, ?_⟩
    refine le_trans (le_of_eq ?_) hr
    unfold Split.reject density
    rw [sdiff_eq_filter]
  unfold ShortWidth
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by linarith)]
  exact (Nat.cast_le.mpr (htr.trans h₂)).trans (Nat.floor_le (by positivity))

/-- **§28.3.** With `S` the transition of a minimal width, acceptance up to `o(S)` at a
nearby width gives an eventual block. -/
theorem block_of_acceptedAt (hs : s.Base) (hc₁ : 0 < c₁) {δ₀ : ℝ} (hδ : 0 < δ₀)
    (hP : PureWidths s K) (hP' : PureWidths s K') (hA : AssumptionA s K c₁)
    (hClose : RelClose s K) (hMin : MinimalWidth s δ₀ K)
    (h : AcceptedAt s K K' (ShortWidth s δ₀ K)) : s.EventuallyBlock := by
  have hSH := short_width_scale_small hs hP hc₁ hδ hA rank_ratios hClose
  have hS₁ (i : ℕ) : 1 ≤ ShortWidth s δ₀ K i := by
    have := (transition_spec (Split.pure (s.params i) (K i)) (s.family i) hδ.le).1
    unfold ShortWidth
    exact_mod_cast this
  by_contra hcon
  have hfreq : ∃ᶠ i in atTop, ¬ IsBlock (s.params i) (s.family i) := not_eventually.mp hcon
  obtain ⟨φ, hφ, hno⟩ := extraction_of_frequently_atTop hfreq
  have reduce {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : (s.subseq ψ).Base ∧
      PureWidths (s.subseq ψ) (K ∘ ψ) ∧ PureWidths (s.subseq ψ) (K' ∘ ψ) ∧
      AssumptionA (s.subseq ψ) (K ∘ ψ) c₁ ∧ RelClose (s.subseq ψ) (K ∘ ψ) ∧
      Tendsto (fun i => (ShortWidth s δ₀ K ∘ ψ) i *
        (Split.pure ((s.subseq ψ).params i) ((K ∘ ψ) i)).H) atTop (𝓝 0) := by
    have ht := hψ.tendsto_atTop
    refine ⟨Sequence.base_subseq hs hψ, ht.eventually hP, ht.eventually hP', ?_,
      hClose.subseq hψ, hSH.comp ht⟩
    refine ⟨hA.1.comp ht, ht.eventually hA.2.1, hA.2.2.1.comp ht, ?_⟩
    rcases hA.2.2.2 with h | ⟨⟨⟨C, hC, h₁⟩, ⟨C', hC', h₂⟩⟩, ⟨C'', hC'', h₃⟩⟩
    · exact Or.inl (h.comp ht)
    · exact Or.inr ⟨⟨⟨C, hC, ht.eventually h₁⟩, ⟨C', hC', ht.eventually h₂⟩⟩,
        ⟨C'', hC'', ht.eventually h₃⟩⟩
  by_cases hb : ∃ M : ℝ, ∃ᶠ i in atTop, ShortWidth s δ₀ K (φ i) ≤ M
  · obtain ⟨M, hM⟩ := hb
    obtain ⟨ψ, hψ, hM⟩ := extraction_of_frequently_atTop hM
    have hφψ := hφ.comp hψ
    obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ := reduce hφψ
    have hblock := block_of_bounded_scale r₁ hc₁ r₂ r₃ r₄ r₅
      (Eventually.of_forall fun i => hS₁ _) (Eventually.of_forall hM) r₆ (h.subseq hφψ)
    obtain ⟨i, hi⟩ := hblock.exists
    exact hno (ψ i) hi
  · push_neg at hb
    have hT : Tendsto (ShortWidth s δ₀ K ∘ φ) atTop atTop := by
      refine tendsto_atTop.mpr fun M => ?_
      exact (hb M).mono fun i hi => le_of_lt hi
    obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ := reduce hφ
    obtain ⟨C, hC, hv⟩ := h.move
    exact hMin φ hφ C hC (K' ∘ φ) r₃ (hφ.tendsto_atTop.eventually hv)
      (transition_littleO r₁ hc₁ hδ r₂ r₃ r₄ hT r₆ (h.subseq hφ))

end WindowShort
