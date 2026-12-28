module

public import Joined.WindowPair.StartSlots

@[expose] public section

/-! 13.4 for the rows of the pair at a fixed count, averaged over the orders. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators ENNReal

attribute [local instance] startLettersMeasurable startLettersSingleton finsetMeasurable
attribute [local irreducible] pathAt pathMid

variable {d k N : ℕ} {l R u κ τ : ℝ} {v : Fin N → ℝ} {J : Finset (Fin d)} {T U : Type*}

/-- The row `A` at the times `t`. -/
noncomputable def readA (t : T → ℝ) (e : PPos d k ≃ Fin N) (x : J → (ℝ × ℝ) × (ℝ × ℝ)) (j : T) :
    Finset (Fin N) := pathAt (rowA d k) aPos bPos e (marks₁ x) (t j)

/-- The row `B` started at `s`, at the relative times `r`. -/
noncomputable def readB (r : U → ℝ) (s : ℝ) (e : PPos d k ≃ Fin N)
    (x : J → (ℝ × ℝ) × (ℝ × ℝ)) (j : U) : Finset (Fin N) :=
  pathMid (rowB d k) aPos bPos oPos e x s (s+r j)

theorem readA_measurable (t : T → ℝ) (e : PPos d k ≃ Fin N) :
    Measurable (readA (J := J) t e) :=
  Measurable.of_eval fun _ => pathAt_measurable _ _ _ e marks₁_measurable measurable_const

theorem readB_measurable (r : U → ℝ) (s : ℝ) (e : PPos d k ≃ Fin N) :
    Measurable (readB (J := J) r s e) :=
  Measurable.of_eval fun _ => pathMid_measurable _ _ _ _ e measurable_id measurable_const
    measurable_const

/-- The rows as functions of the letters, with the slots numbered by `Fin n`. -/
noncomputable def lettersOf (S : Finset (PPos d k)) (p : J → PPos d k) (e : PPos d k ≃ Fin N)
    (y : T → Fin J.card → Fin 3) (j : T) : Finset (Fin N) :=
  letterRow S p e fun i => y j (J.equivFin i)

theorem lettersOf_measurable (S : Finset (PPos d k)) (p : J → PPos d k) (e : PPos d k ≃ Fin N) :
    Measurable (lettersOf (T := T) S p e) :=
  Measurable.of_eval fun j => (measurable_of_finite fun y : Fin J.card → Fin 3 =>
    letterRow S p e fun i => y (J.equivFin i)).comp (measurable_pi_apply j)

/-- The scores of the labels of the slots. -/
noncomputable def slotScores (J : Finset (Fin d)) (v : Fin N → ℝ) (e : PPos d k ≃ Fin N)
    (i : Fin J.card) (a : Fin 3) : ℝ := v (e (slotPos (J.equivFin.symm i,a)))

theorem slot_start_probability (h : PairWindow d k N v κ τ l R u) (e : PPos d k ≃ Fin N) (i : J) :
    IsProbabilityMeasure (startOneTripleMeasure (fun a => v (e (slotPos (i,a)))) κ (-u) u) := by
  have := h.u0; have := h.κ0; have := h.τ0; have := h.clip
  refine start_one_triple_probability _ κ (-u) u (by linarith) h.κ0.le fun σ => ?_
  unfold startUnmarkedMass
  have g (x y : Fin N) := gap_add_le h.hv x y
  have e₁ (x y : Fin N) : -v x- -v y = v y-v x := by ring
  simp only [e₁] at g
  have h₁ := mul_le_mul_of_nonneg_left (g (e (slotPos (i,σ 0))) (e (slotPos (i,σ 1))))
    (mul_pos h.κ0 h.u0).le
  have h₂ := mul_le_mul_of_nonneg_left (g (e (slotPos (i,σ 1))) (e (slotPos (i,σ 2))))
    (mul_pos h.κ0 h.u0).le
  linarith

/-- The rows of the pair, read from the start model. -/
theorem read_start (h : PairWindow d k N v κ τ l R u) (t : T → ℝ) (r : U → ℝ) {s : ℝ}
    (ht : ∀ j, |t j| ≤ u) (hs : |s| ≤ u) (hr : ∀ j, |s+r j| ≤ u)
    {H : (T → Finset (Fin N)) × (U → Finset (Fin N)) → ℝ} (hH : Measurable H) {D : ℝ}
    (hD : ∀ y, |H y| ≤ D) :
    (av fun e : PPos d k ≃ Fin N => ∫ x : J → (ℝ × ℝ) × (ℝ × ℝ),
        H (readA t e x,readB r s e x) ∂markLaw v κ u e) =
      av fun e : PPos d k ≃ Fin N => ∫ y,
        H (lettersOf (rowA d k) (aPos (J := J)) e (startPathAStrict t y),
          lettersOf (rowB d k) (bPos (J := J)) e (startPathBStrict r s y))
        ∂startTripleProduct J.card (slotScores J v e) κ (-u) u := by
  rw [av_slotPerm (J := J)]
  refine av_congr fun e => ?_
  let w (i : J) (a : Fin 3) := v (e (slotPos (i,a)))
  haveI (i : J) : IsProbabilityMeasure (startOneTripleMeasure (w i) κ (-u) u) :=
    slot_start_probability h e i
  let G (σ : J → StartLetters) (x : J → (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
    H (fun j => letterRow (rowA d k) aPos e fun i => letterA (σ i) (x i) (t j),
      fun j => letterRow (rowB d k) bPos e fun i => letterB (σ i) (x i) s (s+r j))
  have mA (σ : StartLetters) (a : ℝ) : Measurable fun x => letterA σ x a :=
    Measurable.ite (moved_measurable.preimage (measurable_fst.prodMk measurable_const))
      measurable_const measurable_const
  have mB (σ : StartLetters) (a b : ℝ) : Measurable fun x => letterB σ x a b :=
    Measurable.ite (moved_measurable.preimage (measurable_fst.prodMk measurable_const))
      measurable_const (Measurable.ite
        (moved_measurable.preimage (measurable_snd.prodMk measurable_const))
        measurable_const measurable_const)
  have hG (σ : J → StartLetters) : Measurable (G σ) := by
    refine hH.comp (Measurable.prodMk (Measurable.of_eval fun j => ?_)
      (Measurable.of_eval fun j => ?_))
    · exact (measurable_of_finite fun y : J → Fin 3 => letterRow (rowA d k) aPos e y).comp
        (Measurable.of_eval fun i => (mA _ _).comp (measurable_pi_apply i))
    · exact (measurable_of_finite fun y : J → Fin 3 => letterRow (rowB d k) bPos e y).comp
        (Measurable.of_eval fun i => (mB _ _ _).comp (measurable_pi_apply i))
  have h₁ (σ : J → StartLetters) : (∫ x : J → (ℝ × ℝ) × (ℝ × ℝ),
      H (readA t ((slotPerm σ).trans e) x,readB r s ((slotPerm σ).trans e) x)
        ∂markLaw v κ u ((slotPerm σ).trans e)) =
      ∫ x, G σ x ∂Measure.pi fun i => tripleLaw (w i) κ u (σ i 0) (σ i 1) (σ i 2) := by
    have hl : markLaw (J := J) v κ u ((slotPerm σ).trans e) =
        Measure.pi fun i => tripleLaw (w i) κ u (σ i 0) (σ i 1) (σ i 2) := by
      unfold markLaw
      congr 1; funext i
      simp only [Equiv.trans_apply,← slotPos_a,← slotPos_b,← slotPos_o,slotPerm_pos]
      rfl
    rw [← hl]
    refine integral_congr_ae ?_
    filter_upwards [markLaw_good h.κ0.le h.u0.le h.hv h.clip ((slotPerm σ).trans e)] with x hx
    have hB (j : U) (i : J) : ¬(Moved (x i).1 s ∧ Moved (x i).2 (s+r j)) := by
      rintro ⟨a₁,a₂⟩
      rcases (hx i).2.2 with h₀|h₀
      · exact not_moved_noMark hs (h₀ ▸ a₁)
      · exact not_moved_noMark (hr j) (h₀ ▸ a₂)
    change H _ = H _
    congr 2
    · funext j; exact rowA_letters σ e x (t j)
    · funext j; exact rowB_letters σ e x (hB j)
  simp only [h₁]
  rw [← start_product_mean w κ h.u0.le hG fun σ x => hD _]
  let μ (i : Fin J.card) := startOneTripleMeasure (slotScores J v e i) κ (-u) u
  have hμ (i : J) : startOneTripleMeasure (w i) κ (-u) u = μ (J.equivFin i) := by
    unfold μ slotScores; simp only [Equiv.symm_apply_apply]; rfl
  haveI (i : Fin J.card) : IsProbabilityMeasure (μ i) := by
    have := hμ (J.equivFin.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]; infer_instance
  have hp := measurePreserving_piCongrLeft μ J.equivFin
  simp only [hμ]
  unfold startTripleProduct
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hy (i : J) : (MeasurableEquiv.piCongrLeft (fun _ => StartOneTriple) J.equivFin) y
        (J.equivFin i) = y i := Equiv.piCongrLeft_apply_apply _ _ _ _
    change H _ = H _
    congr 2
    · funext j
      unfold lettersOf startPathAStrict
      simp only [hy,signedStart_A (ht j)]
    · funext j
      unfold lettersOf startPathBStrict
      simp only [hy,signedStart_B hs (hr j)]
  · refine (hH.comp (((lettersOf_measurable _ _ e).comp ?_).prodMk
      ((lettersOf_measurable _ _ e).comp ?_))).aestronglyMeasurable
    · exact .of_eval fun j => .of_eval fun i =>
        (start_A_strict_measurable (t j)).comp (measurable_pi_apply i)
    · exact .of_eval fun j => .of_eval fun i =>
        (start_B_strict_measurable s (r j)).comp (measurable_pi_apply i)

end WindowPair
