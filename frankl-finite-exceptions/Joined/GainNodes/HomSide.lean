module

public import Joined.GainNodes.HomReads
public import Joined.WindowMerge.PathMixtureIntegral
public import Joined.WindowPair.StartBound

@[expose] public section

/-! The path of a pair of rows in the merge experiment as a mean over the count and the slots. -/

open MeasureTheory Finset WindowMerge WindowPair WindowHomogeneous
open scoped BigOperators ENNReal

set_option synthInstance.maxSize 256
namespace GainNodes
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton finsetMeasurable
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

theorem edges_triple {Λ : Type*} (v : Λ → ℝ) (κ u : ℝ) (e : Fin 3 → Λ) (ρ : StartLetters) :
    edgesLaw (fun i => v (e (ρ i))) κ u = tripleLaw v κ u (e (ρ 0)) (e (ρ 1)) (e (ρ 2)) := by
  unfold edgesLaw tripleLaw
  have h (x y : ℝ) : -x- -y = y-x := by ring
  simp only [h]

theorem marks_measurable {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ℝ)
    {H : (ι → StartLetters) → (ι → Marks) → ℝ} (hH : ∀ σ, Measurable (H σ)) :
    Measurable fun y : ι → StartOneTriple =>
      H (fun i => (toEdges u (y i)).1) fun i => (toEdges u (y i)).2 := by
  haveI : MeasurableSingletonClass (ι → StartLetters) := inferInstance
  have hK : Measurable fun z : (ι → StartLetters) × (ι → Marks) => H z.1 z.2 :=
    measurable_from_prod_countable_right fun σ => hH σ
  have h₁ : Measurable fun y : ι → StartOneTriple => fun i => (toEdges u (y i)).1 :=
    Measurable.of_eval fun i =>
      measurable_fst.comp ((toEdges_measurable u).comp (measurable_pi_apply i))
  have h₂ : Measurable fun y : ι → StartOneTriple => fun i => (toEdges u (y i)).2 :=
    Measurable.of_eval fun i =>
      measurable_snd.comp ((toEdges_measurable u).comp (measurable_pi_apply i))
  exact hK.comp (h₁.prodMk h₂)

/-- The product of the start laws on `[-L,L]` seen in `[-u,u]`. -/
theorem product_mean {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → Fin 3 → ℝ) {κ L u : ℝ}
    (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hL : u ≤ L)
    (hw : ∀ i (e : StartLetters), 0 ≤ startUnmarkedMass (w i) κ (-L) L (e 0) (e 1) (e 2))
    {H : (ι → StartLetters) → (ι → Marks) → ℝ} (hH : ∀ σ, Measurable (H σ)) {D : ℝ}
    (hD : ∀ σ x, |H σ x| ≤ D) :
    (∫ y, H (fun i => (toEdges u (y i)).1) (fun i => (toEdges u (y i)).2)
        ∂Measure.pi fun i => startOneTripleMeasure (w i) κ (-L) L) =
      av fun σ : ι → StartLetters => ∫ x, H σ x
        ∂Measure.pi fun i => tripleLaw (w i) κ u (σ i 0) (σ i 1) (σ i 2) := by
  haveI (i : ι) (σ : StartLetters) := triple_finite (w i) κ u (σ 0) (σ 1) (σ 2)
  haveI (i : ι) : IsProbabilityMeasure (startOneTripleMeasure (w i) κ (-L) L) :=
    start_one_triple_probability _ _ _ _ (by linarith) hκ (hw i)
  have hmap (i : ι) : (startOneTripleMeasure (w i) κ (-L) L).map (toEdges u) =
      ∑ σ : StartLetters, ENNReal.ofReal (1/6) •
        (tripleLaw (w i) κ u (σ 0) (σ 1) (σ 2)).map fun x => (σ,x) := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF (toEdges_measurable u),triple_law (w i) hκ hu hL (hw i) hF,
      lintegral_finsetSum_measure]
    refine sum_congr rfl fun σ _ => ?_
    rw [lintegral_smul_measure,lintegral_map hF measurable_prodMk_left,smul_eq_mul]
    congr 2
    exact edges_triple (w i) κ u id σ
  let K (y : ι → StartLetters × Marks) : ℝ := H (fun i => (y i).1) fun i => (y i).2
  have h₂ : Measurable fun y : ι → StartLetters × Marks => fun i => (y i).2 :=
    Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  have hK : Measurable K := by
    haveI : MeasurableSingletonClass (ι → StartLetters) := inferInstance
    have h₁ : Measurable fun y : ι → StartLetters × Marks => fun i => (y i).1 :=
      Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
    exact (measurable_from_prod_countable_right fun σ => hH σ :
      Measurable fun z : (ι → StartLetters) × (ι → Marks) => H z.1 z.2).comp (h₁.prodMk h₂)
  have hm : Measurable fun y : ι → StartOneTriple => fun i => toEdges u (y i) :=
    Measurable.of_eval fun i => (toEdges_measurable u).comp (measurable_pi_apply i)
  have hc : (Fintype.card (ι → StartLetters) : ℝ) = 6^Fintype.card ι := by
    rw [Fintype.card_fun,Fintype.card_perm,Fintype.card_fin]; norm_num [Nat.factorial]
  haveI (i : ι) : IsFiniteMeasure ((startOneTripleMeasure (w i) κ (-L) L).map (toEdges u)) :=
    Measure.isFiniteMeasure_map _ _
  have hl := Measure.pi_map_pi (μ := fun i => startOneTripleMeasure (w i) κ (-L) L)
    fun i => (toEdges_measurable u).aemeasurable
  change (∫ y : ι → StartOneTriple, K (fun i => toEdges u (y i)) ∂_) = _
  have h₀ := integral_map (μ := Measure.pi fun i => startOneTripleMeasure (w i) κ (-L) L)
    (φ := fun (y : ι → StartOneTriple) i => toEdges u (y i)) (f := K)
    hm.aemeasurable hK.aestronglyMeasurable
  rw [← h₀,hl]
  simp only [hmap]
  rw [pi_mixture _ (fun _ => ENNReal.ofReal_ne_top),integral_finsetSum_measure]
  · unfold av
    rw [sum_div]
    refine sum_congr rfl fun σ _ => ?_
    have hs : Measurable fun x : ι → Marks => fun i => (σ i,x i) :=
      Measurable.of_eval fun i => measurable_const.prodMk (measurable_pi_apply i)
    have hp := Measure.pi_map_pi (μ := fun i => tripleLaw (w i) κ u (σ i 0) (σ i 1) (σ i 2))
      (f := fun i (x : Marks) => (σ i,x)) fun i => measurable_prodMk_left.aemeasurable
    rw [integral_smul_measure,← hp,integral_map hs.aemeasurable hK.aestronglyMeasurable,
      prod_const,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,hc,card_univ,
      one_div,inv_pow,inv_mul_eq_div]
  · intro σ _
    refine Integrable.smul_measure ?_ (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
    exact Integrable.of_bound hK.aestronglyMeasurable D (Filter.Eventually.of_forall fun y => hD _ _)

variable {d k N : ℕ} {v : Fin N → ℝ} {κ u τ R z L : ℝ} {Ψ : Path N → Path N → ℝ}

section
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq U] [DecidableEq V]
  [DecidableEq W]

/-- The rows of the merge at a fixed count, over all orders. -/
theorem count_side {n : ℕ} (hn : n ≤ d) (slot : (Fin n × Fin 3) ↪ U ⊕ (V ⊕ W))
    (h₁ : ∀ i j, (∃ x, slot (i,j) = .inl x) ↔ j = 0)
    (h₂ : ∀ i j, (∃ x, slot (i,j) = .inr (.inl x)) ↔ j = 1)
    (hU : Fintype.card U = d) (hV : Fintype.card V = d) (hW : Fintype.card W = d+k)
    (hΨ : Obs R Ψ) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hL : u ≤ L) (hv : ∀ x, |v x| ≤ τ)
    (h : 4*κ*τ*u ≤ 1) (hR : R ≤ u) (hz : |z| ≤ u)
    (hw : ∀ (e : U ⊕ (V ⊕ W) ≃ Fin N) i (o : StartLetters),
      0 ≤ startUnmarkedMass (paddedScores slot e v i) κ (-L) L (o 0) (o 1) (o 2)) :
    (av fun e : U ⊕ (V ⊕ W) ≃ Fin N => ∫ x : Fin (n+1) → StartOneTriple,
        Ψ (splitA slot e Sum.inl x) (fun s => splitB slot e (Sum.inr ∘ Sum.inl) x s (z-s))
          ∂Measure.pi fun i => startOneTripleMeasure (paddedScores slot e v i) κ (-L) L) =
      countMean d k Ψ z v κ u n := by
  obtain ⟨π,hπ,hA,hB⟩ := pos_equiv slot h₁ h₂ hU hV hW
  let J := slotSet d (range n)
  have key (e : PPos d k ≃ Fin N) : ∫ x : Fin (n+1) → StartOneTriple,
      Ψ (splitA slot (π.symm.trans e) Sum.inl x)
        (fun s => splitB slot (π.symm.trans e) (Sum.inr ∘ Sum.inl) x s (z-s))
          ∂(Measure.pi fun i => startOneTripleMeasure (paddedScores slot (π.symm.trans e) v i) κ
            (-L) L) = av fun σ : J → StartLetters =>
        ∫ x, Ψ (pathX aPos bPos ((slotPerm σ).trans e) x)
          (pathY aPos bPos oPos ((slotPerm σ).trans e) x z)
            ∂Measure.pi fun i : J => slotLaw v κ u ((slotPerm σ).trans e) i.1 := by
    let w (i : J) (a : Fin 3) := v (e (slotPos (i,a)))
    let j (i : J) : Fin (n+1) := (slotIx n i).succ
    have hj : Function.Injective j := fun a b h => slotIx_inj n (Fin.succ_injective _ h)
    have hp (i : J) : paddedScores slot (π.symm.trans e) v (j i) = w i := by
      funext a
      change v (e (π.symm (slot (slotIx n i,a)))) = _
      rw [← hπ,Equiv.symm_apply_apply]
    haveI (i : Fin (n+1)) : IsProbabilityMeasure (startOneTripleMeasure
        (paddedScores slot (π.symm.trans e) v i) κ (-L) L) :=
      start_one_triple_probability _ _ _ _ (by linarith) hκ (hw _ i)
    let H (σ : J → StartLetters) (x : J → Marks) : ℝ :=
      Ψ (pathX aPos bPos ((slotPerm σ).trans e) x) (pathY aPos bPos oPos ((slotPerm σ).trans e) x z)
    have hH (σ) : Measurable (H σ) := hΨ.path_measurable _ _ _ _ _
    have e₁ (x : Fin (n+1) → StartOneTriple) : Ψ (splitA slot (π.symm.trans e) Sum.inl x)
        (fun s => splitB slot (π.symm.trans e) (Sum.inr ∘ Sum.inl) x s (z-s)) =
        H (fun i => (toEdges u (x (j i))).1) fun i => (toEdges u (x (j i))).2 := by
      refine hΨ.congr _ _ _ _ (fun s hs => ?_) fun s hs => ?_
      · have hs' : |s| ≤ u := (abs_le.mpr hs).trans hR
        change paddedRow _ _ _ _ _ = pathAt (rowA d k) aPos bPos ((slotPerm _).trans e) (marks₁ _) s
        rw [rowA_letters,padded_letters hn slot π hπ e Sum.inl (rowA d k)
          (fun p => (hA p).trans ⟨fun ⟨x,h⟩ => ⟨x,h.symm⟩,fun ⟨x,h⟩ => ⟨x,h.symm⟩⟩) 0 (fun i j => by
            rw [hA,hπ,h₁])]
        refine congrArg (letterRow (rowA d k) (aPos (J := J)) e) (funext fun i => ?_)
        exact (toEdges_A hs' _).symm
      · have hs' : |s| ≤ u := (abs_le.mpr hs).trans hR
        change paddedRow _ _ _ _ _ = pathMid (rowB d k) aPos bPos oPos ((slotPerm _).trans e) _ s z
        rw [rowB_letters _ _ _ fun i => toEdges_excl hs' hz _,
          padded_letters hn slot π hπ e (Sum.inr ∘ Sum.inl) (rowB d k)
          (fun p => (hB p).trans ⟨fun ⟨x,h⟩ => ⟨x,h.symm⟩,fun ⟨x,h⟩ => ⟨x,h.symm⟩⟩) 1 (fun i j => by
            rw [hB,hπ,h₂])]
        refine congrArg (letterRow (rowB d k) (bPos (J := J)) e) (funext fun i => ?_)
        exact (toEdges_B hs' hz _).symm
    let K (y : J → StartOneTriple) : ℝ := H (fun i => (toEdges u (y i)).1) fun i => (toEdges u (y i)).2
    have hK : Measurable K := marks_measurable u hH
    have e₂ (x : Fin (n+1) → StartOneTriple) := (e₁ x).trans (show _ = K fun i => x (j i) from rfl)
    refine (integral_congr_ae (Filter.Eventually.of_forall e₂)).trans ?_
    have hc := pi_comp (fun i => startOneTripleMeasure (paddedScores slot (π.symm.trans e) v i) κ
      (-L) L) j hj
    have mj : Measurable fun (x : Fin (n+1) → StartOneTriple) (i : J) => x (j i) :=
      Measurable.of_eval fun i => measurable_pi_apply _
    rw [← integral_map (f := K) mj.aemeasurable hK.aestronglyMeasurable]
    rw [hc]
    simp only [hp]
    refine (product_mean w hκ hu hL (fun i o => ?_) hH (D := 1) fun σ x => hΨ.abs_le _ _).trans ?_
    · rw [← hp]; exact hw _ _ _
    · refine av_congr fun σ => ?_
      congr 2
      funext i
      unfold slotLaw
      change tripleLaw v κ u (e (slotPos (i,σ i 0))) (e (slotPos (i,σ i 1))) (e (slotPos (i,σ i 2))) = _
      simp only [Equiv.trans_apply,← slotPerm_pos]
      rfl
  rw [← av_equiv (⟨fun e => π.symm.trans e,fun e => π.trans e,fun e => by ext; simp,
    fun e => by ext; simp⟩ : (PPos d k ≃ Fin N) ≃ (U ⊕ (V ⊕ W) ≃ Fin N))]
  refine (av_congr key).trans ?_
  rw [← av_slotPerm (J := J) (F := fun e => ∫ x, Ψ (pathX aPos bPos e x) (pathY aPos bPos oPos e x z)
    ∂Measure.pi fun i : J => slotLaw v κ u e i.1)]
  unfold countMean slotMean
  refine av_congr fun e => ?_
  refine (sub_mean (j := fun i : J => i.1) Subtype.val_injective
    (F := univ.filter fun i : Fin d => i.val < n) (fun i => ?_) hΨ hκ hu hv h hR hz e).symm
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro hi; exact ⟨⟨i,by simp [J,slotSet,hi]⟩,rfl⟩
  · rintro ⟨i',rfl⟩
    have := i'.2
    simpa [J,slotSet] using this
end

end
end GainNodes
