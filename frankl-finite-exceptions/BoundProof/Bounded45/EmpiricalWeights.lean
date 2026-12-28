module

public import BoundProof.Bounded45.FixedLimit
public import BoundProof.Bounded45.FixedSampling
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

/-! Compare the fixed-deficit lower tail to a product of empirical laws. -/

namespace Bounded45

open Filter Finset MeasureTheory
open scoped Topology ENNReal BigOperators

noncomputable def uniformFin (n : ℕ) : Measure (Fin n) :=
  Measure.uniformOfFinset univ

private theorem uniformFin_probability {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformFin n) := by
  constructor
  simp only [uniformFin, Measure.uniformOfFinset_apply, Set.mem_univ, filter_true,
    card_univ, Fintype.card_fin]
  exact ENNReal.div_self (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

/-- The one-coordinate law, including label positions with zero weight. -/
noncomputable def empiricalWeights {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨(uniformFin n).map w, by
    have := uniformFin_probability hn
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite w).aemeasurable).mpr
      inferInstance⟩

private theorem uniformFin_pi (d n : ℕ) (hn : 0 < n) :
    Measure.pi (fun _ : Fin d => uniformFin n) =
      Measure.uniformOfFinset (univ : Finset (Fin d → Fin n)) := by
  have := uniformFin_probability hn
  apply Measure.ext_of_singleton
  intro f
  rw [Measure.pi_singleton]
  simp [uniformFin, ENNReal.inv_pow]

theorem empiricalWeights_product_tail {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (d : ℕ) (a : ℝ) :
    (iidSum d (empiricalWeights hn w) : Measure ℝ).real (Set.Iic a) =
      (((univ : Finset (Fin d → Fin n)).filter fun f => ∑ j, w (f j) ≤ a).card : ℝ) /
        (n : ℝ) ^ d := by
  classical
  have := uniformFin_probability hn
  have hh (j : Fin d) : AEMeasurable (fun x : Fin n => w x) (uniformFin n) :=
    (measurable_of_finite w).aemeasurable
  have (j : Fin d) : SigmaFinite ((uniformFin n).map w) :=
    (inferInstance : SigmaFinite (empiricalWeights hn w : Measure ℝ))
  have hmap := Measure.pi_map_pi hh
  have hsum : Measurable (fun x : Fin d → ℝ => ∑ j, x j) :=
    (continuous_finsetSum _ fun j _ => continuous_apply j).measurable
  rw [Measure.real, measure_iidSum_Iic]
  change (Measure.pi (fun _ : Fin d => (uniformFin n).map w) {x | ∑ j, x j ≤ a}).toReal = _
  have hset : MeasurableSet {x : Fin d → ℝ | ∑ j, x j ≤ a} := hsum measurableSet_Iic
  rw [← hmap, Measure.map_apply (measurable_of_finite _) hset,
    uniformFin_pi d n hn, Measure.uniformOfFinset_apply]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- Each admissible set in a weighted lower-tail event contributes all its
orderings. The loss in the empirical product law is at most the collision fraction. -/
theorem weightedFiniteTail_le_empirical {n d : ℕ} (hn : 0 < n) (hd : d ≤ n)
    (w : Fin n → ℝ) (a : ℝ) {G : Finset (Finset (Fin n))}
    (hG : ∀ X ∈ G, X.card = d ∧ ∑ x ∈ X, w x ≤ a) :
    (G.card : ℝ) / n.choose d ≤ (iidSum d (empiricalWeights hn w) : Measure ℝ).real
      (Set.Iic a) + (1 - ((distinctTuples d n).card : ℝ) / (n : ℝ) ^ d) := by
  classical
  let E := univ.filter (fun f : Fin d → Fin n => ∑ j, w (f j) ≤ a)
  let GE := (distinctTuples d n).filter fun f => univ.image f ∈ G
  have hg : GE ⊆ E ∩ distinctTuples d n := by
    intro f hf
    obtain ⟨hD, hF⟩ := mem_filter.mp hf
    have hh := (mem_filter.mp hD).2
    have hsum := (hG _ hF).2
    rw [sum_image (fun _ _ _ _ he => hh he)] at hsum
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hsum⟩, hD⟩
  have hGE : GE.card = G.card * d.factorial :=
    card_distinctTuples_event (fun X hX => (hG X hX).1)
  have hnorm : ((GE.card : ℝ) / (distinctTuples d n).card) =
      (G.card : ℝ) / n.choose d := by
    rw [hGE, card_distinctTuples, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      Nat.cast_mul]
    field_simp
  have hle := div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hg))
    (Nat.cast_nonneg (distinctTuples d n).card : (0 : ℝ) ≤ _)
  rw [hnorm] at hle
  rw [empiricalWeights_product_tail]
  change (G.card : ℝ) / n.choose d ≤ (E.card : ℝ) / (n : ℝ) ^ d + _
  have hgap := (abs_le.mp (distinctDensity_gap d n hn hd E)).1
  linarith

/-- Compactly supported one-label laws can be extracted on the unit interval
itself, with no tightness argument. -/
noncomputable def empiricalUnit {n : ℕ} (hn : 0 < n)
    (w : Fin n → Set.Icc (0 : ℝ) 1) : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨(uniformFin n).map w, by
    have := uniformFin_probability hn
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite w).aemeasurable).mpr
      inferInstance⟩

theorem real_empiricalUnit {n : ℕ} (hn : 0 < n) (w : Fin n → Set.Icc (0 : ℝ) 1) :
    (empiricalUnit hn w).map Subtype.val =
      empiricalWeights hn (fun x => (w x : ℝ)) := by
  apply Subtype.ext
  change ((uniformFin n).map w).map Subtype.val = (uniformFin n).map (Subtype.val ∘ w)
  exact Measure.map_map measurable_subtype_coe (measurable_of_finite w)

theorem integral_empiricalUnit {n : ℕ} (hn : 0 < n) (w : Fin n → Set.Icc (0 : ℝ) 1)
    (f : Set.Icc (0 : ℝ) 1 → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂(empiricalUnit hn w : Measure _)) = (∑ x, f (w x)) / n := by
  change (∫ x, f x ∂(uniformFin n).map w) = _
  rw [integral_map (measurable_of_finite w).aemeasurable hf.aestronglyMeasurable]
  unfold uniformFin Measure.uniformOfFinset
  rw [integral_finsetSum_measure]
  · simp only [card_univ, Fintype.card_fin, integral_smul_measure, integral_dirac,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, ← mul_sum, div_eq_mul_inv]
    rw [mul_comm]
  · intro x _
    exact (integrable_dirac (by simp)).smul_measure (by simp [hn.ne'])


/-- The mirrored-label families use natural labels in `range n`. Relabel
them in `Fin n` to use the ordered sampling comparison. -/
theorem mirroredWeightedTail_le_empirical {n d : ℕ} (hn : 0 < n) (hd : d ≤ n)
    (w : ℕ → ℝ) (a : ℝ) {G : Finset (Finset ℕ)}
    (hG : G ⊆ (range n).powersetCard d) (hw : ∀ X ∈ G, ∑ x ∈ X, w x ≤ a) :
    (G.card : ℝ) / n.choose d ≤
      (iidSum d (empiricalWeights hn (fun x : Fin n => w x.val)) : Measure ℝ).real
        (Set.Iic a) + (1 - ((distinctTuples d n).card : ℝ) / (n : ℝ) ^ d) := by
  classical
  let e : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  let emb : Finset (Fin n) ↪ Finset ℕ := ⟨Finset.map e, Finset.map_injective e⟩
  let G' := G.preimage emb emb.injective.injOn
  have hrange : ∀ X ∈ G, X ∈ Set.range emb := by
    intro X hX
    have hsub := (mem_powersetCard.mp (hG hX)).1
    refine ⟨X.preimage e e.injective.injOn, ?_⟩
    change (X.preimage e e.injective.injOn).map e = X
    rw [map_eq_image, image_preimage, filter_eq_self]
    exact fun x hx => ⟨⟨x, mem_range.mp (hsub hx)⟩, rfl⟩
  have hcard : G'.card = G.card := by
    dsimp only [G']
    rw [card_preimage, filter_eq_self.mpr hrange]
  have hG' (X : Finset (Fin n)) (hX : X ∈ G') : X.card = d ∧
      ∑ x ∈ X, w x.val ≤ a := by
    have hmem : X.map e ∈ G := mem_preimage.mp hX
    refine ⟨?_, ?_⟩
    · have := (mem_powersetCard.mp (hG hmem)).2
      rwa [card_map] at this
    · have := hw _ hmem
      rwa [sum_map] at this
  simpa only [hcard] using weightedFiniteTail_le_empirical hn hd (fun x : Fin n => w x.val) a hG'

end Bounded45
