module

public import Joined.BridgeIsometry
public import Joined.BridgeUniform

@[expose] public section

/-! The exact joint sampling law. The finite marginal and isometry
transfer are reused from earlier work on this problem.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Diffuse

/-- The product normal law on `ℝⁿ` through `lmarginal`. -/
lemma lintegral_ext0 {n : ℕ} {f : (ℕ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Fin n → ℝ, f (ext0 x) ∂Measure.pi (fun _ => gam) =
      (∫⋯∫⁻_(range n), f ∂gams) (fun _ => 0) := by
  have hext : Measurable (ext0 : (Fin n → ℝ) → ℕ → ℝ) := by
    refine measurable_pi_iff.2 fun m => ?_
    unfold ext0
    split_ifs with h
    · exact measurable_pi_apply _
    · exact measurable_const
  have h1 := lmarginal_image (μ := gams) (e := (Fin.val : Fin n → ℕ)) Fin.val_injective univ
    (f := fun x => f (ext0 x)) (hf.comp hext) (fun _ => 0)
  rw [lmarginal_univ] at h1
  have himg : (univ : Finset (Fin n)).image Fin.val = range n := by
    ext m; simp only [mem_image, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun h => ⟨⟨m, h⟩, rfl⟩⟩
  rw [himg] at h1
  refine h1.symm.trans ?_
  have h2 := lmarg_eq (S := range n) (w := fun _ => (0 : ℝ)) (c := 1)
    (f := fun y : ℕ → ℝ => f (ext0 fun i : Fin n => y i)) (g := f) hf fun y hy => by
      have : (ext0 fun i : Fin n => y i) = y := by
        funext m; unfold ext0
        split_ifs with h
        · rfl
        · exact (hy m (by simpa using h)).symm
      rw [this, one_mul]
  rw [one_mul] at h2
  exact h2

lemma measurable_ext0 {n : ℕ} : Measurable (ext0 : (Fin n → ℝ) → ℕ → ℝ) := by
  refine measurable_pi_iff.2 fun m => ?_
  unfold ext0
  split_ifs with h
  · exact measurable_pi_apply _
  · exact measurable_const

/-- Transfer of probabilities from the normal vector to the independent coordinates. -/
lemma stdGaussian_apply {n : ℕ} (hn : 1 ≤ n) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) A =
      Measure.pi (fun _ : Fin n => gam) {x | giso n hn (WithLp.toLp 2 x) ∈ A} := by
  have hm : Measurable (giso n hn) := (giso n hn).continuous.measurable
  rw [← stdGaussian_map (giso n hn), Measure.map_apply hm hA, ← map_pi_eq_stdGaussian,
    Measure.map_apply (by fun_prop) (hm hA)]
  rfl

/-- The marked set of the coupling as a function of the normal vector. -/
noncomputable def cset (n : ℕ) (hn : 1 ≤ n) (d : ℕ) (g : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => i.1 ∈ bridgeBuild n 0 d (ext0 ((giso n hn).symm g).ofLp)

lemma cset_map {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (g : EuclideanSpace ℝ (Fin n)) :
    (cset n hn d g).map Fin.valEmbedding = bridgeBuild n 0 d (ext0 ((giso n hn).symm g).ofLp) := by
  ext m
  simp only [cset, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro h
    have := mem_Ico.1 (bridgeBuild_subset _ _ _ _ h)
    exact ⟨⟨m, by omega⟩, h, rfl⟩

lemma cset_card {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) (g : EuclideanSpace ℝ (Fin n)) :
    (cset n hn d g).card = d := by
  rw [← card_map Fin.valEmbedding, cset_map, bridgeBuild_card _ _ _ _ hd]

lemma cset_eq_iff {n d : ℕ} (hn : 1 ≤ n) (g : EuclideanSpace ℝ (Fin n)) (D : Finset (Fin n)) :
    cset n hn d g = D ↔ bridgeBuild n 0 d (ext0 ((giso n hn).symm g).ofLp) = D.map Fin.valEmbedding := by
  rw [← cset_map hn, map_inj]

lemma measurableSet_cset {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (D : Finset (Fin n)) :
    MeasurableSet {g | cset n hn d g = D} := by
  have h1 : Measurable fun g => ext0 ((giso n hn).symm g).ofLp :=
    measurable_ext0.comp ((by fun_prop : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → _)).comp
      (giso n hn).symm.continuous.measurable)
  have := h1 ((measurable_bridgeBuild n 0 d) (measurableSet_singleton (D.map Fin.valEmbedding)))
  refine (congrArg MeasurableSet ?_).mp this
  ext g; exact (cset_eq_iff hn g D).symm

/-- The marked set is uniform. -/
theorem cset_uniform {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) (D : Finset (Fin n)) (hD : D.card = d) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {g | cset n hn d g = D} = 1 / (n.choose d : ℝ) := by
  have h1 : {x : Fin n → ℝ | giso n hn (WithLp.toLp 2 x) ∈ {g | cset n hn d g = D}} =
      ext0 ⁻¹' {w | bridgeBuild n 0 d w = D.map Fin.valEmbedding} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, cset_eq_iff, LinearIsometryEquiv.symm_apply_apply]; rfl
  have hm : MeasurableSet {w : ℕ → ℝ | bridgeBuild n 0 d w = D.map Fin.valEmbedding} :=
    (measurable_bridgeBuild n 0 d) (measurableSet_singleton (D.map Fin.valEmbedding))
  have h2 := uniform_aux n 0 d (D.map Fin.valEmbedding) (range n) (fun _ => 0) (fun _ => 1)
    measurable_const (fun _ _ _ => rfl) (fun m _ h => mem_range.2 (by omega)) hd
    (fun m hm => by
      obtain ⟨i, _, rfl⟩ := mem_map.1 hm
      exact mem_Ico.2 ⟨Nat.zero_le _, by have := i.2; simp⟩) (by rw [card_map, hD])
  simp only [mul_one] at h2
  rw [← lintegral_ext0 (measurable_ind _ _ _ _)] at h2
  have h3 : ∀ x : Fin n → ℝ, ind n 0 d (D.map Fin.valEmbedding) (ext0 x) =
      (ext0 ⁻¹' {w | bridgeBuild n 0 d w = D.map Fin.valEmbedding}).indicator (fun _ => 1) x := fun x => by
    by_cases h : bridgeBuild n 0 d (ext0 x) = D.map Fin.valEmbedding
    · rw [ind, ite_eq_left h, Set.indicator_of_mem (by exact h)]
    · rw [ind, ite_eq_right h, Set.indicator_of_notMem (by exact h)]
  rw [lintegral_congr h3, lintegral_indicator_const (measurable_ext0 hm), one_mul] at h2
  rw [Measure.real, stdGaussian_apply hn (measurableSet_cset hn d D), h1, h2]
  simp [lmarginal]

def IsUniformSlice {M k : ℕ} (μ : Measure (Finset (Fin M))) : Prop :=
  μ (↑(slice M k)) = 1 ∧
    ∀ X ∈ slice M k, μ {X} = ENNReal.ofReal (1 / (M.choose k : ℝ))

/-- The pushforward of the Gaussian under the sampled row and its
unchanged Gaussian coordinate has the exact marginals. -/
theorem bridge_transport_marginals (n d : ℕ) (hn : 1 ≤ n) (hd : d ≤ n) :
    let ν := (stdGaussian (Vec n)).map (fun g => (cset n hn d g,g))
    IsUniformSlice (k := d) (ν.map Prod.fst) ∧ ν.map Prod.snd = stdGaussian (Vec n) := by
  let X := cset n hn d
  let γ := stdGaussian (Vec n)
  let ν := γ.map (fun g => (X g,g))
  have hX : Measurable X := measurable_to_countable'
    (measurableSet_cset hn d)
  have hpair : Measurable (fun g : Vec n => (X g,g)) := hX.prodMk measurable_id
  have hμ₁ : ν.map Prod.fst = γ.map X := by
    rw [Measure.map_map measurable_fst hpair]
    rfl
  have hμ₂ : ν.map Prod.snd = γ := by
    rw [Measure.map_map measurable_snd hpair]
    exact Measure.map_id
  change IsUniformSlice (k := d) (ν.map Prod.fst) ∧ ν.map Prod.snd = γ
  refine ⟨?_,hμ₂⟩
  rw [hμ₁]
  constructor
  · have hpre : X ⁻¹' (↑(slice n d) : Set (Finset (Fin n))) = Set.univ := by
      ext g
      simp [X, slice, cset_card hn hd]
    rw [Measure.map_apply hX MeasurableSet.of_discrete, hpre, measure_univ]
  · intro D hD
    rw [Measure.map_apply hX (measurableSet_singleton _), ← ofReal_measureReal]
    exact congrArg ENNReal.ofReal (cset_uniform hn hd D (mem_powersetCard.mp hD).2)

/-- The recursive sampler and its Gaussian coordinate isometry give
the two exact marginals of the bridge coupling. -/
theorem bridge_exact_marginals (n d : ℕ) (hn : 1 ≤ n) (hd : d ≤ n) :
    ∃ μ : Measure (Finset (Fin n) × Vec n),
      IsUniformSlice (k := d) (μ.map Prod.fst) ∧ μ.map Prod.snd = stdGaussian (Vec n) := by
  exact ⟨_,bridge_transport_marginals n d hn hd⟩

end Diffuse
