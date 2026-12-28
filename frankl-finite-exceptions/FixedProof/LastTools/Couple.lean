module

public import FixedProof.LastTools.Uniform
public import FixedProof.LastTools.Isometry

@[expose] public section

/-!
# Proposition 13: a coupling of all prefix counts with a normal vector
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LastTools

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
  univ.filter fun i => i.1 ∈ bld n 0 d (ext0 ((giso n hn).symm g).ofLp)

lemma cset_map {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (g : EuclideanSpace ℝ (Fin n)) :
    (cset n hn d g).map Fin.valEmbedding = bld n 0 d (ext0 ((giso n hn).symm g).ofLp) := by
  ext m
  simp only [cset, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro h
    have := mem_Ico.1 (bld_subset _ _ _ _ h)
    exact ⟨⟨m, by omega⟩, h, rfl⟩

lemma cset_card {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) (g : EuclideanSpace ℝ (Fin n)) :
    (cset n hn d g).card = d := by
  rw [← card_map Fin.valEmbedding, cset_map, bld_card _ _ _ _ hd]

lemma cset_prefix {n d : ℕ} (hn : 1 ≤ n) (g : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    ((cset n hn d g).filter fun i => i.1 < j).card = cnt n 0 d j (ext0 ((giso n hn).symm g).ofLp) := by
  rw [cnt, ← cset_map hn, filter_map, card_map, zero_add]; rfl

lemma cset_eq_iff {n d : ℕ} (hn : 1 ≤ n) (g : EuclideanSpace ℝ (Fin n)) (D : Finset (Fin n)) :
    cset n hn d g = D ↔ bld n 0 d (ext0 ((giso n hn).symm g).ofLp) = D.map Fin.valEmbedding := by
  rw [← cset_map hn, map_inj]

lemma measurableSet_cset {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (D : Finset (Fin n)) :
    MeasurableSet {g | cset n hn d g = D} := by
  have h1 : Measurable fun g => ext0 ((giso n hn).symm g).ofLp :=
    measurable_ext0.comp ((by fun_prop : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → _)).comp
      (giso n hn).symm.continuous.measurable)
  have := h1 (measurableSet_bld n 0 d (D.map Fin.valEmbedding))
  refine (congrArg MeasurableSet ?_).mp this
  ext g; exact (cset_eq_iff hn g D).symm

/-- The marked set is uniform. -/
theorem cset_uniform {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) (D : Finset (Fin n)) (hD : D.card = d) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {g | cset n hn d g = D} = 1 / (n.choose d : ℝ) := by
  have h1 : {x : Fin n → ℝ | giso n hn (WithLp.toLp 2 x) ∈ {g | cset n hn d g = D}} =
      ext0 ⁻¹' {w | bld n 0 d w = D.map Fin.valEmbedding} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, cset_eq_iff, LinearIsometryEquiv.symm_apply_apply]; rfl
  have hm := measurableSet_bld n 0 d (D.map Fin.valEmbedding)
  have h2 := uniform_aux n 0 d (D.map Fin.valEmbedding) (range n) (fun _ => 0) (fun _ => 1)
    measurable_const (fun _ _ _ => rfl) (fun m _ h => mem_range.2 (by omega)) hd
    (fun m hm => by
      obtain ⟨i, _, rfl⟩ := mem_map.1 hm
      exact mem_Ico.2 ⟨Nat.zero_le _, by have := i.2; simp⟩) (by rw [card_map, hD])
  simp only [mul_one] at h2
  rw [← lintegral_ext0 (measurable_ind _ _ _ _)] at h2
  have h3 : ∀ x : Fin n → ℝ, ind n 0 d (D.map Fin.valEmbedding) (ext0 x) =
      (ext0 ⁻¹' {w | bld n 0 d w = D.map Fin.valEmbedding}).indicator (fun _ => 1) x := fun x => by
    by_cases h : bld n 0 d (ext0 x) = D.map Fin.valEmbedding
    · rw [ind, ite_eq_left h, Set.indicator_of_mem (by exact h)]
    · rw [ind, ite_eq_right h, Set.indicator_of_notMem (by exact h)]
  rw [lintegral_congr h3, lintegral_indicator_const (measurable_ext0 hm), one_mul] at h2
  rw [Measure.real, stdGaussian_apply hn (measurableSet_cset hn d D), h1, h2]
  simp [lmarginal]

/-- The vector `V_j = 1_{[j]} - (j/n) 1`. -/
noncomputable def prefV (n j : ℕ) (i : Fin n) : ℝ := (if i.1 < j then 1 else 0) - (j : ℝ) / n

lemma prefV_giso {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i, prefV n j i * giso n hn x i =
      gsum n 0 (√n * ext0 x.ofLp 0) j (ext0 x.ofLp) - j * ((√n * ext0 x.ofLp 0) / n) := by
  have e1 : ∑ i : Fin n, nvec x.ofLp i = √n * ext0 x.ofLp 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => nvec x.ofLp i), nvec_sum, gsum_full _ _ _ _ hn]
  have e2 : ∑ i : Fin n, (if i.1 < j then 1 else 0) * nvec x.ofLp i =
      gsum n 0 (√n * ext0 x.ofLp 0) j (ext0 x.ofLp) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (if i < j then 1 else 0) * nvec x.ofLp i), ← nvec_sum]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext m; simp only [mem_filter, mem_range]; omega
  simp only [prefV, giso_apply, sub_mul, sum_sub_distrib]
  rw [e2, ← mul_sum, e1]; ring

lemma sum_inv_sq (n : ℕ) : ∑ j ∈ range (n + 1), (1 / (2 + (j : ℝ)) ^ 2) ≤ 1 := by
  have key : ∀ n : ℕ, ∑ j ∈ range n, (1 / (2 + (j : ℝ)) ^ 2) ≤ 1 - 1 / (1 + (n : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h : 1 / (2 + (n : ℝ)) ^ 2 ≤ 1 / (1 + n) - 1 / (1 + (n + 1 : ℕ)) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith
  refine (key _).trans ?_
  have : (0 : ℝ) ≤ 1 / (1 + (n + 1 : ℕ)) := by positivity
  linarith

lemma sum_bd (n : ℕ) : ∑ j ∈ range (n + 1), (1 / (2 + (bd n j : ℝ)) ^ 2) ≤ 2 := by
  have h1 : ∀ j ∈ range (n + 1), 1 / (2 + (bd n j : ℝ)) ^ 2 ≤
      1 / (2 + (j : ℝ)) ^ 2 + 1 / (2 + ((n + 1 - 1 - j : ℕ) : ℝ)) ^ 2 := by
    intro j _
    have a1 : (0 : ℝ) ≤ 1 / (2 + (j : ℝ)) ^ 2 := by positivity
    have a2 : (0 : ℝ) ≤ 1 / (2 + ((n + 1 - 1 - j : ℕ) : ℝ)) ^ 2 := by positivity
    rcases le_total j (n - j) with h | h
    · rw [show bd n j = j by unfold bd; omega]; linarith
    · rw [show bd n j = n + 1 - 1 - j by unfold bd; omega]; linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_range_reflect (fun j => 1 / (2 + (j : ℝ)) ^ 2) (n + 1)]
  linarith [sum_inv_sq n]

/-- Tail of the error at one position. -/
lemma maj_tail {C c : ℝ} (hc : 0 < c) (hC : 0 < C) (hcC : c * (2322 * C) = 1 / 4) {n d j : ℕ} (hn : 1 ≤ n)
    (hd : d ≤ n) (hj : j ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    Measure.pi (fun _ : Fin n => gam) {y | 117 / c * (x + Real.log (2 + bd n j)) ≤
      maj C ((d : ℝ) / n) n 0 d j (ext0 y)} ≤
      ENNReal.ofReal (Real.exp (-x) * (1 / (2 + (bd n j : ℝ)) ^ 2)) := by
  set b : ℝ := (bd n j : ℝ) with hb
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  set t := 117 / c * (x + Real.log (2 + b)) with ht
  have hmeas : Measurable fun y => ENNReal.ofReal (Real.exp (c * maj C ((d : ℝ) / n) n 0 d j y)) :=
    ((measurable_maj C _ n 0 d j).const_mul c).exp.ennreal_ofReal
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := exp_moment (p := (d : ℝ) / n) hc hC hcC n 0 d j (range n) (fun _ => 0)
    (fun m _ h => mem_range.2 (by omega)) hd hj
  rw [← lintegral_ext0 hmeas] at h1
  have h2 := meas_ge_le_lintegral_div (μ := Measure.pi (fun _ : Fin n => gam))
    (hmeas.comp measurable_ext0).aemeasurable (ε := ENNReal.ofReal (Real.exp (c * t)))
    (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top
  refine (measure_mono fun y hy => ?_).trans (h2.trans ((ENNReal.div_le_div_right h1 _).trans ?_))
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy hc.le))
  · rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : 1 / (2 + b) ^ 2 = Real.exp (-(2 * Real.log (2 + b))) := by
      rw [Real.exp_neg, one_div, mul_comm, Real.exp_mul, Real.exp_log (by linarith)]
      norm_num
    rw [e1, ← Real.exp_add, Real.exp_le_exp, pot]
    have e2 : ((d : ℝ) - n * (d / n)) ^ 2 / n = 0 := by
      rw [mul_div_cancel₀ _ hn0.ne', sub_self]; simp
    have e3 : c * t = 117 * (x + Real.log (2 + b)) := by rw [ht]; field_simp
    have e4 : Real.log (1 + b) ≤ Real.log (2 + b) := Real.log_le_log (by linarith) (by linarith)
    have e5 := Real.sqrt_nonneg (b / n)
    rw [e2, e3, mul_zero, mul_zero, ← hb]
    linarith

/-- **Proposition 13** (coupling). For `p₀ > 0` there is `C` such that for all `d ≤ n` with `p = d/n ∈ [p₀, 1-p₀]` there is a
function `X` of a standard normal vector `G` in `ℝⁿ` with values the `d`-subsets of `[n]`, uniformly distributed, such that for every
`x ≥ 1`, outside an event of probability at most `C e^{-x}`, for all `0 ≤ j ≤ n`
`| |X ∩ [j]| - pj - √(p(1-p)) ⟨V_j, G⟩ | ≤ C (x + log(2 + min(j, n-j)))`. -/
theorem prefix_coupling {p₀ : ℝ} (hp0 : 0 < p₀) : ∃ C : ℝ, 0 < C ∧ ∀ n d : ℕ, d ≤ n →
    p₀ ≤ (d : ℝ) / n → (d : ℝ) / n ≤ 1 - p₀ →
    ∃ X : EuclideanSpace ℝ (Fin n) → Finset (Fin n),
      (∀ D, MeasurableSet {g | X g = D}) ∧ (∀ g, (X g).card = d) ∧
      (∀ D : Finset (Fin n), D.card = d →
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real {g | X g = D} = 1 / (n.choose d : ℝ)) ∧
      ∀ x : ℝ, 1 ≤ x → (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {g | ¬ ∀ j ≤ n, |(((X g).filter fun i => i.1 < j).card : ℝ) - (d : ℝ) / n * j -
          √((d : ℝ) / n * (1 - (d : ℝ) / n)) * ∑ i, prefV n j i * g i| ≤
            C * (x + Real.log (2 + min j (n - j) : ℕ))} ≤ C * Real.exp (-x) := by
  obtain ⟨C, hC, hq⟩ := quantile_coupling hp0
  set c : ℝ := 1 / (4 * (2322 * C)) with hc
  have hc0 : 0 < c := by positivity
  have hcC : c * (2322 * C) = 1 / 4 := by rw [hc]; field_simp
  refine ⟨117 / c + 2, by positivity, fun n d hd hp1 hp2 => ?_⟩
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hp1; linarith
    · exact h
  refine ⟨cset n hn d, measurableSet_cset hn d, cset_card hn hd, fun D hD => cset_uniform hn hd D hD,
    fun x hx => ?_⟩
  set p : ℝ := (d : ℝ) / n with hp
  set B : Set (EuclideanSpace ℝ (Fin n)) := ⋃ j ∈ range (n + 1), {g | 117 / c * (x + Real.log (2 + bd n j)) ≤
    maj C p n 0 d j (ext0 ((giso n hn).symm g).ofLp)} with hB
  have hBj : ∀ j, MeasurableSet {g | 117 / c * (x + Real.log (2 + bd n j)) ≤
      maj C p n 0 d j (ext0 ((giso n hn).symm g).ofLp)} := fun j => by
    have h1 : Measurable fun g => ext0 ((giso n hn).symm g).ofLp :=
      measurable_ext0.comp ((by fun_prop : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → _)).comp
        (giso n hn).symm.continuous.measurable)
    exact measurableSet_le measurable_const ((measurable_maj C p n 0 d j).comp h1)
  have hsub : {g | ¬ ∀ j ≤ n, |(((cset n hn d g).filter fun i => i.1 < j).card : ℝ) - p * j -
      √(p * (1 - p)) * ∑ i, prefV n j i * g i| ≤
        (117 / c + 2) * (x + Real.log (2 + min j (n - j) : ℕ))} ⊆ B := by
    intro g hg
    rw [Set.mem_ofPred_eq] at hg
    push Not at hg
    obtain ⟨j, hj, hg⟩ := hg
    rw [hB, Set.mem_iUnion₂]
    refine ⟨j, mem_range.2 (by omega), ?_⟩
    rw [Set.mem_ofPred_eq]
    obtain ⟨y, rfl⟩ := (giso n hn).surjective g
    rw [LinearIsometryEquiv.symm_apply_apply]
    rw [cset_prefix hn, LinearIsometryEquiv.symm_apply_apply, prefV_giso hn hj] at hg
    have h1 := dev_le hq hp1 hp2 (ext0 y.ofLp) n 0 d j (√n * ext0 y.ofLp 0) hd hj
    rw [← hp, mul_comm (j : ℝ) p] at h1
    have h2 : ((2 + min j (n - j) : ℕ) : ℝ) = 2 + bd n j := by unfold bd; push_cast; rfl
    rw [h2] at hg
    have h3 : 0 ≤ Real.log (2 + (bd n j : ℝ)) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg (bd n j) : (0 : ℝ) ≤ bd n j)])
    linarith [hg.trans_le h1]
  have hmain : stdGaussian (EuclideanSpace ℝ (Fin n)) B ≤ ENNReal.ofReal (2 * Real.exp (-x)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have h1 : ∀ j ∈ range (n + 1), stdGaussian (EuclideanSpace ℝ (Fin n))
        {g | 117 / c * (x + Real.log (2 + bd n j)) ≤ maj C p n 0 d j (ext0 ((giso n hn).symm g).ofLp)} ≤
        ENNReal.ofReal (Real.exp (-x) * (1 / (2 + (bd n j : ℝ)) ^ 2)) := by
      intro j hj
      rw [stdGaussian_apply hn (hBj j)]
      refine le_trans (le_of_eq ?_) (maj_tail hc0 hC hcC hn hd (by have := mem_range.1 hj; omega)
        (by linarith : 0 ≤ x))
      congr 1
      ext y
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, LinearIsometryEquiv.symm_apply_apply]; rfl
    refine (sum_le_sum h1).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (sum_bd n) (Real.exp_pos _).le
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hmain)).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have : 0 < 117 / c := by positivity
  linarith

end LastTools
