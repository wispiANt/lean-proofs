module

/- Smooth cut-offs of boxes and the cube lemma. informal-proof.md, end of section 5. -/
public import Kato.Space.Smooth.Translate
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.MeasureTheory.Integral.Bochner.Holder

@[expose] public section

open MeasureTheory TauCeti
open scoped ENNReal NNReal InnerProductSpace ContDiff ComplexConjugate Matrix

noncomputable section

namespace Kato.R3

variable {n : ℕ}

/-- One-dimensional cut-off of `[0, l]` at distance `d`. -/
def bump1 (l d s : ℝ) : ℝ := Real.smoothTransition (d⁻¹ * s) * Real.smoothTransition (d⁻¹ * (l - s))

theorem bump1_contDiff (l d : ℝ) : ContDiff ℝ ∞ (bump1 l d) := by
  unfold bump1
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem bump1_nonneg (l d s : ℝ) : 0 ≤ bump1 l d s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem bump1_le_one (l d s : ℝ) : bump1 l d s ≤ 1 :=
  (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem bump1_ne_zero {l d s : ℝ} (hd : 0 < d) (h : bump1 l d s ≠ 0) : 0 < s ∧ s < l := by
  constructor
  · by_contra h0
    refine h ?_
    rw [bump1, Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h0)
  · by_contra h0
    refine h ?_
    rw [bump1, Real.smoothTransition.zero_of_nonpos (x := d⁻¹ * (l - s)), mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

theorem bump1_eq_one {l d s : ℝ} (hd : 0 < d) (h1 : d ≤ s) (h2 : d ≤ l - s) :
    bump1 l d s = 1 := by
  rw [bump1, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rwa [inv_mul_eq_div, one_le_div₀ hd]
  · rwa [inv_mul_eq_div, one_le_div₀ hd]

theorem exists_deriv_bump1 : ∃ M : ℝ, 1 ≤ M ∧ ∀ l d s : ℝ, 0 < d → |deriv (bump1 l d) s| ≤ M / d := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨2 * L + 1, by linarith, fun l d s hd => ?_⟩
  have hD (x : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ => d⁻¹ * s) d⁻¹ s := by
    simpa using (hasDerivAt_id s).const_mul d⁻¹
  have h2 : HasDerivAt (fun s : ℝ => d⁻¹ * (l - s)) (-d⁻¹) s := by
    simpa using ((hasDerivAt_id s).const_sub l).const_mul d⁻¹
  have h := ((hD _).comp s h1).mul ((hD _).comp s h2)
  have e : deriv (bump1 l d) s = _ := h.deriv
  rw [e]
  have b1 := hL (d⁻¹ * s)
  have b2 := hL (d⁻¹ * (l - s))
  have c1 := Real.smoothTransition.nonneg (d⁻¹ * s)
  have c2 := Real.smoothTransition.nonneg (d⁻¹ * (l - s))
  have c1' := Real.smoothTransition.le_one (d⁻¹ * s)
  have c2' := Real.smoothTransition.le_one (d⁻¹ * (l - s))
  rw [Real.norm_eq_abs] at b1 b2
  have hi : 0 < d⁻¹ := by positivity
  simp only [Function.comp_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hi, abs_of_nonneg c1,
    abs_of_nonneg c2, div_eq_mul_inv]
  have k1 : |deriv Real.smoothTransition (d⁻¹ * s)| * d⁻¹ * Real.smoothTransition (d⁻¹ * (l - s))
      ≤ L * d⁻¹ * 1 := by gcongr
  have k2 : Real.smoothTransition (d⁻¹ * s) * (|deriv Real.smoothTransition (d⁻¹ * (l - s))| * d⁻¹)
      ≤ 1 * (L * d⁻¹) := by gcongr
  nlinarith

/-- Smooth cut-off of the box with corner `a` and side `l`. -/
def bump (a : Fin n → ℝ) (l d : ℝ) (x : E n) : ℝ := ∏ i, bump1 l d (x i - a i)

theorem bump_contDiff (a : Fin n → ℝ) (l d : ℝ) : ContDiff ℝ ∞ (bump a l d) := by
  unfold bump
  refine contDiff_prod fun i _ => (bump1_contDiff l d).comp ?_
  exact (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.sub contDiff_const

theorem bump_nonneg (a : Fin n → ℝ) (l d : ℝ) (x : E n) : 0 ≤ bump a l d x :=
  Finset.prod_nonneg fun _ _ => bump1_nonneg _ _ _

theorem bump_le_one (a : Fin n → ℝ) (l d : ℝ) (x : E n) : bump a l d x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => bump1_nonneg _ _ _) fun _ _ => bump1_le_one _ _ _

theorem bump_ne_zero {a : Fin n → ℝ} {l d : ℝ} (hd : 0 < d) {x : E n} (h : bump a l d x ≠ 0)
    (i : Fin n) : a i < x i ∧ x i < a i + l := by
  have := bump1_ne_zero hd (Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i))
  exact ⟨by linarith, by linarith⟩

theorem bump_ne_one {a : Fin n → ℝ} {l d : ℝ} (hd : 0 < d) {x : E n} (h : bump a l d x ≠ 1) :
    ∃ i, x i < a i + d ∨ a i + l - d < x i := by
  by_contra! h0
  exact h (Finset.prod_eq_one fun i _ => bump1_eq_one hd (by linarith [(h0 i).1])
    (by linarith [(h0 i).2]))

theorem bump_hasCompactSupport (a : Fin n → ℝ) (l : ℝ) {d : ℝ} (hd : 0 < d) :
    HasCompactSupport (bump a l d) := by
  have hK : IsCompact ((WithLp.toLp 2 : (Fin n → ℝ) → E n) ''
      (Set.univ.pi fun i => Set.Icc (a i) (a i + l))) :=
    (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  refine HasCompactSupport.of_support_subset_isCompact hK fun x hx => ⟨x.ofLp, ?_, rfl⟩
  exact fun i _ => ⟨(bump_ne_zero hd hx i).1.le, (bump_ne_zero hd hx i).2.le⟩

theorem lineDeriv_bump (a : Fin n → ℝ) (l d : ℝ) (x : E n) (i : Fin n) :
    lineDeriv ℝ (bump a l d) x (EuclideanSpace.single i 1) =
      deriv (bump1 l d) (x i - a i) * ∏ j ∈ Finset.univ.erase i, bump1 l d (x j - a j) := by
  have e : (fun t : ℝ => bump a l d (x + t • EuclideanSpace.single i 1)) =
      fun t => bump1 l d (x i - a i + t) * ∏ j ∈ Finset.univ.erase i, bump1 l d (x j - a j) := by
    funext t
    rw [bump, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp; ring_nf
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp [Finset.ne_of_mem_erase hj]
  rw [lineDeriv, e]
  have h := ((bump1_contDiff l d).differentiable (by simp) (x i - a i + 0)).hasDerivAt
  exact ((h.comp_const_add (x i - a i) 0).mul_const _).deriv.trans (by rw [add_zero])

/-- The gradient vanishes where the cut-off is `0` or `1`. -/
theorem lineDeriv_bump_eq_zero (a : Fin n → ℝ) (l d : ℝ) (x v : E n)
    (h : bump a l d x = 0 ∨ bump a l d x = 1) : lineDeriv ℝ (bump a l d) x v = 0 := by
  rw [((bump_contDiff a l d).differentiable (by simp) x).lineDeriv_eq_fderiv]
  have : fderiv ℝ (bump a l d) x = 0 := by
    rcases h with h | h
    · exact IsLocalMin.fderiv_eq_zero (.of_forall fun y => by rw [h]; exact bump_nonneg _ _ _ _)
    · exact IsLocalMax.fderiv_eq_zero (.of_forall fun y => by rw [h]; exact bump_le_one _ _ _ _)
  rw [this]; rfl

theorem abs_lineDeriv_bump_le {M : ℝ}
    (hM : ∀ l d s : ℝ, 0 < d → |deriv (bump1 l d) s| ≤ M / d) (a : Fin n → ℝ) (l : ℝ) {d : ℝ}
    (hd : 0 < d) (x : E n) (i : Fin n) :
    |lineDeriv ℝ (bump a l d) x (EuclideanSpace.single i 1)| ≤ M / d := by
  rw [lineDeriv_bump, abs_mul]
  have h1 : 0 ≤ ∏ j ∈ Finset.univ.erase i, bump1 l d (x j - a j) :=
    Finset.prod_nonneg fun _ _ => bump1_nonneg _ _ _
  have h2 : ∏ j ∈ Finset.univ.erase i, bump1 l d (x j - a j) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => bump1_nonneg _ _ _) fun _ _ => bump1_le_one _ _ _
  rw [abs_of_nonneg h1]
  exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans (hM l d _ hd)

/-! ### Volume of the boundary layer -/

theorem volume_box {I : Fin n → Set ℝ} (hI : ∀ i, MeasurableSet (I i)) :
    volume {x : E n | ∀ i, x i ∈ I i} = ∏ i, volume (I i) := by
  rw [← volume_pi_pi, ← (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi hI).nullMeasurableSet]
  congr 1
  ext x; simp

/-- The boundary layer of width `d` in the box. -/
def layer (a : Fin n → ℝ) (l d : ℝ) : Set (E n) :=
  {x | (∀ i, x i ∈ Set.Ico (a i) (a i + l)) ∧ ∃ i, x i < a i + d ∨ a i + l - d < x i}

theorem volume_slab (a : Fin n → ℝ) {l d : ℝ} (hl : 0 ≤ l) (i : Fin n) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJv : volume J = ENNReal.ofReal d) :
    volume {x : E n | ∀ j, x j ∈ Function.update (fun j => Set.Ico (a j) (a j + l)) i J j} =
      ENNReal.ofReal (d * l ^ (n - 1)) := by
  rw [volume_box, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, hJv,
    Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal l), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    mul_comm d, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hl, mul_comm]
  · intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Real.volume_Ico, add_sub_cancel_left]
  · intro j
    by_cases h : j = i
    · subst h; simpa using hJ
    · rw [Function.update_of_ne h]; exact measurableSet_Ico

theorem volume_layer_le (a : Fin n → ℝ) {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) :
    volume (layer a l d) ≤ ENNReal.ofReal (2 * n * (d * l ^ (n - 1))) := by
  have hsub : layer a l d ⊆ ⋃ i,
      ({x : E n | ∀ j, x j ∈ Function.update (fun j => Set.Ico (a j) (a j + l)) i
          (Set.Ico (a i) (a i + d)) j} ∪
       {x : E n | ∀ j, x j ∈ Function.update (fun j => Set.Ico (a j) (a j + l)) i
          (Set.Ioo (a i + l - d) (a i + l)) j}) := by
    rintro x ⟨hx, i, hi⟩
    refine Set.mem_iUnion.2 ⟨i, hi.imp (fun h j => ?_) fun h j => ?_⟩
    all_goals
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]
        first | exact ⟨(hx _).1, h⟩ | exact ⟨h, (hx _).2⟩
      · rw [Function.update_of_ne hj]; exact hx j
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc _ ≤ ∑ _i : Fin n, (ENNReal.ofReal (d * l ^ (n - 1)) + ENNReal.ofReal (d * l ^ (n - 1))) := by
        refine Finset.sum_le_sum fun i _ => (measure_union_le _ _).trans ?_
        rw [volume_slab a hl i measurableSet_Ico (d := d) (by simp),
          volume_slab a hl i measurableSet_Ioo (d := d) (by simp)]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

theorem measurableSet_layer (a : Fin n → ℝ) (l d : ℝ) : MeasurableSet (layer a l d) := by
  have hm (i : Fin n) : Measurable fun x : E n => x i := by fun_prop
  rw [show layer a l d = {x : E n | ∀ i, x i ∈ Set.Ico (a i) (a i + l)} ∩
    {x : E n | ∃ i, x i < a i + d ∨ a i + l - d < x i} from rfl]
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.inter ?_ ?_
  · exact .iInter fun i => (hm i) measurableSet_Ico
  · exact .iUnion fun i => (measurableSet_lt (hm i) measurable_const).union
      (measurableSet_lt measurable_const (hm i))

/-- Cauchy-Schwarz on a small set. -/
theorem sq_norm_integral_le {F : Type*} [NormedAddCommGroup F] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {S Q : Set (E n)} (hSQ : S ⊆ Q)
    {s K : ℝ} (hs : 0 ≤ s) (hv : volume S ≤ ENNReal.ofReal s)
    (f : Lp F 2 (volume : Measure (E n))) (h : E n → G) (h0 : ∀ᵐ x, x ∉ S → h x = 0)
    (hb : ∀ᵐ x, ‖h x‖ ≤ K * ‖f x‖) :
    ‖∫ x, h x‖ ^ 2 ≤ s * (K ^ 2 * ∫ x in Q, ‖f x‖ ^ 2) := by
  have hi : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict Q) :=
    ((Lp.memLp f).integrable_norm_pow two_ne_zero).integrableOn
  have h1 := MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero (μ := volume) h0
  have h2 : ∫⁻ x in S, ‖h x‖ₑ ^ 2 ≤ ENNReal.ofReal (K ^ 2 * ∫ x in Q, ‖f x‖ ^ 2) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
      (.of_forall fun x => by positivity)]
    refine (lintegral_mono_set hSQ).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_of_ae hb] with x hx
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  have h3 : ENNReal.ofReal (‖∫ x, h x‖ ^ 2) ≤
      ENNReal.ofReal (s * (K ^ 2 * ∫ x in Q, ‖f x‖ ^ 2)) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_mul hs]
    exact h1.trans (by gcongr)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hs (mul_nonneg (by positivity)
    (integral_nonneg fun x => by positivity)))).1 h3

/-! ### Real-variable optimization -/

theorem opt {X K l U W : ℝ} (hK : 0 ≤ K) (hl : 0 < l) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (h : ∀ d, 0 < d → d ≤ l / 4 → X ≤ K * (U ^ 2 / d + W ^ 2 * d)) :
    X ≤ 4 * K * (U * W) + 4 * K * (U ^ 2 / l) := by
  have hl4 : 0 < l / 4 := by positivity
  rcases hW.eq_or_lt with rfl | hW
  · refine (h _ hl4 le_rfl).trans_eq ?_
    field_simp; ring
  rcases hU.eq_or_lt with rfl | hU
  · have : X ≤ 0 := by
      by_contra! hX
      have h0 : 0 < K * W ^ 2 + 1 := by positivity
      have := h (min (l / 4) (X / (2 * (K * W ^ 2 + 1)))) (by positivity) (min_le_left _ _)
      have h2 : K * W ^ 2 * min (l / 4) (X / (2 * (K * W ^ 2 + 1))) ≤
          (K * W ^ 2 + 1) * (X / (2 * (K * W ^ 2 + 1))) := by
        gcongr
        · linarith
        · exact min_le_right _ _
      have h3 : (K * W ^ 2 + 1) * (X / (2 * (K * W ^ 2 + 1))) = X / 2 := by field_simp
      rw [h3] at h2
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add] at this
      nlinarith
    simpa using this
  · have hd : 0 < min (U / W) (l / 4) := by positivity
    refine (h _ hd (min_le_right _ _)).trans ?_
    have h1 : U ^ 2 / min (U / W) (l / 4) ≤ U * W + 4 * (U ^ 2 / l) := by
      rcases min_choice (U / W) (l / 4) with e | e
      · rw [e]
        have : U ^ 2 / (U / W) = U * W := by field_simp
        rw [this]; have : 0 ≤ U ^ 2 / l := by positivity
        linarith
      · rw [e]
        have : U ^ 2 / (l / 4) = 4 * (U ^ 2 / l) := by field_simp
        rw [this]; nlinarith [mul_pos hU hW]
    have h2 : W ^ 2 * min (U / W) (l / 4) ≤ U * W := by
      calc _ ≤ W ^ 2 * (U / W) := by gcongr; exact min_le_left _ _
        _ = U * W := by field_simp
    have h3 : 0 ≤ U ^ 2 / l := by positivity
    have h4 : 0 < U * W := by positivity
    calc _ ≤ K * ((U * W + 4 * (U ^ 2 / l)) + U * W) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hK h4.le]

/-- The estimate for one component and one cut-off. -/
theorem cube_step {M : ℝ}
    (hM : ∀ l d s : ℝ, 0 < d → |deriv (bump1 l d) s| ≤ M / d) (u : H1g n) (k : ℤ)
    (m : Fin n → ℤ) (i : Fin n) {d : ℝ} (hd : 0 < d) :
    ‖∫ x in cube k m, comp i ((sys n).D u) x‖ ^ 2 ≤ 2 * (2 * n * (d * (2 ^ k) ^ (n - 1))) *
      ((M / d) ^ 2 * (∫ x in cube k m, ‖(sys n).j u x‖ ^ 2) +
        ∫ x in cube k m, ‖(sys n).D u x‖ ^ 2) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  set l : ℝ := 2 ^ k
  set a : Fin n → ℝ := fun i => m i * l
  set Q := cube k m
  have hQ (x : E n) : x ∈ Q ↔ ∀ i, x i ∈ Set.Ico (a i) (a i + l) := by
    have : x ∈ Q ↔ x.ofLp ∈ dyadicCube k m := Iff.rfl
    rw [this, dyadicCube_eq_pi]; simp [Set.mem_pi, a, l, add_mul]
  set b := bump a l d
  set u0 := (sys n).j u
  set g := comp i ((sys n).D u)
  have hS : layer a l d ⊆ Q := fun x hx => (hQ x).2 hx.1
  have hs0 : 0 ≤ 2 * n * (d * l ^ (n - 1)) := by positivity
  have hv := volume_layer_le a h2.le hd.le
  have hbQ (x : E n) (hx : x ∉ Q) : b x = 0 := by
    by_contra h
    exact hx ((hQ x).2 fun j => ⟨(bump_ne_zero hd h j).1.le, (bump_ne_zero hd h j).2⟩)
  have hbS (x : E n) (hx : x ∈ Q) (hx' : x ∉ layer a l d) : b x = 1 := by
    by_contra h
    exact hx' ⟨(hQ x).1 hx, bump_ne_one hd h⟩
  have hfin : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.2 (by simp only [Q, volume_cube]; exact ENNReal.ofReal_ne_top)
  have hgi : IntegrableOn (fun x => g x) Q := ((Lp.memLp g).restrict Q).integrable one_le_two
  have hbm : AEStronglyMeasurable b (volume.restrict Q) :=
    (bump_contDiff a l d).continuous.aestronglyMeasurable
  have hbgi : IntegrableOn (fun x => b x • g x) Q := by
    refine Integrable.bdd_smul (C := 1) hgi hbm (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (bump_nonneg _ _ _ _)]; exact bump_le_one _ _ _ _
  have hcgi : IntegrableOn (fun x => (1 - b x) • g x) Q := by
    simp only [sub_smul, one_smul]; exact hgi.sub hbgi
  have hw := (hasWeakLineDerivOn_iff (li_top _) (li_top _)).1
    (isWeakGradient_iff.1 (sys_isWeakGradient u) i) b (bump_contDiff a l d)
    (bump_hasCompactSupport a l hd) (by simp)
  have e1 : ∫ x in Q, b x • g x = -∫ x, lineDeriv ℝ b x (EuclideanSpace.single i 1) • u0 x := by
    rw [hw, neg_neg, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx; rw [hbQ x hx, zero_smul]
  have e2 : ∫ x in Q, (1 - b x) • g x = ∫ x, Q.indicator (fun x => (1 - b x) • g x) x :=
    (integral_indicator (measurableSet_cube k m)).symm
  have e : ∫ x in Q, g x = -(∫ x, lineDeriv ℝ b x (EuclideanSpace.single i 1) • u0 x) +
      ∫ x, Q.indicator (fun x => (1 - b x) • g x) x := by
    rw [← e1, ← e2, ← integral_add hbgi hcgi]
    congr 1; funext x; rw [← add_smul]; simp
  have k1 := sq_norm_integral_le (K := M / d) hS hs0 hv u0
    (fun x => lineDeriv ℝ b x (EuclideanSpace.single i 1) • u0 x)
    (.of_forall fun x hx => by
      rw [lineDeriv_bump_eq_zero, zero_smul]
      by_cases h : x ∈ Q
      · exact .inr (hbS x h hx)
      · exact .inl (hbQ x h))
    (.of_forall fun x => by
      rw [norm_smul]; gcongr; exact abs_lineDeriv_bump_le hM a l hd x i)
  have k2 := sq_norm_integral_le (K := 1) hS hs0 hv ((sys n).D u)
    (Q.indicator (fun x => (1 - b x) • g x))
    (.of_forall fun x hx => by
      by_cases h : x ∈ Q
      · rw [Set.indicator_of_mem h, hbS x h hx, sub_self, zero_smul]
      · rw [Set.indicator_of_notMem h])
    (by
      filter_upwards [comp_ae i ((sys n).D u)] with x hx
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [norm_smul, hx]
      gcongr
      · rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [bump_nonneg a l d x, bump_le_one a l d x]
      · exact PiLp.norm_apply_le _ i)
  rw [e]
  set A := ∫ x, lineDeriv ℝ b x (EuclideanSpace.single i 1) • u0 x
  set B := ∫ x, Q.indicator (fun x => (1 - b x) • g x) x
  have t := norm_add_le (-A) B
  rw [norm_neg] at t
  have t0 := norm_nonneg (-A + B)
  have t1 : ‖-A + B‖ ^ 2 ≤ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
    nlinarith [sq_nonneg (‖A‖ - ‖B‖), norm_nonneg A, norm_nonneg B]
  linarith

/-- Cube lemma, end of section 5. -/
theorem _root_.Kato.cube_lemma (n : ℕ) : ∃ C : ℝ≥0, ∀ (u : H1g n) (k : ℤ) (m : Fin n → ℤ),
    ‖∫ x in cube k m, (sys n).D u x‖ ^ 2 ≤
      C * ((2 : ℝ) ^ k) ^ ((n : ℤ) - 1) * Real.sqrt (∫ x in cube k m, ‖(sys n).j u x‖ ^ 2) *
          Real.sqrt (∫ x in cube k m, ‖(sys n).D u x‖ ^ 2) +
        C * ((2 : ℝ) ^ k) ^ ((n : ℤ) - 2) * ∫ x in cube k m, ‖(sys n).j u x‖ ^ 2 := by
  obtain ⟨M, hM1, hM⟩ := exists_deriv_bump1
  have hM0 : 0 ≤ M := by linarith
  refine ⟨⟨16 * n ^ 2 * M ^ 2, by positivity⟩, fun u k m => ?_⟩
  have hl : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ∫ x in cube k m, (sys 0).D u x = 0 := Subsingleton.elim _ _
    rw [this, norm_zero, zero_pow two_ne_zero]
    have : 0 ≤ ∫ x in cube k m, ‖(sys 0).j u x‖ ^ 2 := integral_nonneg fun x => by positivity
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (by positivity))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (by positivity)) this)
  have hfin : IsFiniteMeasure (volume.restrict (cube k m)) :=
    isFiniteMeasure_restrict.2 (by rw [volume_cube]; exact ENNReal.ofReal_ne_top)
  have hDi : Integrable (fun x => (sys n).D u x) (volume.restrict (cube k m)) :=
    ((Lp.memLp _).restrict _).integrable one_le_two
  set l : ℝ := 2 ^ k
  set U2 := ∫ x in cube k m, ‖(sys n).j u x‖ ^ 2
  set W2 := ∫ x in cube k m, ‖(sys n).D u x‖ ^ 2
  have hU2 : 0 ≤ U2 := integral_nonneg fun x => by positivity
  have hW2 : 0 ≤ W2 := integral_nonneg fun x => by positivity
  have hsum : ‖∫ x in cube k m, (sys n).D u x‖ ^ 2 =
      ∑ i, ‖∫ x in cube k m, comp i ((sys n).D u) x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).integral_comp_comm hDi
    refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (this.symm.trans ?_)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (comp_ae i ((sys n).D u))] with x hx
    rw [hx]; rfl
  have main := opt (X := ‖∫ x in cube k m, (sys n).D u x‖ ^ 2) (l := l)
    (K := 4 * n ^ 2 * M ^ 2 * l ^ (n - 1)) (by positivity) hl (Real.sqrt_nonneg U2)
    (Real.sqrt_nonneg W2) fun d hd _ => by
      rw [hsum, Real.sq_sqrt hU2, Real.sq_sqrt hW2]
      refine (Finset.sum_le_sum fun i _ => cube_step hM u k m i hd).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have e : (n : ℝ) * (2 * (2 * n * (d * l ^ (n - 1))) * ((M / d) ^ 2 * U2 + W2)) =
          4 * n ^ 2 * l ^ (n - 1) * (M ^ 2 * (U2 / d) + 1 * (W2 * d)) := by
        field_simp; ring
      have e' : 4 * (n : ℝ) ^ 2 * M ^ 2 * l ^ (n - 1) * (U2 / d + W2 * d) =
          4 * n ^ 2 * l ^ (n - 1) * (M ^ 2 * (U2 / d) + M ^ 2 * (W2 * d)) := by ring
      change (n : ℝ) * (2 * (2 * n * (d * l ^ (n - 1))) * ((M / d) ^ 2 * U2 + W2)) ≤ _
      rw [e, e']
      have : 1 ≤ M ^ 2 := one_le_pow₀ hM1
      gcongr
  rw [Real.sq_sqrt hU2] at main
  refine main.trans_eq ?_
  have z1 : l ^ ((n : ℤ) - 1) = l ^ (n - 1) := by
    rw [← zpow_natCast, Nat.cast_sub hn, Nat.cast_one]
  have z2 : l ^ ((n : ℤ) - 2) = l ^ (n - 1) / l := by
    rw [← z1, show (n : ℤ) - 2 = (n : ℤ) - 1 - 1 by ring, zpow_sub_one₀ hl.ne', div_eq_mul_inv]
  rw [z1, z2]
  change _ = (16 * n ^ 2 * M ^ 2 : ℝ) * _ * _ * _ + (16 * n ^ 2 * M ^ 2 : ℝ) * _ * _
  ring

end Kato.R3
