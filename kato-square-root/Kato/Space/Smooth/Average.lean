module

/- Dyadic averages on `L²`. informal-proof.md section 5iii.
`mem_cube`, `pairwise_disjoint_cube`, `lintegral_cubes` repeat lemmas in
Kato/Principal/Tools.lean, which imports this file. -/
public import Kato.Space.Smooth.CubeLemma
public import Kato.Space.Smooth.Telescope
public import TauCeti.MeasureTheory.Integral.SchurTest

@[expose] public section

open MeasureTheory TauCeti
open scoped ENNReal NNReal InnerProductSpace ContDiff ComplexConjugate Matrix

noncomputable section

namespace Kato.R3

variable {n : ℕ}

theorem mem_cube {k : ℤ} {m : Fin n → ℤ} {x : E n} : x ∈ cube k m ↔ dyadicIndex k x.ofLp = m :=
  mem_dyadicCube

theorem pairwise_disjoint_cube (k : ℤ) :
    Pairwise (Function.onFun Disjoint fun m : Fin n → ℤ => cube k m) := fun _ _ h =>
  Set.disjoint_left.2 fun _ hx hy => h ((mem_cube.mp hx).symm.trans (mem_cube.mp hy))

theorem lintegral_cubes (k : ℤ) (f : E n → ℝ≥0∞) :
    ∫⁻ x, f x = ∑' m : Fin n → ℤ, ∫⁻ x in cube k m, f x := by
  rw [← lintegral_iUnion (measurableSet_cube k) (pairwise_disjoint_cube k)]
  rw [Set.iUnion_eq_univ_iff.2 fun x => ⟨_, mem_cube.2 rfl⟩, Measure.restrict_univ]

theorem isFinite_cube (k : ℤ) (m : Fin n → ℤ) : IsFiniteMeasure (volume.restrict (cube k m)) :=
  isFiniteMeasure_restrict.2 (by rw [volume_cube]; exact ENNReal.ofReal_ne_top)

theorem integrable_cube {F : Type*} [NormedAddCommGroup F] (k : ℤ) (m : Fin n → ℤ)
    (f : Lp F 2 (volume : Measure (E n))) : Integrable (fun x => f x) (volume.restrict (cube k m)) :=
  have := isFinite_cube k m
  ((Lp.memLp f).restrict _).integrable one_le_two

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem avg_eq {k : ℤ} {m : Fin n → ℤ} {x : E n} (hx : x ∈ cube k m) (f : E n → F) :
    avg k f x = ⨍ y in cube k m, f y := by rw [avg, mem_cube.1 hx]

theorem avg_add (k : ℤ) (f g : Lp F 2 (volume : Measure (E n))) :
    avg k (f + g : Lp F 2 _) = avg k f + avg k g := by
  funext x
  simp only [avg, Pi.add_apply]
  rw [← setAverage_add (integrable_cube _ _ f) (integrable_cube _ _ g)]
  exact setAverage_congr_fun (measurableSet_cube _ _) ((Lp.coeFn_add f g).mono fun x h _ => h)

theorem aesm_avg (k : ℤ) (f : E n → F) : AEStronglyMeasurable (avg k f) volume := by
  have h : Measurable fun x : E n => dyadicIndex k x.ofLp :=
    (measurable_dyadicIndex k).comp (by fun_prop)
  exact ((StronglyMeasurable.of_discrete
    (f := fun m : Fin n → ℤ => ⨍ y in cube k m, f y)).comp_measurable h).aestronglyMeasurable

/-- `‖A_k f‖₂`. -/
def nA (k : ℤ) (f : Lp F 2 (volume : Measure (E n))) : ℝ≥0∞ := eLpNorm (avg k f) 2 volume

theorem nA_sq (k : ℤ) (f : Lp F 2 (volume : Measure (E n))) :
    nA k f ^ 2 = ∫⁻ x, ‖avg k f x‖ₑ ^ 2 := enorm_sq_eq' _ (aesm_avg k _)

theorem nA_add (k : ℤ) (f g : Lp F 2 (volume : Measure (E n))) :
    nA k (f + g) ≤ nA k f + nA k g := by
  rw [nA, avg_add]; exact eLpNorm_add_le (by norm_num)

/-- A bound for the cube integrals gives a bound for the average. -/
theorem nA_sq_le (k : ℤ) (f : Lp F 2 (volume : Measure (E n))) (φ : E n → ℝ≥0∞)
    (h : ∀ m, ‖∫ x in cube k m, f x‖ₑ ^ 2 ≤ volume (cube k m) * ∫⁻ x in cube k m, φ x) :
    nA k f ^ 2 ≤ ∫⁻ x, φ x := by
  rw [nA_sq, lintegral_cubes k, lintegral_cubes k φ]
  refine tsum_le_tsum fun m => ?_
  have hv0 : volume (cube k m) ≠ 0 := by
    rw [volume_cube]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hvt : volume (cube k m) ≠ ⊤ := by rw [volume_cube]; exact ENNReal.ofReal_ne_top
  rw [setLIntegral_congr_fun (measurableSet_cube k m) fun x hx => by rw [avg_eq hx],
    setLIntegral_const, setAverage_eq, eNorm_smul, mul_pow]
  have e : ‖(volume.real (cube k m))⁻¹‖ₑ = (volume (cube k m))⁻¹ := by
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), measureReal_def, ← ENNReal.toReal_inv,
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hv0)]
  rw [e]
  calc _ ≤ (volume (cube k m))⁻¹ ^ 2 * (volume (cube k m) * ∫⁻ x in cube k m, φ x) *
        volume (cube k m) := by gcongr; exact h m
    _ = ((volume (cube k m))⁻¹ * volume (cube k m)) ^ 2 * ∫⁻ x in cube k m, φ x := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hv0 hvt, one_pow, one_mul]

theorem nA_le (k : ℤ) (f : Lp F 2 (volume : Measure (E n))) : nA k f ≤ ‖f‖ₑ := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, Lp.eNorm_def,
    enorm_sq_eq' _ (Lp.aestronglyMeasurable f)]
  refine nA_sq_le k f _ fun m => ?_
  have h := enorm_integral_rpow_le_measure_univ_rpow_mul (μ := volume.restrict (cube k m)) f
    (r := 2) one_le_two
  norm_num [Measure.restrict_apply_univ, ENNReal.rpow_two] at h
  exact h

theorem nA_sum {ι : Type*} (k : ℤ) (s : Finset ι) (f : ι → Lp F 2 (volume : Measure (E n))) :
    nA k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nA k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nA_le k (0 : Lp F 2 (volume : Measure (E n)))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nA_add k _ _).trans (by gcongr)

end

/-! ### Averages of a weak divergence -/

/-- A test function as an element of `H¹`. -/
theorem exists_test {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ v : H1g n, (∀ᵐ x, (sys n).j v x = ((φ x : ℝ) : ℂ)) ∧
      ∀ᵐ x, ∀ i, (sys n).D v x i =
        ((lineDeriv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hcd (i : Fin n) : Continuous fun x => lineDeriv ℝ φ x (EuclideanSpace.single i 1) := by
    simp_rw [(hd _).lineDeriv_eq_fderiv]
    exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcc (i : Fin n) : HasCompactSupport fun x => lineDeriv ℝ φ x (EuclideanSpace.single i 1) := by
    simp_rw [(hd _).lineDeriv_eq_fderiv]
    exact hc.fderiv_apply ℝ _
  let U : E n → ℂ := fun x => φ x
  let G : E n → EuclideanSpace ℂ (Fin n) := fun x =>
    WithLp.toLp 2 fun i => ((lineDeriv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ)
  have hU : MemLp U 2 volume := by
    refine Continuous.memLp_of_hasCompactSupport (Complex.continuous_ofReal.comp hφ.continuous) ?_
    exact hc.comp_left Complex.ofReal_zero
  have hG : MemLp G 2 volume := by
    refine Continuous.memLp_of_hasCompactSupport ?_ ?_
    · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        Complex.continuous_ofReal.comp (hcd i))
    · have hf : HasCompactSupport (fderiv ℝ φ) := hc.fderiv ℝ
      refine hf.mono' fun x hx => subset_tsupport _ ?_
      intro h0
      refine hx ?_
      ext i
      simp [G, (hd x).lineDeriv_eq_fderiv, h0]
  have hw : IsWeakGradient (hU.toLp U) (hG.toLp G) := by
    rw [isWeakGradient_iff]
    intro i
    have hUi : LocallyIntegrable U volume := (Complex.continuous_ofReal.comp hφ.continuous).locallyIntegrable
    have hli : LocallyIntegrable (fun x => ((lineDeriv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ))
      volume := (Complex.continuous_ofReal.comp (hcd i)).locallyIntegrable
    have h1 : HasWeakLineDerivOn volume ⊤ U
        (fun x => ((lineDeriv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ))
        (EuclideanSpace.single i (1 : ℝ)) :=
      hasWeakLineDerivOn_of_hasLineDerivAt (hUi.locallyIntegrableOn _)
        (hli.locallyIntegrableOn _) fun x _ =>
          ((hd x).lineDifferentiableAt.hasLineDerivAt).ofReal_comp
    refine (h1.congr_ae (ae_restrict_of_ae hU.coeFn_toLp.symm)).congr_ae_deriv
      (ae_restrict_of_ae ?_)
    filter_upwards [comp_ae i (hG.toLp G), hG.coeFn_toLp] with x h2 h3
    rw [h2, h3]
  obtain ⟨v, h1, h2⟩ := exists_sys hw
  refine ⟨v, ?_, ?_⟩
  · rw [h1]; exact hU.coeFn_toLp
  · rw [h2]; filter_upwards [hG.coeFn_toLp] with x hx i
    rw [hx]

theorem norm_sq_eq {F : Type*} [NormedAddCommGroup F] (f : Lp F 2 (volume : Measure (E n))) :
    ∫ x, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  have hi : Integrable (fun x => ‖f x‖ ^ 2) volume := (Lp.memLp f).integrable_norm_pow two_ne_zero
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => by positivity) (by positivity),
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => by positivity),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.eNorm_def,
    enorm_sq_eq' _ (Lp.aestronglyMeasurable f)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The cube integral of a weak divergence. -/
theorem div_step {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l d s : ℝ, 0 < d → |deriv (bump1 l d) s| ≤ M / d) {g : L2 n} {F : L2V n}
    (hgF : IsDiv (sys n) g F) (k : ℤ) (m : Fin n → ℤ) {d : ℝ} (hd : 0 < d) :
    ‖∫ x in cube k m, g x‖ ^ 2 ≤ 2 * (2 * n * (d * (2 ^ k) ^ (n - 1))) *
      ((n * (M / d)) ^ 2 * (∫ x in cube k m, ‖F x‖ ^ 2) + ∫ x in cube k m, ‖g x‖ ^ 2) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  set l : ℝ := 2 ^ k
  set a : Fin n → ℝ := fun i => m i * l
  set Q := cube k m
  have hQ (x : E n) : x ∈ Q ↔ ∀ i, x i ∈ Set.Ico (a i) (a i + l) := by
    have : x ∈ Q ↔ x.ofLp ∈ dyadicCube k m := Iff.rfl
    rw [this, dyadicCube_eq_pi]; simp [Set.mem_pi, a, l, add_mul]
  set b := bump a l d
  have hS : layer a l d ⊆ Q := fun x hx => (hQ x).2 hx.1
  have hs0 : 0 ≤ 2 * n * (d * l ^ (n - 1)) := by positivity
  have hv := volume_layer_le a h2.le hd.le
  have hbQ (x : E n) (hx : x ∉ Q) : b x = 0 := by
    by_contra h
    exact hx ((hQ x).2 fun j => ⟨(bump_ne_zero hd h j).1.le, (bump_ne_zero hd h j).2⟩)
  have hbS (x : E n) (hx : x ∈ Q) (hx' : x ∉ layer a l d) : b x = 1 := by
    by_contra h
    exact hx' ⟨(hQ x).1 hx, bump_ne_one hd h⟩
  have hgi : IntegrableOn (fun x => g x) Q := integrable_cube k m g
  have hbm : AEStronglyMeasurable b (volume.restrict Q) :=
    (bump_contDiff a l d).continuous.aestronglyMeasurable
  have hbgi : IntegrableOn (fun x => b x • g x) Q := by
    refine Integrable.bdd_smul (C := 1) hgi hbm (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (bump_nonneg _ _ _ _)]; exact bump_le_one _ _ _ _
  have hcgi : IntegrableOn (fun x => (1 - b x) • g x) Q := by
    simp only [sub_smul, one_smul]; exact hgi.sub hbgi
  obtain ⟨v, hv1, hv2⟩ := exists_test (bump_contDiff a l d) (bump_hasCompactSupport a l hd)
  have e1 : ‖∫ x in Q, b x • g x‖ = ‖∫ x, ⟪F x, (sys n).D v x⟫_ℂ‖ := by
    rw [← L2.inner_def, ← hgF v, L2.inner_def, ← RCLike.norm_conj, ← integral_conj,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1
      refine integral_congr_ae ?_
      filter_upwards [hv1] with x hx
      rw [hx, RCLike.inner_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    · intro x hx; rw [hbQ x hx, zero_smul, map_zero]
  have e2 : ∫ x in Q, (1 - b x) • g x = ∫ x, Q.indicator (fun x => (1 - b x) • g x) x :=
    (integral_indicator (measurableSet_cube k m)).symm
  have e : ∫ x in Q, g x = (∫ x in Q, b x • g x) +
      ∫ x, Q.indicator (fun x => (1 - b x) • g x) x := by
    rw [← e2, ← integral_add hbgi hcgi]
    congr 1; funext x; rw [← add_smul]; simp
  have k1 := sq_norm_integral_le (K := n * (M / d)) hS hs0 hv F
    (fun x => ⟪F x, (sys n).D v x⟫_ℂ)
    (by
      filter_upwards [hv2] with x hx hxS
      have : (sys n).D v x = 0 := by
        ext i
        rw [hx i, lineDeriv_bump_eq_zero]; · simp
        by_cases h : x ∈ Q
        · exact .inr (hbS x h hxS)
        · exact .inl (hbQ x h)
      rw [this, inner_zero_right])
    (by
      filter_upwards [hv2] with x hx
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_comm]; gcongr
      have hc : 0 ≤ M / d := by positivity
      calc ‖(sys n).D v x‖ ≤ ∑ i, ‖(sys n).D v x i‖ := by
            rw [EuclideanSpace.norm_eq]
            refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
            exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
        _ ≤ ∑ _i : Fin n, M / d := Finset.sum_le_sum fun i _ => by
            rw [hx i, Complex.norm_real]; exact abs_lineDeriv_bump_le hM a l hd x i
        _ = n * (M / d) := by simp)
  have k2 := sq_norm_integral_le (K := 1) hS hs0 hv g
    (Q.indicator (fun x => (1 - b x) • g x))
    (.of_forall fun x hx => by
      by_cases h : x ∈ Q
      · rw [Set.indicator_of_mem h, hbS x h hx, sub_self, zero_smul]
      · rw [Set.indicator_of_notMem h])
    (.of_forall fun x => by
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [norm_smul]
      gcongr
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [bump_nonneg a l d x, bump_le_one a l d x])
  rw [e]
  rw [← e1] at k1
  set A := ∫ x in Q, b x • g x
  set B := ∫ x, Q.indicator (fun x => (1 - b x) • g x) x
  have t := norm_add_le A B
  have t0 := norm_nonneg (A + B)
  have t1 : ‖A + B‖ ^ 2 ≤ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
    nlinarith [sq_nonneg (‖A‖ - ‖B‖), norm_nonneg A, norm_nonneg B]
  linarith

/-- `‖A_k g‖² ≤ C (s/2ᵏ)(‖F/s‖² + ‖g‖²)` for `g = D* F`. -/
theorem nA_div {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l d s : ℝ, 0 < d → |deriv (bump1 l d) s| ≤ M / d) (hn : 1 ≤ n) {g : L2 n} {F : L2V n}
    (hgF : IsDiv (sys n) g F) (k : ℤ) {d : ℝ} (hd : 0 < d) :
    nA k g ^ 2 ≤ ENNReal.ofReal
      (4 * n * (d / 2 ^ k) * ((n * (M / d)) ^ 2 * ‖F‖ ^ 2 + ‖g‖ ^ 2)) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hiF : Integrable (fun x => ‖F x‖ ^ 2) volume := (Lp.memLp F).integrable_norm_pow two_ne_zero
  have hig : Integrable (fun x => ‖g x‖ ^ 2) volume := (Lp.memLp g).integrable_norm_pow two_ne_zero
  have hi : Integrable (fun x => 4 * n * (d / 2 ^ k) *
      ((n * (M / d)) ^ 2 * ‖F x‖ ^ 2 + ‖g x‖ ^ 2)) volume :=
    ((hiF.const_mul ((n * (M / d)) ^ 2)).add hig).const_mul (4 * n * (d / 2 ^ k))
  have h := nA_sq_le k g (fun x => ENNReal.ofReal
    (4 * n * (d / 2 ^ k) * ((n * (M / d)) ^ 2 * ‖F x‖ ^ 2 + ‖g x‖ ^ 2))) fun m => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), volume_cube,
        ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (.of_forall fun x => by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((div_step hM0 hM hgF k m hd).trans_eq ?_)
      rw [integral_const_mul, integral_add (hiF.const_mul _).integrableOn hig.integrableOn,
        integral_const_mul]
      obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ ((2 : ℝ) ^ k) N]
      field_simp
      ring
  refine h.trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => by positivity)]
  rw [integral_const_mul, integral_add (hiF.const_mul _) hig, integral_const_mul, norm_sq_eq,
    norm_sq_eq]

end Kato.R3
