module

/- construction of the principal part `γ` at one scale. informal-proof.md section 5 ii. -/
public import Kato.Principal.Tools
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

@[expose] public section

open MeasureTheory TauCeti Filter
open scoped ENNReal NNReal InnerProductSpace Topology ComplexConjugate

noncomputable section

namespace Kato

variable {n : ℕ}

/-- Restriction to a cube, on `L²`. -/
abbrev RQ (k : ℤ) (m : Fin n → ℤ) : L2 n →L[ℂ] Lp ℂ 2 (volume.restrict (cube k m)) :=
  LpToLpRestrictCLM (E n) ℂ ℂ volume 2 (cube k m)

theorem RQ_ae (k : ℤ) (m : Fin n → ℤ) (f : L2 n) : RQ k m f =ᵐ[volume.restrict (cube k m)] f :=
  LpToLpRestrictCLM_coeFn ℂ _ f

theorem enorm_RQ_sq (k : ℤ) (m : Fin n → ℤ) (f : L2 n) :
    ‖RQ k m f‖ₑ ^ 2 = ∫⁻ x in cube k m, ‖f x‖ₑ ^ 2 := by
  rw [enorm_sq_eq]
  exact lintegral_congr_ae ((RQ_ae k m f).mono fun x hx => by simp only [hx])

/-- The block estimate: weighted Cauchy-Schwarz over the cubes around `cube k m`. -/
theorem block {K : ℝ≥0} {k : ℤ} {T : L2V n →L[ℂ] L2 n} (hT : CubeOff K k T) (m : Fin n → ℤ)
    (g : (Fin n → ℤ) → L2V n) (hg : ∀ p, ∀ᵐ x, x ∉ cube k (m + p) → g p x = 0) :
    (∑' p, ‖RQ k m (T (g p))‖ₑ) ^ 2 ≤
      S0 n * (K * ∑' p, (wt (2 * n + 2) p)⁻¹ * ‖g p‖ₑ ^ 2) := by
  refine (sq_tsum_le_tsum_inv_mul_tsum_mul_sq _ (wt (2 * n)) (wt_ne_zero _) (wt_ne_top _)).trans ?_
  rw [← ENNReal.tsum_mul_left (a := (K : ℝ≥0∞))]
  refine mul_le_mul_right ?_ (S0 n)
  refine tsum_le_tsum fun p => ?_
  rw [enorm_RQ_sq]
  calc _ ≤ wt (2 * n) p * (K * (wt (4 * n + 2) p)⁻¹ * ‖g p‖ₑ ^ 2) := by
        gcongr; exact hT m p (g p) (hg p)
    _ = K * ((wt (2 * n) p * (wt (2 * n + (2 * n + 2)) p)⁻¹) * ‖g p‖ₑ ^ 2) := by
        rw [show 2 * n + (2 * n + 2) = 4 * n + 2 by ring]; ring
    _ = _ := by rw [wt_mul_inv]

/-- `v` cut to a cube. -/
def cut (k : ℤ) (q : Fin n → ℤ) (v : L2V n) : L2V n :=
  ((Lp.memLp v).indicator (measurableSet_cube k q).nullMeasurableSet).toLp ((cube k q).indicator v)

theorem cut_ae (k : ℤ) (q : Fin n → ℤ) (v : L2V n) : cut k q v =ᵐ[volume] (cube k q).indicator v :=
  MemLp.coeFn_toLp _

/-- The constant `eᵢ` on a cube. -/
def eQ (k : ℤ) (q : Fin n → ℤ) (i : Fin n) : L2V n :=
  indicatorConstLp 2 (measurableSet_cube k q) (volume_cube_ne_top k q) (EuclideanSpace.single i 1)

theorem eQ_ae (k : ℤ) (q : Fin n → ℤ) (i : Fin n) :
    eQ k q i =ᵐ[volume] (cube k q).indicator fun _ => EuclideanSpace.single i 1 :=
  indicatorConstLp_coeFn

theorem enorm_eQ_sq (k : ℤ) (q : Fin n → ℤ) (i : Fin n) :
    ‖eQ k q i‖ₑ ^ 2 = volume (cube k q) := by
  have : ∀ x, ‖(cube k q).indicator
      (fun _ => (EuclideanSpace.single i 1 : EuclideanSpace ℂ (Fin n))) x‖ₑ ^ 2 =
      (cube k q).indicator (fun _ => 1) x := fun x => by
    by_cases h : x ∈ cube k q <;> simp [h, eNorm_eq_nnNorm]
  rw [enorm_sq_eq, lintegral_congr_ae ((eQ_ae k q i).mono fun x hx =>
    show _ = ‖(cube k q).indicator _ x‖ₑ ^ 2 by rw [hx])]
  simp only [this, lintegral_indicator_const (measurableSet_cube k q), one_mul]

theorem inv_wt_le (r s : ℕ) (h : r ≤ s) (p : Fin n → ℤ) : (wt s p)⁻¹ ≤ (wt r p)⁻¹ := by
  have := one_le_wtr p
  exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ this h))

/-- `Θ eᵢ` on the cube `cube k m`. -/
def GQ (k : ℤ) (T : L2V n →L[ℂ] L2 n) (m : Fin n → ℤ) (i : Fin n) :
    Lp ℂ 2 (volume.restrict (cube k m)) :=
  ∑' p : Fin n → ℤ, RQ k m (T (eQ k (m + p) i))

theorem GQ_aux {K : ℝ≥0} {k : ℤ} {T : L2V n →L[ℂ] L2 n} (hT : CubeOff K k T) (m : Fin n → ℤ)
    (i : Fin n) : (∑' p, ‖RQ k m (T (eQ k (m + p) i))‖ₑ) ^ 2 ≤
      S0 n * (K * S0 n) * volume (cube k m) := by
  refine (block hT m (fun p => eQ k (m + p) i) fun p => ?_).trans ?_
  · filter_upwards [eQ_ae k (m + p) i] with x hx h
    rw [hx, Set.indicator_of_notMem h]
  · have h : ∑' p : Fin n → ℤ, (wt (2 * n + 2) p)⁻¹ * ‖eQ k (m + p) i‖ₑ ^ 2 ≤
        S0 n * volume (cube k m) := by
      rw [S0, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun p => mul_le_mul' (inv_wt_le _ _ (by omega) p) ?_
      rw [enorm_eQ_sq, volume_cube, volume_cube]
    rw [mul_assoc, mul_assoc]
    gcongr

theorem hasSum_GQ {K : ℝ≥0} {k : ℤ} {T : L2V n →L[ℂ] L2 n} (hT : CubeOff K k T) (m : Fin n → ℤ)
    (i : Fin n) : HasSum (fun p => RQ k m (T (eQ k (m + p) i))) (GQ k T m i) := by
  refine Summable.hasSum ?_
  refine Summable.of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.1 ?_)
  have h := GQ_aux hT m i
  intro h0
  rw [show ∑' p, ‖RQ k m (T (eQ k (m + p) i))‖ₑ = ∞ from h0] at h
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (S0_ne_top n)
    (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := K)) (S0_ne_top n))) (volume_cube_ne_top k m)
    (top_le_iff.1 ?_)
  simpa using h

/-- The principal part at scale `k`. -/
def gam (k : ℤ) (T : L2V n →L[ℂ] L2 n) (x : E n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => conj (GQ k T (dyadicIndex k x.ofLp) i x)

theorem measurable_select {α ι β : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [MeasurableSpace β] [Countable ι] [MeasurableSingletonClass ι] {F : ι → α → β}
    (hF : ∀ i, Measurable (F i)) {q : α → ι} (hq : Measurable q) : Measurable fun x => F (q x) x :=
  (measurable_from_prod_countable_right (f := fun z : ι × α => F z.1 z.2) hF).comp
    (hq.prodMk measurable_id)

/-- `GQ` as a plain function, so that its type does not depend on the cube. -/
def GF (k : ℤ) (T : L2V n →L[ℂ] L2 n) (i : Fin n) (m : Fin n → ℤ) : E n → ℂ := GQ k T m i

theorem measurable_GF (k : ℤ) (T : L2V n →L[ℂ] L2 n) (i : Fin n) (m : Fin n → ℤ) :
    Measurable (GF k T i m) := (Lp.stronglyMeasurable (GQ k T m i)).measurable

theorem measurable_gam (k : ℤ) (T : L2V n →L[ℂ] L2 n) : Measurable (gam k T) := by
  have hidx : Measurable fun x : E n => dyadicIndex k x.ofLp :=
    (measurable_dyadicIndex k).comp (WithLp.measurable_ofLp 2 _)
  have h4 : Measurable fun (x : E n) (i : Fin n) => conj (GF k T i (dyadicIndex k x.ofLp) x) :=
    Measurable.of_eval fun i =>
      Complex.continuous_conj.measurable.comp (measurable_select (measurable_GF k T i) hidx)
  exact (WithLp.measurable_toLp 2 (Fin n → ℂ)).comp h4

theorem gam_eq {k : ℤ} {T : L2V n →L[ℂ] L2 n} {m : Fin n → ℤ} {x : E n} (hx : x ∈ cube k m) :
    gam k T x = WithLp.toLp 2 fun i => conj (GQ k T m i x) := by
  rw [gam, mem_cube.1 hx]

theorem inner_gam {k : ℤ} {T : L2V n →L[ℂ] L2 n} {m : Fin n → ℤ} {x : E n} (hx : x ∈ cube k m)
    (w : EuclideanSpace ℂ (Fin n)) : ⟪gam k T x, w⟫_ℂ = ∑ i, w i * GQ k T m i x := by
  rw [gam_eq hx, PiLp.inner_apply]
  simp

/-- Local bound. -/
theorem gam_local {K : ℝ≥0} {k : ℤ} {T : L2V n →L[ℂ] L2 n} (hT : CubeOff K k T) (m : Fin n → ℤ) :
    ∫⁻ x in cube k m, ‖gam k T x‖ₑ ^ 2 ≤ n * (S0 n * (K * S0 n)) * volume (cube k m) := by
  have h1 : ∀ x ∈ cube k m, ‖gam k T x‖ₑ ^ 2 = ∑ i, ‖GQ k T m i x‖ₑ ^ 2 := fun x hx => by
    rw [gam_eq hx, PiLp.eNorm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => by
      simp [eNorm_eq_nnNorm]
  rw [setLIntegral_congr_fun (measurableSet_cube k m) h1, lintegral_finsetSum _ fun i _ =>
    ((Lp.stronglyMeasurable (GQ k T m i)).measurable.eNorm.pow_const 2)]
  calc _ ≤ ∑ _i : Fin n, S0 n * (K * S0 n) * volume (cube k m) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← enorm_sq_eq, GQ]
        exact (pow_le_pow_left eNorm_tsum_le_tsum_eNorm 2).trans (GQ_aux hT m i)
    _ = _ := by simp [mul_assoc]

/-- `v - c` cut to a cube. -/
theorem enorm_cut_sub (k : ℤ) (q : Fin n → ℤ) (v : L2V n) (c : EuclideanSpace ℂ (Fin n)) :
    (∀ᵐ x, (cut k q v - ∑ i, c i • eQ k q i : L2V n) x = (cube k q).indicator (fun y => v y - c) x) ∧
    ‖cut k q v - ∑ i, c i • eQ k q i‖ₑ ^ 2 = ∫⁻ y in cube k q, ‖v y - c‖ₑ ^ 2 := by
  have h : ∀ᵐ x, (cut k q v - ∑ i, c i • eQ k q i : L2V n) x =
      (cube k q).indicator (fun y => v y - c) x := by
    filter_upwards [cut_ae k q v, Lp.coeFn_sub (cut k q v) (∑ i, c i • eQ k q i),
      Lp.coeFn_finsetSum Finset.univ fun i => c i • eQ k q i,
      ae_all_iff.2 fun i => Lp.coeFn_smul (c i) (eQ k q i), ae_all_iff.2 (eQ_ae k q)]
      with x h1 h2 h3 h4 h5
    rw [h2, Pi.sub_apply, h1, h3, Finset.sum_apply]
    simp only [h4, Pi.smul_apply, h5]
    by_cases hx : x ∈ cube k q
    · simp only [Set.indicator_of_mem hx]
      congr 1
      ext j
      simp [Pi.single_apply]
    · simp [Set.indicator_of_notMem hx]
  refine ⟨h, ?_⟩
  rw [enorm_sq_eq, lintegral_congr_ae (h.mono fun x hx =>
    show _ = ‖(cube k q).indicator _ x‖ₑ ^ 2 by rw [hx]),
    ← lintegral_indicator (measurableSet_cube k q)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ cube k q <;> simp [hx]

/-- Comparison of `T v` with `γ · v_Q` on `Q = cube k m`. -/
theorem gam_compare {K : ℝ≥0} {k : ℤ} {T : L2V n →L[ℂ] L2 n} (hT : CubeOff K k T)
    (m : Fin n → ℤ) (v : L2V n) (c : EuclideanSpace ℂ (Fin n)) :
    ∫⁻ x in cube k m, ‖T v x - ⟪gam k T x, c⟫_ℂ‖ₑ ^ 2 ≤
      S0 n * (K * ∑' p : Fin n → ℤ, (wt (2 * n + 2) p)⁻¹ *
        ∫⁻ y in cube k (m + p), ‖v y - c‖ₑ ^ 2) := by
  set g : (Fin n → ℤ) → L2V n := fun p => cut k (m + p) v - ∑ i, c i • eQ k (m + p) i
  have hv : HasSum (fun p => cut k (m + p) v) v := by
    have := hasSum_toLp_indicator (Lp.memLp v) (s := fun p : Fin n → ℤ => cube k (m + p))
      (fun p => measurableSet_cube _ _)
      ((pairwise_disjoint_cube k).comp_of_injective (add_right_injective m)) (iUnion_cube k m)
    rwa [Lp.toLp_coeFn] at this
  have hs : HasSum (fun p => RQ k m (T (g p))) (RQ k m (T v) - ∑ i, c i • GQ k T m i) := by
    have h1 := ((RQ k m).hasSum (T.hasSum hv)).sub
      (hasSum_sum fun i (_ : i ∈ Finset.univ) => (hasSum_GQ hT m i).const_smul (c i))
    refine h1.congr_fun fun p => ?_
    simp [g, map_sub, map_sum]
  have hae : ∀ᵐ x ∂volume.restrict (cube k m),
      (RQ k m (T v) - ∑ i, c i • GQ k T m i : Lp ℂ 2 (volume.restrict (cube k m))) x =
        T v x - ⟪gam k T x, c⟫_ℂ := by
    filter_upwards [RQ_ae k m (T v), Lp.coeFn_sub (RQ k m (T v)) (∑ i, c i • GQ k T m i),
      Lp.coeFn_finsetSum Finset.univ fun i => c i • GQ k T m i,
      ae_all_iff.2 fun i => Lp.coeFn_smul (c i) (GQ k T m i),
      ae_restrict_mem (measurableSet_cube k m)] with x h1 h2 h3 h4 hx
    rw [h2, Pi.sub_apply, h1, h3, Finset.sum_apply, inner_gam hx]
    simp only [h4, Pi.smul_apply, smul_eq_mul]
  have e1 := enorm_sq_eq (RQ k m (T v) - ∑ i, c i • GQ k T m i)
  rw [lintegral_congr_ae (hae.mono fun x hx => show _ = ‖T v x - ⟪gam k T x, c⟫_ℂ‖ₑ ^ 2 by
    rw [hx])] at e1
  rw [← e1, ← hs.tsum_eq]
  refine (pow_le_pow_left eNorm_tsum_le_tsum_eNorm 2).trans ((block hT m g fun p => ?_).trans ?_)
  · filter_upwards [(enorm_cut_sub k (m + p) v c).1] with x hx h
    rw [hx, Set.indicator_of_notMem h]
  · simp only [g, (enorm_cut_sub k _ v c).2]
    exact le_rfl

end Kato
