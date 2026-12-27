module

/- The concrete system on `ℝⁿ`: `H¹` as the graph of the weak gradient, coefficients, cubes, averages. -/
public import Kato.Statement
public import Kato.Form
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

open MeasureTheory TauCeti
open scoped ENNReal NNReal InnerProductSpace ContDiff ComplexConjugate Matrix

noncomputable section

namespace Kato

variable {n : ℕ}

namespace W

/-! ### Weak gradients -/

theorem memLp_ofReal (φ : E n → ℝ) (h : Continuous φ) (hc : HasCompactSupport φ) :
    MemLp (fun x => (φ x : ℂ)) 2 volume := by
  have h1 : Continuous fun x => (φ x : ℂ) := Complex.continuous_ofReal.comp h
  have h2 : HasCompactSupport fun x => (φ x : ℂ) := hc.comp_left (g := Complex.ofReal) (by simp)
  exact h1.memLp_of_hasCompactSupport h2

/-- The class in `L²` of a real continuous function with compact support. -/
def tcl (φ : E n → ℝ) (h : Continuous φ) (hc : HasCompactSupport φ) : L2 n :=
  (memLp_ofReal φ h hc).toLp _

theorem inner_tcl (φ : E n → ℝ) (h : Continuous φ) (hc : HasCompactSupport φ) (u : L2 n) :
    ⟪tcl φ h hc, u⟫_ℂ = ∫ x, u x * (φ x : ℂ) := by
  rw [L2.inner_def]
  refine integral_congr_ae ((memLp_ofReal φ h hc).coeFn_toLp.mono fun x hx => ?_)
  dsimp only
  rw [tcl, hx, RCLike.inner_apply]
  simp

theorem continuous_partial {φ : E n → ℝ} (h : ContDiff ℝ ∞ φ) (e : E n) :
    Continuous fun x => fderiv ℝ φ x e :=
  (h.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_partial {φ : E n → ℝ} (h : HasCompactSupport φ) (e : E n) :
    HasCompactSupport fun x => fderiv ℝ φ x e :=
  h.fderiv_apply ℝ e

/-- The `i`-th component. -/
def cmp (i : Fin n) : L2V n →L[ℂ] L2 n :=
  (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2 volume

theorem cmp_ae (i : Fin n) (G : L2V n) : cmp i G =ᵐ[volume] fun x => G x i :=
  ContinuousLinearMap.coeFn_compLpL _ _

theorem isWeakGradient_iff {u : L2 n} {G : L2V n} : IsWeakGradient u G ↔
    ∀ (φ : E n → ℝ) (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin n),
      ⟪tcl _ (continuous_partial h (EuclideanSpace.single i 1)) (hasCompactSupport_partial hc _), u⟫_ℂ
        + ⟪tcl φ h.continuous hc, cmp i G⟫_ℂ = 0 := by
  refine forall₄_congr fun φ h hc i => ?_
  rw [inner_tcl, inner_tcl, add_eq_zero_iff_eq_neg]
  have : ∫ x, cmp i G x * (φ x : ℂ) = ∫ x, G x i * (φ x : ℂ) :=
    integral_congr_ae ((cmp_ae i G).mono fun x hx => by dsimp only; rw [hx])
  rw [this]

theorem isWeakGradient_add {u v : L2 n} {G G' : L2V n} (h : IsWeakGradient u G)
    (h' : IsWeakGradient v G') : IsWeakGradient (u + v) (G + G') := by
  rw [isWeakGradient_iff] at *
  intro φ hφ hc i
  rw [map_add, inner_add_right, inner_add_right]
  linear_combination h φ hφ hc i + h' φ hφ hc i

theorem isWeakGradient_smul {u : L2 n} {G : L2V n} (c : ℂ) (h : IsWeakGradient u G) :
    IsWeakGradient (c • u) (c • G) := by
  rw [isWeakGradient_iff] at *
  intro φ hφ hc i
  rw [map_smul, inner_smul_right, inner_smul_right]
  linear_combination c * h φ hφ hc i

theorem isWeakGradient_zero : IsWeakGradient (0 : L2 n) (0 : L2V n) := by
  rw [isWeakGradient_iff]
  intro φ hφ hc i
  simp

theorem isClosed_weak :
    IsClosed {p : WithLp 2 (L2 n × L2V n) | IsWeakGradient p.fst p.snd} := by
  simp only [isWeakGradient_iff, Set.ofPred_forall]
  refine isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hc =>
    isClosed_iInter fun i => isClosed_eq ?_ continuous_const
  have h1 : Continuous fun p : WithLp 2 (L2 n × L2V n) => p.fst :=
    (WithLp.fstL 2 ℂ (L2 n) (L2V n)).continuous
  have h2 : Continuous fun p : WithLp 2 (L2 n × L2V n) => p.snd :=
    (WithLp.sndL 2 ℂ (L2 n) (L2V n)).continuous
  exact (continuous_const.inner h1).add (continuous_const.inner ((cmp i).continuous.comp h2))

theorem eq_zero_of_test {u : L2 n} (h : ∀ (φ : E n → ℝ) (_ : ContDiff ℝ ∞ φ)
    (_ : HasCompactSupport φ), ∫ x, u x * (φ x : ℂ) = 0) : u = 0 := by
  refine Lp.ext ?_
  have h1 := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := u)
    ((Lp.memLp u).locallyIntegrable (by norm_num)) fun g hg hc => by
      rw [← h g hg hc]
      exact integral_congr_ae (.of_forall fun x => by
        dsimp only; rw [Complex.real_smul, mul_comm])
  filter_upwards [h1, Lp.coeFn_zero ℂ 2 (volume : Measure (E n))] with x hx h0
  rw [hx, h0, Pi.zero_apply]

theorem unique {u : L2 n} {G G' : L2V n} (h : IsWeakGradient u G)
    (h' : IsWeakGradient u G') : G = G' := by
  have h1 (i : Fin n) : cmp i (G - G') = 0 := by
    refine eq_zero_of_test fun φ hφ hc => ?_
    rw [isWeakGradient_iff] at h h'
    rw [← inner_tcl φ hφ.continuous hc, map_sub, inner_sub_right]
    linear_combination h φ hφ hc i - h' φ hφ hc i
  rw [← sub_eq_zero]
  refine Lp.ext ?_
  have h2 : ∀ᵐ x, ∀ i, (G - G') x i = 0 := by
    rw [ae_all_iff]
    intro i
    filter_upwards [cmp_ae i (G - G'), Lp.coeFn_zero ℂ 2 (volume : Measure (E n))] with x hx h0
    rw [← hx, h1 i, h0, Pi.zero_apply]
  filter_upwards [h2, Lp.coeFn_zero (EuclideanSpace ℂ (Fin n)) 2 (volume : Measure (E n))]
    with x hx h0
  rw [h0]
  ext i
  exact hx i

/-- A `C¹` function with compact support has its classical gradient as weak gradient. -/
theorem exists_weak_of_contDiff {f : E n → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {u : L2 n} (hu : u =ᵐ[volume] f) : ∃ G : L2V n, IsWeakGradient u G ∧
      ∀ᵐ x, ∀ i, G x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have hd (i : Fin n) : Continuous fun x => fderiv ℝ f x (EuclideanSpace.single i 1) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  set g : E n → EuclideanSpace ℂ (Fin n) :=
    fun x => WithLp.toLp 2 fun i => fderiv ℝ f x (EuclideanSpace.single i 1)
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi hd)
  have hgc : HasCompactSupport g := by
    refine (hc.fderiv ℝ).mono fun x hx hx0 => hx ?_
    ext i
    simp only [g]
    rw [hx0]
    rfl
  have hgL : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hgc
  have hG : ∀ᵐ x, ∀ i, hgL.toLp g x i = fderiv ℝ f x (EuclideanSpace.single i 1) :=
    hgL.coeFn_toLp.mono fun x hx i => by rw [hx]
  refine ⟨hgL.toLp g, fun φ hφ hφc i => ?_, hG⟩
  set φ' : E n → ℂ := fun x => (φ x : ℂ)
  have hφ' : ContDiff ℝ ∞ φ' := Complex.ofRealCLM.contDiff.comp hφ
  have hφc' : HasCompactSupport φ' := hφc.comp_left Complex.ofReal_zero
  have e (x : E n) : fderiv ℝ φ' x (EuclideanSpace.single i 1) =
      ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp x
      ((hφ.differentiable (by simp)) x).hasFDerivAt
    exact congr($(h.fderiv) _)
  have hφd : Continuous fun x => fderiv ℝ φ' x (EuclideanSpace.single i 1) :=
    (hφ'.continuous_fderiv (by simp)).clm_apply continuous_const
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := φ')
    (v := EuclideanSpace.single i 1)
    (((hd i).mul hφ'.continuous).integrable_of_hasCompactSupport hφc'.mul_left)
    ((hf.continuous.mul hφd).integrable_of_hasCompactSupport hc.mul_right)
    ((hf.continuous.mul hφ'.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hf.differentiable one_ne_zero x) fun x _ => hφ'.differentiable (by simp) x
  simp only [e] at this
  have h1 : ∫ x, u x * ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) =
      ∫ x, f x * ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) :=
    integral_congr_ae (hu.mono fun x hx => by dsimp only; rw [hx])
  have h2 : ∫ x, hgL.toLp g x i * (φ x : ℂ) =
      ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) * φ' x :=
    integral_congr_ae (hG.mono fun x hx => by dsimp only; rw [hx i])
  rw [h1, h2, this]

theorem dense_weak : Dense {u : L2 n | ∃ G, IsWeakGradient u G} := by
  refine (Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := (volume : Measure (E n)))
    (p := 2) (by simp)).mono ?_
  rintro u ⟨g, hu, hc, hg⟩
  obtain ⟨G, hG, -⟩ := exists_weak_of_contDiff (hg.of_le (by simp)) hc hu
  exact ⟨G, hG⟩

/-! ### Zero gradient -/

theorem const_of_weak_zero {u : L2 n} (h : IsWeakGradient u 0) (i : Fin n) {φ : E n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (r : ℝ) :
    ∫ x, u x * (φ (x + r • EuclideanSpace.single i 1) : ℂ) = ∫ x, u x * (φ x : ℂ) := by
  set e : E n := EuclideanSpace.single i 1
  set g : E n → ℝ := fun x => φ (-x)
  have hg : ContDiff ℝ ∞ g := hφ.comp contDiff_neg
  have hgc : HasCompactSupport g := hc.comp_homeomorph (Homeomorph.neg _)
  have hu : LocallyIntegrable u volume := (Lp.memLp u).locallyIntegrable (by norm_num)
  set L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hd (y : E n) := hgc.hasFDerivAt_convolution_right L hu (hg.of_le (by simp)) y
  set c : E n → ℂ := convolution (u : E n → ℂ) g L volume
  have hcv (y : E n) : c y = ∫ x, u x * (φ (x - y) : ℂ) := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [L, g, mul_comm]
  have hz (y : E n) : fderiv ℝ c y e = 0 := by
    rw [(hd y).fderiv]
    have hint : ConvolutionExistsAt (u : E n → ℂ) (fderiv ℝ g) y (L.precompR (E n)) volume :=
      (hgc.fderiv ℝ).convolutionExists_right (L.precompR (E n)) hu (hg.continuous_fderiv (by simp)) y
    rw [convolution, ContinuousLinearMap.integral_apply hint]
    have h1 := h (fun x => φ (x - y)) (hφ.comp (contDiff_id.sub contDiff_const))
      (hc.comp_homeomorph (Homeomorph.subRight y)) i
    have h0 : ∫ x, (0 : L2V n) x i * ((φ (x - y) : ℝ) : ℂ) = 0 := by
      rw [← integral_zero (E n) ℂ]
      refine integral_congr_ae ((Lp.coeFn_zero (EuclideanSpace ℂ (Fin n)) 2 (volume : Measure (E n))).mono fun x hx => ?_)
      dsimp only
      rw [hx]; simp
    rw [h0, neg_zero] at h1
    rw [← neg_eq_zero, ← integral_neg, ← h1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e1 : fderiv ℝ (fun x => φ (x - y)) x = fderiv ℝ φ (x - y) := by
      simpa [sub_eq_add_neg] using fderiv_comp_add_right (𝕜 := ℝ) (f := φ) (x := x) (-y)
    have e2 : fderiv ℝ g (y - x) = -fderiv ℝ φ (x - y) := by
      have h1 : HasFDerivAt φ (fderiv ℝ φ (x - y)) (-(y - x)) := by
        rw [neg_sub]; exact (hφ.differentiable (by simp) _).hasFDerivAt
      have h2 := h1.comp (y - x) (hasFDerivAt_id (𝕜 := ℝ) (y - x)).neg
      exact h2.fderiv.trans (by ext; simp)
    simp only [ContinuousLinearMap.precompR_apply, e1, e2]
    simp [L, e, mul_comm]
  have hdiff : Differentiable ℝ c := fun y => (hd y).differentiableAt
  have hconst := is_const_of_deriv_eq_zero (f := fun s : ℝ => c (s • e))
    (hdiff.comp (differentiable_id.smul_const e)) (fun s => by
      have h1 : HasDerivAt (fun s : ℝ => s • e) e s := by
        simpa using (hasDerivAt_id s).smul_const e
      have := (hdiff (s • e)).hasFDerivAt.comp_hasDerivAt s h1
      exact this.deriv.trans (hz _)) (-r) 0
  rw [hcv, hcv] at hconst
  simpa using hconst

theorem eq_zero_of_weak_zero (hn : 1 ≤ n) {u : L2 n} (h : IsWeakGradient u 0) : u = 0 := by
  refine eq_zero_of_test fun φ hφ hc => ?_
  set i : Fin n := ⟨0, hn⟩
  set e : E n := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  set I : ℂ := ∫ x, u x * (φ x : ℂ)
  have hT (r : ℝ) : ContDiff ℝ ∞ fun x => φ (x + r • e) := hφ.comp (contDiff_id.add contDiff_const)
  have hTc (r : ℝ) : HasCompactSupport fun x => φ (x + r • e) :=
    hc.comp_homeomorph (Homeomorph.addRight (r • e))
  set M := ‖tcl φ hφ.continuous hc‖
  have hnorm (r : ℝ) : ‖tcl _ (hT r).continuous (hTc r)‖ = M := by
    simp only [M, tcl, Lp.norm_toLp]
    congr 1
    exact eLpNorm_comp_measurePreserving (p := 2) (g := fun x => (φ x : ℂ))
      (Complex.continuous_ofReal.comp hφ.continuous).aestronglyMeasurable
      (measurePreserving_add_right volume (r • e))
  -- `u` is close to a function of compact support
  have key (ε : ℝ) (hε : 0 < ε) : ‖I‖ ≤ M * ε := by
    obtain ⟨v, ⟨g, hv, hgc, hg⟩, hd⟩ := Metric.dense_iff.1
      (Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := (volume : Measure (E n)))
        (p := 2) (by simp)) u ε hε |>.imp fun _ h => h.symm
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
    obtain ⟨R', hR'⟩ := hgc.isCompact.isBounded.subset_closedBall 0
    set r := |R| + |R'| + 1
    have h1 : ⟪tcl _ (hT r).continuous (hTc r), v⟫_ℂ = 0 := by
      rw [inner_tcl, ← integral_zero (E n) ℂ]
      refine integral_congr_ae (hv.mono fun x hx => ?_)
      dsimp only
      rw [hx]
      by_contra hne
      obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 hne
      have h4 := mem_closedBall_zero_iff.1 (hR' (subset_tsupport _ h2))
      have h5 := mem_closedBall_zero_iff.1
        (hR (subset_tsupport _ (Function.mem_support.2 (Complex.ofReal_ne_zero.1 h3))))
      have h6 : ‖r • e‖ = r := by
        rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
      have h7 : ‖r • e‖ ≤ ‖x + r • e‖ + ‖x‖ := by
        simpa using norm_sub_le (x + r • e) x
      linarith [le_abs_self R, le_abs_self R']
    have h2 : I = ⟪tcl _ (hT r).continuous (hTc r), u - v⟫_ℂ := by
      rw [inner_sub_right, h1, sub_zero, inner_tcl]
      exact (const_of_weak_zero h i hφ hc r).symm
    rw [h2, ← hnorm r]
    refine (norm_inner_le_norm _ _).trans ?_
    gcongr
    rw [← dist_eq_norm, dist_comm]
    exact (Metric.mem_ball.1 hd).le
  by_contra hI
  have h1 : 0 < ‖I‖ := norm_pos_iff.2 hI
  have hM : 0 ≤ M := norm_nonneg _
  have h2 := key (‖I‖ / (2 * (M + 1))) (by positivity)
  have h3 : M * (‖I‖ / (2 * (M + 1))) ≤ ‖I‖ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

end W

/-- `H¹(ℝⁿ)` as the closed graph of the weak gradient in `L² × L²`. -/
def H1g (n : ℕ) : Submodule ℂ (WithLp 2 (L2 n × L2V n)) where
  carrier := {p | IsWeakGradient p.fst p.snd}
  add_mem' := W.isWeakGradient_add
  zero_mem' := W.isWeakGradient_zero
  smul_mem' c _ h := W.isWeakGradient_smul c h

theorem mem_H1g {p : WithLp 2 (L2 n × L2V n)} : p ∈ H1g n ↔ IsWeakGradient p.fst p.snd := Iff.rfl

theorem isClosed_H1g : IsClosed (H1g n : Set (WithLp 2 (L2 n × L2V n))) := W.isClosed_weak

instance : CompleteSpace (H1g n) := isClosed_H1g.completeSpace_coe

theorem isWeakGradient_unique {u : L2 n} {G G' : L2V n} (h : IsWeakGradient u G)
    (h' : IsWeakGradient u G') : G = G' := W.unique h h'

/-- The concrete form system. -/
def sys (n : ℕ) : FormSys (H1g n) (L2 n) (L2V n) where
  j := (WithLp.fstL 2 ℂ (L2 n) (L2V n)) ∘L (H1g n).subtypeL
  D := (WithLp.sndL 2 ℂ (L2 n) (L2V n)) ∘L (H1g n).subtypeL
  inj := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ (h : p.fst = q.fst)
    have h1 : IsWeakGradient p.fst p.snd := hp
    have h2 : IsWeakGradient q.fst q.snd := hq
    have h3 : p.snd = q.snd := W.unique h1 (h ▸ h2)
    exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h h3))
  dense := W.dense_weak.mono (by
    rintro u ⟨G, hG⟩
    exact ⟨⟨WithLp.toLp 2 (u, G), hG⟩, rfl⟩)
  normSq u := WithLp.prod_norm_sq_eq_of_L2 (u : WithLp 2 (L2 n × L2V n))

theorem sys_isWeakGradient (u : H1g n) : IsWeakGradient ((sys n).j u) ((sys n).D u) := u.2

theorem exists_sys {u : L2 n} {G : L2V n} (h : IsWeakGradient u G) :
    ∃ x : H1g n, (sys n).j x = u ∧ (sys n).D x = G := ⟨⟨WithLp.toLp 2 (u, G), h⟩, rfl, rfl⟩

theorem sys_D_eq_zero (hn : 1 ≤ n) (u : H1g n) (h : (sys n).D u = 0) : u = 0 := by
  refine (sys n).inj ?_
  rw [map_zero]
  exact W.eq_zero_of_weak_zero hn (h ▸ sys_isWeakGradient u)

/-! ### Coefficients -/

/-- `A` acting on `ℂⁿ`. -/
def matL (A : Matrix (Fin n) (Fin n) ℂ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A

theorem matL_apply (A : Matrix (Fin n) (Fin n) ℂ) (ξ : EuclideanSpace ℂ (Fin n)) :
    (matL A ξ).ofLp = A *ᵥ ξ.ofLp := rfl

theorem inner_matL (A : Matrix (Fin n) (Fin n) ℂ) (ξ ζ : EuclideanSpace ℂ (Fin n)) :
    ⟪ζ, matL A ξ⟫_ℂ = ∑ i, (A *ᵥ ξ.ofLp) i * conj (ζ i) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, matL_apply]

theorem inner_matL_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ)
    (ξ ζ : EuclideanSpace ℂ (Fin n)) : ⟪ζ, matL Aᴴ ξ⟫_ℂ = ⟪matL A ζ, ξ⟫_ℂ := by
  have : matL Aᴴ = ContinuousLinearMap.adjoint (matL A) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← Matrix.star_eq_conjTranspose]
    exact map_star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) A
  rw [this, ContinuousLinearMap.adjoint_inner_right]

theorem norm_matL_le {A : Matrix (Fin n) (Fin n) ℂ} {Lam : ℝ} (hL : 0 ≤ Lam)
    (h : ∀ ξ ζ : EuclideanSpace ℂ (Fin n),
      ‖∑ i, (A *ᵥ ξ.ofLp) i * conj (ζ i)‖ ≤ Lam * ‖ξ‖ * ‖ζ‖) : ‖matL A‖ ≤ Lam := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun ξ => ?_
  have h1 := h ξ (matL A ξ)
  rw [← inner_matL, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h1
  by_contra hc
  have h0 : 0 < ‖matL A ξ‖ := (by positivity : 0 ≤ Lam * ‖ξ‖).trans_lt (not_le.1 hc)
  nlinarith

theorem aestronglyMeasurable_matL {A : E n → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, AEStronglyMeasurable (fun x => A x i j) volume) :
    AEStronglyMeasurable (fun x => matL (A x)) volume := by
  have h1 : Continuous (matL : Matrix (Fin n) (Fin n) ℂ → _) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have h2 : AEStronglyMeasurable A volume :=
    (aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j =>
      (hA i j).aemeasurable : AEMeasurable (fun x i j => A x i j) volume).aestronglyMeasurable
  exact h1.comp_aestronglyMeasurable h2

theorem exists_coeff_aux {lam Lam : ℝ} (hlam : 0 < lam) (hL : 0 ≤ Lam)
    {A : E n → Matrix (Fin n) (Fin n) ℂ} (hA : IsElliptic lam Lam A) :
    ∃ a : Coeff (L2V n) lam Lam, ∀ F : L2V n, ∀ᵐ x, (a.M F x).ofLp = A x *ᵥ (F x).ofLp := by
  have hb : ∀ᵐ x, ‖matL (A x)‖ ≤ Lam := hA.upper.mono fun x hx => norm_matL_le hL hx
  have hm : MemLp (fun x => matL (A x)) ∞ (volume : Measure (E n)) :=
    memLp_top_of_bound (aestronglyMeasurable_matL hA.measurable) Lam hb
  set M : L2V n →L[ℂ] L2V n := Lp.operatorMultiplication 2 (hm.toLp _)
  have hM (F : L2V n) : ∀ᵐ x, M F x = matL (A x) (F x) := by
    filter_upwards [Lp.operatorMultiplication_ae (p := 2) (hm.toLp _) F, hm.coeFn_toLp]
      with x h1 h2
    rw [h1, h2]
  refine ⟨⟨M, hlam, fun F => ?_, ?_⟩, fun F => (hM F).mono fun x hx => ?_⟩
  · have h1 : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := (Lp.integral_norm_sq_eq_norm_sq F).symm
    have hi := L2.integrable_inner (𝕜 := ℂ) (M F) F
    have hi2 : Integrable fun x => ‖F x‖ ^ 2 := (Lp.memLp F).integrable_norm_pow (by norm_num)
    rw [h1, ← integral_const_mul, L2.inner_def]
    have h3 : (∫ x, ⟪M F x, F x⟫_ℂ).re = ∫ x, (⟪M F x, F x⟫_ℂ).re := (integral_re hi).symm
    rw [h3]
    refine integral_mono_ae (hi2.const_mul _) hi.re ?_
    filter_upwards [hM F, hA.lower] with x h4 h5
    change _ ≤ (⟪M F x, F x⟫_ℂ).re
    rw [h4, ← inner_conj_symm, Complex.conj_re, inner_matL]
    exact h5 _
  · refine (Lp.norm_operatorMultiplication_le _).trans ?_
    exact Lp.norm_le_of_ae_bound_top hL (hm.coeFn_toLp.and hb |>.mono fun x hx => by
      rw [hx.1]; exact hx.2)
  · change (M F x).ofLp = _
    rw [hx, matL_apply]

theorem IsElliptic.conjTranspose {lam Lam : ℝ} {A : E n → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsElliptic lam Lam A) : IsElliptic lam Lam fun x => (A x)ᴴ where
  measurable i j := Complex.continuous_conj.comp_aestronglyMeasurable (hA.measurable j i)
  lower := hA.lower.mono fun x hx ξ => by
    rw [← inner_matL, inner_matL_conjTranspose, ← inner_conj_symm, Complex.conj_re, inner_matL]
    exact hx ξ
  upper := hA.upper.mono fun x hx ξ ζ => by
    rw [← inner_matL, inner_matL_conjTranspose, norm_inner_symm, inner_matL, mul_right_comm]
    exact hx ζ ξ

theorem isMult_adj_aux {lam Lam : ℝ} {a : Coeff (L2V n) lam Lam}
    {A : E n → Matrix (Fin n) (Fin n) ℂ} (hA : IsElliptic lam Lam A)
    (h : ∀ F : L2V n, ∀ᵐ x, (a.M F x).ofLp = A x *ᵥ (F x).ofLp) :
    ∀ F : L2V n, ∀ᵐ x, (a.adj.M F x).ofLp = (A x)ᴴ *ᵥ (F x).ofLp := by
  obtain ⟨b, hb⟩ := exists_coeff_aux a.pos ((norm_nonneg _).trans a.up) hA.conjTranspose
  have : a.adj.M = b.M := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun F G => ?_).symm
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h G, hb F] with x h1 h2
    have h1 : a.M G x = matL (A x) (G x) := WithLp.ofLp_injective 2 h1
    have h2 : b.M F x = matL (A x)ᴴ (F x) := WithLp.ofLp_injective 2 h2
    rw [h1, h2, ← inner_conj_symm, inner_matL_conjTranspose, inner_conj_symm]
  rw [this]
  exact hb

/-- The coefficient operator: multiplication by an elliptic field. -/
theorem exists_coeff {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) {A : E n → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsElliptic lam Lam A) : ∃ a : Coeff (L2V n) lam Lam,
      ∀ F : L2V n, ∀ᵐ x, (a.M F x).ofLp = A x *ᵥ (F x).ofLp :=
  exists_coeff_aux hlam (hlam.le.trans hle) hA

/-- `a` is multiplication by some elliptic field. -/
def IsMult {lam Lam : ℝ} (a : Coeff (L2V n) lam Lam) : Prop :=
  ∃ A : E n → Matrix (Fin n) (Fin n) ℂ, IsElliptic lam Lam A ∧
    ∀ F : L2V n, ∀ᵐ x, (a.M F x).ofLp = A x *ᵥ (F x).ofLp

theorem IsMult.adj {lam Lam : ℝ} {a : Coeff (L2V n) lam Lam} (h : IsMult a) : IsMult a.adj := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨_, hA.conjTranspose, isMult_adj_aux hA h⟩

/-- The `i`-th component `L²(ℝⁿ; ℂⁿ) → L²(ℝⁿ; ℂ)`. -/
def comp (i : Fin n) : L2V n →L[ℂ] L2 n :=
  (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2 volume

/-- Dyadic cubes of side `2ᵏ` in Euclidean space. -/
def cube (k : ℤ) (m : Fin n → ℤ) : Set (E n) := {x | x.ofLp ∈ dyadicCube k m}

/-- The dyadic average `A_k f (x)`: the mean over the cube of side `2ᵏ` containing `x`. -/
def avg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℤ) (f : E n → F) (x : E n) : F :=
  ⨍ y in cube k (dyadicIndex k x.ofLp), f y

/-! ### Cubes -/

theorem measurableSet_cube (k : ℤ) (m : Fin n → ℤ) : MeasurableSet (cube k m) :=
  (PiLp.volume_preserving_ofLp (Fin n)).measurable (measurableSet_dyadicCube k m)

theorem volume_cube (k : ℤ) (m : Fin n → ℤ) :
    volume (cube k m) = ENNReal.ofReal (((2 : ℝ) ^ k) ^ n) := by
  have := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (measurableSet_dyadicCube k m).nullMeasurableSet
  rwa [volume_dyadicCube, Fintype.card_fin] at this

/-- `P_t = (1 - t²Δ)⁻¹`. -/
def P (n : ℕ) (t : ℝ) : L2 n →L[ℂ] H1g n := (sys n).resV (Coeff.one (L2V n)) t

end Kato
