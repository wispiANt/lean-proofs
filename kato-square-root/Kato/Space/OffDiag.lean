module

/- Off-diagonal bounds for `Θ_t`, by Davies' exponential weights. -/
public import Kato.Space.Basic
public import TauCeti.Analysis.PDE.Kato.OffDiagonal
public import TauCeti.MeasureTheory.Integral.Exp.LipschitzWeight

@[expose] public section

open MeasureTheory TauCeti
open scoped ENNReal NNReal InnerProductSpace ContDiff ComplexConjugate Matrix Gradient

noncomputable section

namespace Kato

variable {n : ℕ}

theorem gradient_coord (f : E n → ℝ) (x : E n) (i : Fin n) :
    (∇ f x) i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h1 : ⟪∇ f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = fderiv ℝ f x (EuclideanSpace.single i 1) :=
    InnerProductSpace.toDual_symm_apply
  rw [← h1, EuclideanSpace.inner_single_right]
  simp

theorem integrable_mul_cc (u : L2 n) {g : E n → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable fun x => u x * (g x : ℂ) :=
  (Lp.memLp u).integrable_mul (W.memLp_ofReal g hg hc)

/-- Leibniz rule: multiplication by a bounded smooth function with bounded gradient acts on `H¹`. -/
theorem exists_smul_H1g (u : H1g n) {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hB' : ∀ x, ‖∇ ψ x‖ ≤ B) : ∃ v : H1g n,
      (∀ᵐ x, (sys n).j v x = (ψ x : ℂ) * (sys n).j u x) ∧
      ∀ᵐ x, (sys n).D v x = (ψ x : ℂ) • (sys n).D u x +
        (sys n).j u x • EuclideanSpace.ofRealCLM (∇ ψ x) := by
  set U := (sys n).j u
  set G := (sys n).D u
  have hψm : AEStronglyMeasurable (fun x => (ψ x : ℂ)) (volume : Measure (E n)) :=
    (Complex.continuous_ofReal.comp hψ.continuous).aestronglyMeasurable
  have hgc : Continuous (∇ ψ) :=
    (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (hψ.continuous_fderiv (by simp))
  have hn (x : E n) : ‖(ψ x : ℂ)‖ ≤ B := by rw [Complex.norm_real]; exact hB x
  have h1 : MemLp (fun x => (ψ x : ℂ) * U x) 2 volume :=
    (Lp.memLp U).of_le_mul (hψm.mul (Lp.aestronglyMeasurable U)) (c := B)
      (.of_forall fun x => by rw [norm_mul]; gcongr; exact hn x)
  have h2 : MemLp (fun x => (ψ x : ℂ) • G x) 2 volume :=
    (Lp.memLp G).of_le_mul (hψm.smul (Lp.aestronglyMeasurable G)) (c := B)
      (.of_forall fun x => by rw [norm_smul]; gcongr; exact hn x)
  have h3 : MemLp (fun x => U x • EuclideanSpace.ofRealCLM (∇ ψ x)) 2 volume :=
    (Lp.memLp U).of_le_mul ((Lp.aestronglyMeasurable U).smul
      (EuclideanSpace.ofRealCLM.continuous.comp hgc).aestronglyMeasurable) (c := B)
      (.of_forall fun x => by
        rw [norm_smul, EuclideanSpace.norm_ofRealCLM, mul_comm]; gcongr; exact hB' x)
  have h4 := h2.add h3
  have hw : IsWeakGradient (h1.toLp _) (h4.toLp _) := by
    intro φ hφ hc i
    set e : E n := EuclideanSpace.single i 1
    have h := sys_isWeakGradient u (fun x => φ x * ψ x) (hφ.mul hψ) hc.mul_right i
    have hd (x : E n) : fderiv ℝ (fun x => φ x * ψ x) x e =
        φ x * fderiv ℝ ψ x e + ψ x * fderiv ℝ φ x e := by
      rw [fderiv_fun_mul (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
      simp
    have i1 := integrable_mul_cc U (hφ.continuous.mul (W.continuous_partial hψ e))
      hc.mul_right
    have i2 := integrable_mul_cc U (hψ.continuous.mul (W.continuous_partial hφ e))
      (W.hasCompactSupport_partial hc e).mul_left
    have i3 := integrable_mul_cc (W.cmp i G) (hφ.continuous.mul hψ.continuous) hc.mul_right
    have e1 : ∫ x, U x * ((fderiv ℝ (fun x => φ x * ψ x) x e : ℝ) : ℂ) =
        (∫ x, U x * ((φ x * fderiv ℝ ψ x e : ℝ) : ℂ)) +
          ∫ x, U x * ((ψ x * fderiv ℝ φ x e : ℝ) : ℂ) := by
      refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (integral_add i1 i2)
      dsimp only [Pi.mul_apply]
      rw [hd, Complex.ofReal_add, mul_add]
    have e2 : ∫ x, G x i * ((φ x * ψ x : ℝ) : ℂ) = ∫ x, W.cmp i G x * ((φ x * ψ x : ℝ) : ℂ) :=
      integral_congr_ae ((W.cmp_ae i G).mono fun x hx => by dsimp only; rw [hx])
    have e3 : ∫ x, h1.toLp _ x * ((fderiv ℝ φ x e : ℝ) : ℂ) =
        ∫ x, U x * ((ψ x * fderiv ℝ φ x e : ℝ) : ℂ) :=
      integral_congr_ae (h1.coeFn_toLp.mono fun x hx => by
        dsimp only; rw [hx, Complex.ofReal_mul]; ring)
    have e4 : ∫ x, h4.toLp _ x i * ((φ x : ℝ) : ℂ) =
        (∫ x, W.cmp i G x * ((φ x * ψ x : ℝ) : ℂ)) +
          ∫ x, U x * ((φ x * fderiv ℝ ψ x e : ℝ) : ℂ) := by
      refine Eq.trans (integral_congr_ae ?_) (integral_add i3 i1)
      filter_upwards [h4.coeFn_toLp, W.cmp_ae i G] with x hx hx'
      rw [hx, hx']
      simp only [Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.ofRealCLM_apply, gradient_coord, Complex.ofReal_mul]
      ring
    rw [e3, e4]
    change ∫ x, U x * ((fderiv ℝ (fun x => φ x * ψ x) x e : ℝ) : ℂ) =
      -∫ x, G x i * ((φ x * ψ x : ℝ) : ℂ) at h
    rw [e1, e2] at h
    linear_combination h
  obtain ⟨v, hv, hv'⟩ := exists_sys hw
  exact ⟨v, hv ▸ h1.coeFn_toLp, hv' ▸ h4.coeFn_toLp⟩

/-- Pointwise estimate of the forcing term. -/
theorem forcing_le {lam t c ψ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (hc : 0 ≤ c) (hψ : 0 ≤ ψ)
    (F D : EuclideanSpace ℂ (Fin n)) (z : ℂ) {g : E n} (hg : ‖g‖ ≤ 1) :
    t * (⟪F, (ψ : ℂ) • D + z • EuclideanSpace.ofRealCLM ((2 * (c / t) * ψ) • g)⟫_ℂ).re ≤
      3 * lam / 4 * t ^ 2 * (ψ * ‖D‖ ^ 2) + 1 / 4 * (ψ * ‖z‖ ^ 2) +
        (1 / (3 * lam) + 4 * c ^ 2) * (ψ * ‖F‖ ^ 2) := by
  have h1 : (⟪F, (ψ : ℂ) • D + z • EuclideanSpace.ofRealCLM ((2 * (c / t) * ψ) • g)⟫_ℂ).re ≤
      ‖F‖ * (ψ * ‖D‖ + ‖z‖ * (2 * (c / t) * ψ)) := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, EuclideanSpace.norm_ofRealCLM, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hψ, Real.norm_of_nonneg (by positivity)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) hg) (norm_nonneg _))
  have h2 := mul_le_mul_of_nonneg_left h1 ht.le
  have h3 : t * (‖F‖ * (ψ * ‖D‖ + ‖z‖ * (2 * (c / t) * ψ))) =
      ψ * (‖F‖ * (t * ‖D‖) + 2 * c * ‖F‖ * ‖z‖) := by field_simp
  have h4 : ‖F‖ * (t * ‖D‖) ≤ 3 * lam / 4 * (t * ‖D‖) ^ 2 + 1 / (3 * lam) * ‖F‖ ^ 2 := by
    have : 3 * lam / 4 * (t * ‖D‖) ^ 2 + 1 / (3 * lam) * ‖F‖ ^ 2 - ‖F‖ * (t * ‖D‖) =
        (3 * lam * (t * ‖D‖) - 2 * ‖F‖) ^ 2 / (12 * lam) := by field_simp; ring
    have h5 : 0 ≤ (3 * lam * (t * ‖D‖) - 2 * ‖F‖) ^ 2 / (12 * lam) := by positivity
    linarith
  have h5 : 2 * c * ‖F‖ * ‖z‖ ≤ 1 / 4 * ‖z‖ ^ 2 + 4 * c ^ 2 * ‖F‖ ^ 2 := by
    nlinarith [sq_nonneg (‖z‖ / 2 - 2 * c * ‖F‖)]
  have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) hψ
  linarith

/-- The weighted estimate behind the off-diagonal bound. -/
theorem weighted_divV {lam Lam : ℝ} (hL : 0 < Lam) (a : Coeff (L2V n) lam Lam) (ha : IsMult a)
    {t : ℝ} (ht : 0 < t) (F : L2V n) {φ : E n → ℝ} {B : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφL : LipschitzWith 1 φ) (hφB : ∀ x, |φ x| ≤ B) :
    ∫ x, Real.exp (2 * (PDE.daviesGaffneyRate lam Lam / t) * φ x) *
        ‖(sys n).j ((sys n).divV a t F) x‖ ^ 2 ≤
      ∫ x, Real.exp (2 * (PDE.daviesGaffneyRate lam Lam / t) * φ x) *
        (2 * (1 / (3 * lam) + 4 * PDE.daviesGaffneyRate lam Lam ^ 2) * ‖F x‖ ^ 2) := by
  obtain ⟨A, hA, hM⟩ := ha
  have hlam := a.pos
  set c := PDE.daviesGaffneyRate lam Lam
  have hc : 0 ≤ c := PDE.daviesGaffneyRate_nonneg lam hL.le
  set w := (sys n).divV a t F
  have hsol := (sys n).isWeakSol_divV a ht F
  set ψ : E n → ℝ := fun x => Real.exp (2 * (c / t) * φ x) with hψdef
  have hψ : ContDiff ℝ ∞ ψ := Real.contDiff_exp.comp (contDiff_const.mul hφ)
  have hψ0 (x : E n) : 0 ≤ ψ x := Real.exp_nonneg _
  have hg (x : E n) : ‖∇ φ x‖ ≤ 1 := by
    have h1 : ‖∇ φ x‖ = ‖fderiv ℝ φ x‖ := LinearIsometryEquiv.norm_map _ _
    rw [h1]
    exact_mod_cast norm_fderiv_le_of_lipschitz ℝ hφL
  have hgr (x : E n) : ∇ ψ x = (2 * (c / t) * ψ x) • ∇ φ x := gradient_exp_const_mul φ _ x
  set B' := Real.exp (2 * (c / t) * B)
  have hψB (x : E n) : ψ x ≤ B' := by
    refine Real.exp_le_exp.2 ?_
    gcongr
    exact (le_abs_self _).trans (hφB x)
  have hB' : 0 ≤ B' := Real.exp_nonneg _
  obtain ⟨v, hv, hDv⟩ := exists_smul_H1g w hψ (B := (1 + 2 * (c / t)) * B')
    (fun x => by
      rw [abs_of_nonneg (hψ0 x)]
      refine (hψB x).trans ?_
      have : 0 ≤ 2 * (c / t) * B' := by positivity
      linarith)
    (fun x => by
      rw [hgr, norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) (hψ0 x))]
      calc 2 * (c / t) * ψ x * ‖∇ φ x‖ ≤ 2 * (c / t) * B' * 1 := by gcongr; exacts [hψB x, hg x]
        _ ≤ _ := by linarith)
  -- integrability
  have hψm : AEStronglyMeasurable ψ (volume : Measure (E n)) := hψ.continuous.aestronglyMeasurable
  have hψb : ∀ᵐ x, ‖ψ x‖ ≤ B' := .of_forall fun x => by
    rw [Real.norm_of_nonneg (hψ0 x)]; exact hψB x
  have iu : Integrable fun x => ψ x * ‖(sys n).j w x‖ ^ 2 :=
    ((Lp.memLp _).integrable_norm_pow (by norm_num)).bdd_mul hψm hψb
  have iD : Integrable fun x => ψ x * ‖(sys n).D w x‖ ^ 2 :=
    ((Lp.memLp _).integrable_norm_pow (by norm_num)).bdd_mul hψm hψb
  have iF : Integrable fun x => ψ x * ‖F x‖ ^ 2 :=
    ((Lp.memLp _).integrable_norm_pow (by norm_num)).bdd_mul hψm hψb
  have hcoe : ∀ᵐ x, a.M ((sys n).D w) x = matL (A x) ((sys n).D w x) :=
    (hM ((sys n).D w)).mono fun x hx => WithLp.ofLp_injective 2 hx
  have hform : (fun x => (⟪a.M ((sys n).D w) x, (sys n).D v x⟫_ℂ).re) =ᵐ[volume] fun x =>
      (⟪a.M ((sys n).D w) x, (ψ x : ℂ) • (sys n).D w x +
        (sys n).j w x • EuclideanSpace.ofRealCLM (∇ ψ x)⟫_ℂ).re :=
    hDv.mono fun x hx => by dsimp only; rw [hx]
  have key := PDE.daviesGaffney_weighted_energy_le (μ := (volume : Measure (E n))) (Lam := Lam)
    (t := t) (u := (sys n).j w) (w := a.M ((sys n).D w)) (gu := (sys n).D w) (φ := φ) hlam.le
    (by
      filter_upwards [hcoe, hA.lower] with x h1 h2
      rw [h1, ← inner_conj_symm, Complex.conj_re, inner_matL]
      exact h2 _)
    (by
      filter_upwards [hcoe, hA.upper] with x h1 h2
      rw [h1]
      exact (matL (A x)).le_of_opNorm_le (norm_matL_le hL.le h2) _)
    (.of_forall hg) iu
    ((L2.integrable_inner (𝕜 := ℂ) (a.M ((sys n).D w)) ((sys n).D v)).re.congr hform)
    iD.aestronglyMeasurable
  change 3 / 4 * (∫ x, ψ x * ‖(sys n).j w x‖ ^ 2) + 3 * lam / 4 * t ^ 2 *
      (∫ x, ψ x * ‖(sys n).D w x‖ ^ 2) ≤ (∫ x, ψ x * ‖(sys n).j w x‖ ^ 2) + t ^ 2 *
      ∫ x, (⟪a.M ((sys n).D w) x, (ψ x : ℂ) • (sys n).D w x +
        (sys n).j w x • EuclideanSpace.ofRealCLM (∇ ψ x)⟫_ℂ).re at key
  rw [← integral_congr_ae hform] at key
  -- the equation tested with `v`
  have hre (X Y : L2V n) : ∫ x, (⟪X x, Y x⟫_ℂ).re = (⟪X, Y⟫_ℂ).re := by
    rw [L2.inner_def]
    exact integral_re (L2.integrable_inner (𝕜 := ℂ) X Y)
  have hj : (⟪(sys n).j w, (sys n).j v⟫_ℂ).re = ∫ x, ψ x * ‖(sys n).j w x‖ ^ 2 := by
    rw [L2.inner_def]
    refine (integral_re (L2.integrable_inner (𝕜 := ℂ) ((sys n).j w) ((sys n).j v))).symm.trans ?_
    refine integral_congr_ae (hv.mono fun x hx => ?_)
    change (⟪(sys n).j w x, (sys n).j v x⟫_ℂ).re = _
    rw [hx, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    norm_cast
  have h1 := congrArg Complex.re (hsol v)
  rw [inner_zero_left, zero_add, Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, hj] at h1
  rw [hre, h1, ← hre] at key
  have h2 : t * ∫ x, (⟪F x, (sys n).D v x⟫_ℂ).re ≤ ∫ x,
      (3 * lam / 4 * t ^ 2 * (ψ x * ‖(sys n).D w x‖ ^ 2) + 1 / 4 * (ψ x * ‖(sys n).j w x‖ ^ 2) +
        (1 / (3 * lam) + 4 * c ^ 2) * (ψ x * ‖F x‖ ^ 2)) := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℂ) F ((sys n).D v)).re.const_mul t)
      (((iD.const_mul _).add (iu.const_mul _)).add (iF.const_mul _)) ?_
    filter_upwards [hDv] with x hx
    change t * (⟪F x, (sys n).D v x⟫_ℂ).re ≤ _
    rw [hx, hgr]
    exact forcing_le hlam ht hc (hψ0 x) _ _ _ (hg x)
  have h4 : ∫ x, (3 * lam / 4 * t ^ 2 * (ψ x * ‖(sys n).D w x‖ ^ 2) +
      1 / 4 * (ψ x * ‖(sys n).j w x‖ ^ 2) +
        (1 / (3 * lam) + 4 * c ^ 2) * (ψ x * ‖F x‖ ^ 2)) =
      3 * lam / 4 * t ^ 2 * (∫ x, ψ x * ‖(sys n).D w x‖ ^ 2) +
        1 / 4 * (∫ x, ψ x * ‖(sys n).j w x‖ ^ 2) +
        (1 / (3 * lam) + 4 * c ^ 2) * ∫ x, ψ x * ‖F x‖ ^ 2 :=
    (integral_add ((iD.const_mul _).add (iu.const_mul _)) (iF.const_mul _)).trans
      (congrArg₂ (· + ·) ((integral_add (iD.const_mul _) (iu.const_mul _)).trans
        (congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _)))
        (integral_const_mul _ _))
  rw [h4] at h2
  have h3 : ∫ x, ψ x * (2 * (1 / (3 * lam) + 4 * c ^ 2) * ‖F x‖ ^ 2) =
      2 * (1 / (3 * lam) + 4 * c ^ 2) * ∫ x, ψ x * ‖F x‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)
  change ∫ x, ψ x * ‖(sys n).j w x‖ ^ 2 ≤ ∫ x, ψ x * (_ * ‖F x‖ ^ 2)
  rw [h3]
  linarith

/-- Off-diagonal bound for `Θ_t`. `c` and `C` are chosen before the coefficient, the scale and the sets. -/
theorem offdiag {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) : ∃ c > 0, ∃ C : ℝ≥0,
    ∀ (a : Coeff (L2V n) lam Lam), IsMult a → ∀ (t : ℝ), 0 < t → ∀ (P Q : Set (E n)) (d : ℝ),
      MeasurableSet P → MeasurableSet Q → (∀ x ∈ P, ∀ y ∈ Q, d ≤ dist x y) → ∀ F : L2V n,
      (∀ᵐ x, x ∉ Q → F x = 0) →
      ∫⁻ x in P, ‖(sys n).theta a t F x‖ₑ ^ 2 ≤
        C * ENNReal.ofReal (Real.exp (-(c * d / t))) * ‖F‖ₑ ^ 2 := by
  have hL : 0 < Lam := hlam.trans_le hle
  set c := PDE.daviesGaffneyRate lam Lam
  have hc : 0 < c := PDE.daviesGaffneyRate_pos hlam hL
  set K : ℝ := 2 * (1 / (3 * lam) + 4 * c ^ 2)
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * c, by positivity, ⟨K * Lam ^ 2, by positivity⟩, ?_⟩
  intro a ha t ht P Q d _ _ hd F hF
  have hMF : ∀ᵐ x, x ∉ Q → a.M F x = 0 := by
    obtain ⟨A, -, hM⟩ := id ha
    filter_upwards [hF, hM F] with x h1 h2 h3
    refine WithLp.ofLp_injective 2 ?_
    rw [h2, h1 h3]
    simp
  have i1 : Integrable fun x => ‖(sys n).theta a t F x‖ ^ 2 :=
    (Lp.memLp _).integrable_norm_pow (by norm_num)
  have h := setIntegral_le_exp_neg_mul_integral_of_forall_integral_exp_mul_le (s := P) (t := Q)
    (d := d) (c := 2 * (c / t)) (a := fun x => ‖(sys n).theta a t F x‖ ^ 2)
    (b := fun x => K * ‖a.M F x‖ ^ 2) i1 (.of_forall fun x => sq_nonneg _)
    (hMF.mono fun x hx hq => by simp [hx hq]) (by positivity) hd
    fun φ B hφ hφL hφB => weighted_divV hL a ha ht (a.M F) hφ hφL hφB
  rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq] at h
  have h1 : ∫ x in P, ‖(sys n).theta a t F x‖ ^ 2 ≤
      K * Lam ^ 2 * Real.exp (-(2 * c * d / t)) * ‖F‖ ^ 2 := by
    refine h.trans ?_
    have h2 : ‖a.M F‖ ^ 2 ≤ (Lam * ‖F‖) ^ 2 := by gcongr; exact a.norm_M_le F
    calc _ ≤ Real.exp (-(2 * (c / t) * d)) * (K * (Lam * ‖F‖) ^ 2) := by gcongr
      _ = _ := by
        rw [show 2 * (c / t) * d = 2 * c * d / t by ring]; ring
  have h3 : ∫⁻ x in P, ‖(sys n).theta a t F x‖ₑ ^ 2 =
      ENNReal.ofReal (∫ x in P, ‖(sys n).theta a t F x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal i1.integrableOn (.of_forall fun x => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h3]
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  congr 2
  exact ENNReal.ofReal_eq_coe_nnreal _

end Kato
