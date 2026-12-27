module

/- Translations on `L²(ℝⁿ)`: `translate_le`, `comp_D_P`, bridge to Tau Ceti weak derivatives. informal-proof.md section 4c.
 Uses (does not copy) Tau Ceti `Analysis/Sobolev/WeakDeriv/Translation`. -/
public import Kato.Space.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient
public import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Invariant

@[expose] public section

open MeasureTheory TauCeti
open scoped ENNReal NNReal InnerProductSpace ContDiff ComplexConjugate Matrix

noncomputable section

namespace Kato.R3

variable {n : ℕ}

theorem comp_ae (i : Fin n) (G : L2V n) : ∀ᵐ x, comp i G x = G x i :=
  ContinuousLinearMap.coeFn_compLpL _ _

theorem li_top {F : Type*} [NormedAddCommGroup F] (u : Lp F 2 (volume : Measure (E n))) :
    LocallyIntegrableOn u ((⊤ : TopologicalSpace.Opens (E n)) : Set (E n)) volume :=
  ((Lp.memLp u).locallyIntegrable Fact.out).locallyIntegrableOn _

/-- Bridge to Tau Ceti's weak directional derivatives. -/
theorem isWeakGradient_iff {u : L2 n} {G : L2V n} : IsWeakGradient u G ↔
    ∀ i, HasWeakLineDerivOn volume ⊤ u (comp i G) (EuclideanSpace.single i (1 : ℝ)) := by
  have key (i : Fin n) (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ) :
      (∫ x, lineDeriv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) • u x =
        -∫ x, φ x • comp i G x) ↔
      ∫ x, u x * ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) =
        -∫ x, G x i * ((φ x : ℝ) : ℂ) := by
    have h1 : ∫ x, φ x • comp i G x = ∫ x, G x i * ((φ x : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [comp_ae i G] with x hx
      rw [hx, Complex.real_smul, mul_comm]
    rw [h1]
    simp_rw [((hφ.differentiable (by simp)) _).lineDeriv_eq_fderiv, Complex.real_smul, mul_comm]
  constructor
  · intro h i
    rw [hasWeakLineDerivOn_iff (li_top _) (li_top _)]
    exact fun φ hφ hc _ => (key i φ hφ).2 (h φ hφ hc i)
  · intro h φ hφ hc i
    exact (key i φ hφ).1 ((hasWeakLineDerivOn_iff (li_top _) (li_top _)).1 (h i) φ hφ hc
      (by simp))

theorem enorm_sq_eq' {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
    (f : α → F) (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simpa using this

/-- Translation estimate on `H¹`. -/
theorem _root_.Kato.translate_le (u : H1g n) (h : E n) :
    ∫⁻ x, ‖(sys n).j u (x + h) - (sys n).j u x‖ₑ ^ 2 ≤ ‖h‖ₑ ^ 2 * ‖(sys n).D u‖ₑ ^ 2 := by
  have hw := isWeakGradient_iff.1 (sys_isWeakGradient u)
  have h1 := HasWeakLineDerivOn.sum_direction Finset.univ (li_top _)
    fun i _ => (hw i).smul_direction (h i)
  have h2 : ∑ i, h i • EuclideanSpace.single i (1 : ℝ) = h := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [h2] at h1
  have h3 := h1.eLpNorm_comp_add_sub_le (p := 2) (by norm_num)
  have hm : AEStronglyMeasurable (fun x => (sys n).j u (x + h) - (sys n).j u x) volume :=
    ((Lp.aestronglyMeasurable _).comp_measurePreserving (measurePreserving_add_right _ h)).sub
      (Lp.aestronglyMeasurable _)
  rw [← enorm_sq_eq' _ hm, ← mul_pow]
  gcongr
  refine h3.trans ?_
  rw [Lp.eNorm_def, ← eNorm_norm h, ← eLpNorm_const_smul]
  refine eLpNorm_mono_ae (by simpa using h1.locallyIntegrableOn_deriv.aestronglyMeasurable) ?_
  filter_upwards [ae_all_iff.2 fun i => comp_ae i ((sys n).D u)] with x hx
  simp only [hx, Pi.smul_apply, norm_smul, norm_norm]
  calc ‖∑ i, h i • (sys n).D u x i‖ ≤ ∑ i, ‖h i‖ * ‖(sys n).D u x i‖ :=
        (norm_sum_le _ _).trans (by simp)
    _ ≤ √(∑ i, ‖h i‖ ^ 2) * √(∑ i, ‖(sys n).D u x i‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]

/-! ### Translations -/

/-- Translation on `L²`. -/
abbrev tr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E n) :=
  Measure.translateLp (F := F) (volume : Measure (E n)) 2 a

theorem inner_tr {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
    (a : E n) (f g : Lp F 2 (volume : Measure (E n))) : ⟪tr a f, tr a g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_add_right_eq_self (fun x => ⟪f x, g x⟫_ℂ) a]
  refine integral_congr_ae ?_
  filter_upwards [Measure.coeFn_translateLp a f, Measure.coeFn_translateLp a g] with x h1 h2
  rw [h1, h2]; rfl

theorem tr_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E n) (g : Lp F 2 (volume : Measure (E n))) : tr a (tr (-a) g) = g := by
  rw [tr, tr, ← Measure.translateLp_symm, LinearIsometryEquiv.apply_symm_apply]

theorem comp_tr (a : E n) (i : Fin n) (G : L2V n) : comp i (tr a G) = tr a (comp i G) := by
  refine Lp.ext ?_
  filter_upwards [comp_ae i (tr a G), Measure.coeFn_translateLp a G,
    Measure.coeFn_translateLp a (comp i G),
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae (comp_ae i G)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3]; exact h4.symm

theorem isWeakGradient_tr {u : L2 n} {G : L2V n} (h : IsWeakGradient u G) (a : E n) :
    IsWeakGradient (tr a u) (tr a G) := by
  rw [isWeakGradient_iff] at h ⊢
  intro i
  rw [comp_tr]
  have h1 := (h i).comp_add_right (V := ⊤) (h := a) (fun _ _ => by simp)
  exact (h1.congr_ae (ae_restrict_of_ae (Measure.coeFn_translateLp a _).symm)).congr_ae_deriv
    (ae_restrict_of_ae (Measure.coeFn_translateLp a _).symm)

/-- `P_t` commutes with translations. -/
theorem P_tr {t : ℝ} (ht : 0 < t) (a : E n) (f : L2 n) :
    (sys n).j (P n t (tr a f)) = tr a ((sys n).j (P n t f)) := by
  obtain ⟨w, hw1, hw2⟩ := exists_sys (isWeakGradient_tr (sys_isWeakGradient (P n t f)) a)
  rw [← hw1]
  congr 1
  refine FormSys.IsWeakSol.unique (sys n) (Coeff.one (L2V n)) ht
    ((sys n).isWeakSol_resV (Coeff.one (L2V n)) ht (tr a f)) fun v => ?_
  obtain ⟨v', h1, h2⟩ := exists_sys (isWeakGradient_tr (sys_isWeakGradient v) (-a))
  have := (sys n).isWeakSol_resV (Coeff.one (L2V n)) ht f v'
  rw [hw1, hw2, ← tr_neg a ((sys n).j v), ← tr_neg a ((sys n).D v), ← h1, ← h2]
  simp only [Coeff.one, ContinuousLinearMap.id_apply] at this ⊢
  rw [inner_tr, inner_tr, inner_tr]
  simpa [P, Coeff.one] using this

theorem isWeakGradient_unique_comp {u : L2 n} {G : L2V n} (h : IsWeakGradient u G) (i : Fin n)
    {g : L2 n} (hg : HasWeakLineDerivOn volume ⊤ u g (EuclideanSpace.single i (1 : ℝ))) :
    comp i G = g := by
  refine Lp.ext ?_
  simpa using ((isWeakGradient_iff.1 h i).ae_eq hg)

/-- 4c: `∂ᵢ P_t x = P_t ∂ᵢ x` for `x ∈ H¹`. -/
theorem _root_.Kato.comp_D_P {t : ℝ} (ht : 0 < t) (x : H1g n) (i : Fin n) :
    comp i ((sys n).D (P n t ((sys n).j x))) = (sys n).j (P n t (comp i ((sys n).D x))) := by
  refine isWeakGradient_unique_comp (sys_isWeakGradient _) i ?_
  exact (isWeakGradient_iff.1 (sys_isWeakGradient x) i).map_of_translateLp
    ((((sys n).j ∘L P n t).restrictScalars ℝ)) (fun a g => P_tr ht a g) (by simp) (by simp)

end Kato.R3
