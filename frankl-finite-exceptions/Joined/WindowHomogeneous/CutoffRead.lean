module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Joined.WindowHomogeneous.PathTranslate

@[expose] public section

/-! The cutoff `T` of a row test together with the count `L` and the row `U₀` at time `0`,
on any probability space. Only the joint law of `(L,U₀)` with each event `T ≥ s` is used:
it is the one of the path, on which `T ≥ s` means that the test passes at time `s`. -/

namespace WindowHomogeneous

open Finset WindowMerge MeasureTheory
open scoped BigOperators

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {R : ℝ} {f : Finset (Fin N) → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {L : Ω → ℕ} {U₀ : Ω → Finset (Fin N)} {T : Ω → ℝ}

/-- `T` is the cutoff of the test `f`, clipped to `[-R,R]`; `L`, `U₀` are the count and the
row at time `0`. -/
structure CutoffRead (d m : ℕ) (v : Fin N → ℝ) (R : ℝ) (f : Finset (Fin N) → ℝ)
    (μ : Measure Ω) (L : Ω → ℕ) (U₀ : Ω → Finset (Fin N)) (T : Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  data : ∀ H : ℕ → Finset (Fin N) → ℝ, Measurable fun ω => H (L ω) (U₀ ω)
  meas : Measurable T
  clip : ∀ ω, |T ω| ≤ R
  start : ∀ H : ℕ → Finset (Fin N) → ℝ, ∫ ω, H (L ω) (U₀ ω) ∂μ =
    ∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n*
      arrMean fun p : RowPos d m ≃ Fin N => H n (referencePool p)
  law : ∀ᵐ s : ℝ, s ∈ Set.Ioc (-R) R → ∀ H : ℕ → Finset (Fin N) → ℝ,
    ∫ ω, (if s ≤ T ω then H (L ω) (U₀ ω) else 0) ∂μ =
      pathMean d m v s fun n p p' => H n (referencePool p)*f (referencePool p')
  count : ∀ ω, L ω ≤ d

theorem CutoffRead.bdd (h : CutoffRead d m v R f μ L U₀ T) (H : ℕ → Finset (Fin N) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, |H (L ω) (U₀ ω)| ≤ C := by
  refine ⟨∑ n ∈ range (d+1), ∑ U : Finset (Fin N), |H n U|,by positivity,fun ω => ?_⟩
  refine le_trans ?_ (single_le_sum (f := fun n => ∑ U : Finset (Fin N), |H n U|)
    (fun n _ => sum_nonneg fun U _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le (h.count ω))))
  exact single_le_sum (f := fun U => |H (L ω) U|) (fun U _ => abs_nonneg _) (mem_univ _)

/-- `E[H(L,U₀)Ψ(T)] = Ψ(-R)E H+∫ψ(s)E[H(L,U₀)f(U_s)]ds` for `Ψ' = ψ`. -/
theorem CutoffRead.moment (h : CutoffRead d m v R f μ L U₀ T) (H : ℕ → Finset (Fin N) → ℝ)
    {Ψ ψ : ℝ → ℝ} (hΨ : ∀ s, HasDerivAt Ψ (ψ s) s) (hψ : Continuous ψ) :
    ∫ ω, H (L ω) (U₀ ω)*Ψ (T ω) ∂μ = Ψ (-R)*(∫ ω, H (L ω) (U₀ ω) ∂μ)+
      ∫ s in (-R)..R, ψ s*pathMean d m v s fun n p p' =>
        H n (referencePool p)*f (referencePool p') := by
  have := h.prob
  obtain ⟨C,hC₀,hC⟩ := h.bdd H
  obtain ⟨ω₀⟩ : Nonempty Ω := μ.nonempty_of_neZero
  have hR : 0 ≤ R := (abs_nonneg _).trans (h.clip ω₀)
  have hR₂ : -R ≤ R := by linarith
  let g := fun (z : Ω × ℝ) => if z.2 ≤ T z.1 then H (L z.1) (U₀ z.1)*ψ z.2 else 0
  have hg : Measurable g := Measurable.ite (measurableSet_le measurable_snd (h.meas.comp measurable_fst))
    (((h.data H).comp measurable_fst).mul (hψ.measurable.comp measurable_snd)) measurable_const
  obtain ⟨B,hB⟩ : ∃ B, ∀ s ∈ Set.Icc (-R) R, ‖ψ s‖ ≤ B :=
    isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  have hgb (ω : Ω) (s : ℝ) (hs : s ∈ Set.Ioc (-R) R) : ‖g (ω,s)‖ ≤ C*|B| := by
    change |if s ≤ T ω then H (L ω) (U₀ ω)*ψ s else 0| ≤ _
    have hsI : s ∈ Set.Icc (-R) R := Set.mem_Icc.mpr (And.intro (Set.mem_Ioc.mp hs).1.le hs.2)
    have hB₁ : |ψ s| ≤ |B| := (hB s hsI).trans (le_abs_self B)
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul (hC ω) hB₁ (abs_nonneg _) hC₀
    · rw [abs_zero]; positivity
  have hi : Integrable g (μ.prod (volume.restrict (Set.Ioc (-R) R))) := by
    refine Integrable.of_bound hg.aestronglyMeasurable (C*|B|) ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hg.norm measurable_const)]
    exact .of_forall fun ω => (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall (hgb ω))
  have h₁ (ω : Ω) : H (L ω) (U₀ ω)*Ψ (T ω) = Ψ (-R)*H (L ω) (U₀ ω)+
      ∫ s in Set.Ioc (-R) R, g (ω,s) := by
    have hT := abs_le.mp (h.clip ω)
    have e₁ : ∫ s in Set.Ioc (-R) R, g (ω,s) = ∫ s in (-R)..(T ω), H (L ω) (U₀ ω)*ψ s := by
      rw [intervalIntegral.integral_of_le hT.1,← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      congr 1; funext s
      by_cases hs : s ∈ Set.Ioc (-R) (T ω)
      · rw [Set.indicator_of_mem hs,Set.indicator_of_mem (show s ∈ Set.Ioc (-R) R from ⟨hs.1,hs.2.trans hT.2⟩)]
        exact ite_eq_left hs.2
      · rw [Set.indicator_of_notMem hs]
        by_cases hs' : s ∈ Set.Ioc (-R) R
        · rw [Set.indicator_of_mem hs']
          exact ite_eq_right fun h₂ => hs ⟨hs'.1,h₂⟩
        · exact Set.indicator_of_notMem hs' _
    rw [e₁,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hΨ s) (hψ.intervalIntegrable _ _)]
    ring
  have h₂ : Integrable (fun ω => H (L ω) (U₀ ω)) μ :=
    Integrable.of_bound (h.data H).aestronglyMeasurable C (.of_forall hC)
  simp only [h₁]
  rw [integral_add (h₂.const_mul _) hi.integral_prod_left,integral_const_mul,
    integral_integral_swap hi,intervalIntegral.integral_of_le hR₂]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [h.law] with s hs hs'
  rw [← hs hs' H,← integral_const_mul]
  congr 1; funext ω
  change (if s ≤ T ω then _ else _) = _
  split_ifs <;> ring

end WindowHomogeneous
