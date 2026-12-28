module

public import Chord.RareJumpExponential

@[expose] public section

/-! Recover positive exponential moments from convergence of the
Laplace transforms and a bound at twice the requested argument. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Chord

private theorem integral_exp_truncation_tendsto {P : Measure ℝ} [IsProbabilityMeasure P]
    {Ps : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (Ps n)]
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hPs : ∀ n, ∀ᵐ x ∂Ps n, 0 ≤ x)
    (hL : ∀ k : ℕ, Tendsto (fun n => laplace (Ps n) k) atTop (𝓝 (laplace P k)))
    {s : ℝ} (hs : 0 < s) (j : ℕ) :
    Tendsto (fun n => ∫ x, min (Real.exp (s*x)) (Real.exp (s*j)) ∂Ps n) atTop
      (𝓝 (∫ x, min (Real.exp (s*x)) (Real.exp (s*j)) ∂P)) := by
  let q := Real.exp (-(j : ℝ))
  let g (y : ℝ) := (max q y)^(-s)
  have hq : 0 < q := Real.exp_pos _
  have hg : Continuous g := (continuous_const.max continuous_id).rpow_const
    (fun y => Or.inl (hq.trans_le (le_max_left q y)).ne')
  have hb (y : ℝ) : ‖g y‖ ≤ q^(-s) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hq.le.trans (le_max_left q y)) _)]
    exact Real.rpow_le_rpow_of_nonpos hq (le_max_left q y) (neg_nonpos.mpr hs.le)
  have he (x : ℝ) : g (Real.exp (-x)) = min (Real.exp (s*x)) (Real.exp (s*j)) := by
    dsimp only [g]
    rcases le_total x (j : ℝ) with h | h
    · rw [max_eq_right (Real.exp_le_exp.mpr (neg_le_neg h)),← Real.exp_mul,
        min_eq_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs.le)),neg_mul_neg,mul_comm x s]
    · rw [max_eq_left (Real.exp_le_exp.mpr (neg_le_neg h)),min_eq_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs.le))]
      rw [← Real.exp_mul,neg_mul_neg,mul_comm (j : ℝ) s]
  simpa only [he] using tendsto_integral_of_laplace_tendsto hP hPs hL hg ⟨_,fun y _ => hb y⟩

theorem exponential_of_laplace_tendsto {P : Measure ℝ} [IsProbabilityMeasure P]
    {Ps : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (Ps n)]
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hPs : ∀ n, ∀ᵐ x ∂Ps n, 0 ≤ x)
    (hL : ∀ k : ℕ, Tendsto (fun n => laplace (Ps n) k) atTop (𝓝 (laplace P k)))
    {s L B : ℝ} (hs : 0 < s)
    (h₁ : ∀ n, Integrable (fun x : ℝ => Real.exp (s*x)) (Ps n))
    (h₂ : ∀ n, Integrable (fun x : ℝ => Real.exp ((2*s)*x)) (Ps n))
    (hT : Tendsto (fun n => ∫ x, Real.exp (s*x) ∂Ps n) atTop (𝓝 L))
    (hB : ∀ᶠ n in atTop, (∫ x, Real.exp ((2*s)*x) ∂Ps n) ≤ B) :
    Integrable (fun x : ℝ => Real.exp (s*x)) P ∧ (∫ x, Real.exp (s*x) ∂P) = L := by
  let f (j : ℕ) (x : ℝ) := min (Real.exp (s*x)) (Real.exp (s*j))
  have hf (j : ℕ) : Continuous (f j) := by dsimp [f]; fun_prop
  have hf₀ (j : ℕ) (x : ℝ) : 0 ≤ f j x := le_min (Real.exp_pos _).le (Real.exp_pos _).le
  have hI (Q : Measure ℝ) [IsProbabilityMeasure Q] (j : ℕ) : Integrable (f j) Q :=
    (integrable_const _).mono_nonneg (hf j).aestronglyMeasurable
      (ae_of_all _ (hf₀ j)) (ae_of_all _ fun _ => min_le_right _ _)
  have hFT (j : ℕ) : Tendsto (fun n => ∫ x, f j x ∂Ps n) atTop (𝓝 (∫ x, f j x ∂P)) :=
    integral_exp_truncation_tendsto hP hPs hL hs j
  have hupper (j : ℕ) : (∫ x, f j x ∂P) ≤ L :=
    le_of_tendsto_of_tendsto (hFT j) hT (Eventually.of_forall fun n =>
      integral_mono (hI (Ps n) j) (h₁ n) fun _ => min_le_left _ _)
  have he (x : ℝ) : ∃ j : ℕ, f j x = Real.exp (s*x) := by
    obtain ⟨j,hj⟩ := exists_nat_ge x
    exact ⟨j,min_eq_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj hs.le))⟩
  have hmono (x : ℝ) : Monotone (fun j => f j x) := fun i j hij =>
    min_le_min_left _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hs.le))
  have hL₁ : HasFiniteIntegral (fun x : ℝ => Real.exp (s*x)) P := by
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hg (x : ℝ) : ENNReal.ofReal (Real.exp (s*x)) = ⨆ j : ℕ, ENNReal.ofReal (f j x) := by
      obtain ⟨j,hj⟩ := he x
      apply le_antisymm
      · rw [← hj]
        exact le_iSup (fun k : ℕ => ENNReal.ofReal (f k x)) j
      · exact iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    simp_rw [hg]
    rw [lintegral_iSup (fun j => (hf j).measurable.ennreal_ofReal)
      (fun _ _ hij x => ENNReal.ofReal_le_ofReal (hmono x hij))]
    have H (j : ℕ) : (∫⁻ x, ENNReal.ofReal (f j x) ∂P) ≤ ENNReal.ofReal L := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hI P j) (ae_of_all _ (hf₀ j))]
      exact ENNReal.ofReal_le_ofReal (hupper j)
    exact (iSup_le H).trans_lt ENNReal.ofReal_lt_top
  have hfull : Integrable (fun x : ℝ => Real.exp (s*x)) P := ⟨by fun_prop,hL₁⟩
  have hflt : ∀ᵐ x ∂P, Tendsto (fun j => f j x) atTop (𝓝 (Real.exp (s*x))) := by
    apply ae_of_all
    intro x
    obtain ⟨j,hj⟩ := he x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    exact (le_antisymm (show f n x ≤ Real.exp (s*x) from min_le_left _ _) (hj ▸ hmono x hn)).symm
  have hLP := integral_tendsto_of_tendsto_of_monotone (hI P) hfull (ae_of_all _ hmono) hflt
  have hlower (j : ℕ) : L ≤ (∫ x, f j x ∂P)+Real.exp (-s*j)*B := by
    apply le_of_tendsto_of_tendsto hT ((hFT j).add tendsto_const_nhds)
    filter_upwards [hB] with n hn
    have hh (x : ℝ) : Real.exp (s*x) ≤ f j x+Real.exp (-s*j)*Real.exp ((2*s)*x) := by
      rcases le_total x (j : ℝ) with h | h
      · rw [show f j x = Real.exp (s*x) from
          min_eq_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs.le))]
        exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      · have hfx := hf₀ j x
        rw [← Real.exp_add]
        have harg : s*x ≤ -s*j+(2*s)*x := by
          nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr h)]
        have hle := Real.exp_le_exp.mpr harg
        linarith only [hle,hfx]
    have hi := integral_mono (h₁ n) ((hI (Ps n) j).add ((h₂ n).const_mul _)) hh
    change (∫ x, Real.exp (s*x) ∂Ps n) ≤ ∫ x, f j x+Real.exp (-s*j)*Real.exp ((2*s)*x) ∂Ps n at hi
    rw [integral_add (hI (Ps n) j) ((h₂ n).const_mul _),integral_const_mul] at hi
    exact hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le) _)
  have hdecay : Tendsto (fun j : ℕ => Real.exp (-s*j)*B) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_iff_neg tendsto_natCast_atTop_atTop).mpr (neg_neg_of_pos hs))
    simpa only [Function.comp_apply,zero_mul] using h.mul_const B
  refine ⟨hfull,le_antisymm (le_of_tendsto_of_tendsto hLP tendsto_const_nhds (Eventually.of_forall hupper)) ?_⟩
  have ht := hLP.add hdecay
  rw [add_zero] at ht
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hlower)

end Chord
