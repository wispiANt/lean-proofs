module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Tactic
public import Joined.Recover.GridJumpMass

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Diffuse
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace Window.Recover

noncomputable def highMark {ι : Type*} (b : ι → ℝ) (c : ι) : ℝ :=
  if 1/2 ≤ b c then 1 else 0

private def clipMark (x : ℝ) : ℝ := max (-1) (min 1 x)

private theorem clipMark_eq {x : ℝ} (h : |x| ≤ 1) : clipMark x = x := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  rw [clipMark,min_eq_right hr,max_eq_right hl]

private theorem clipMark_bounds (x : ℝ) : -1 ≤ clipMark x ∧ clipMark x ≤ 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

private def markLoss : ℝ →ᵇ ℝ :=
  ⟨⟨fun x => (1-clipMark x)^2,by unfold clipMark; fun_prop⟩,
    ⟨8,fun x y => by
      change dist ((1-clipMark x)^2) ((1-clipMark y)^2) ≤ 8
      rw [Real.dist_eq,abs_le]
      obtain ⟨h₁,h₂⟩ := clipMark_bounds x
      obtain ⟨h₃,h₄⟩ := clipMark_bounds y
      have hx : (1-clipMark x)^2 ≤ 4 := by
        nlinarith only [mul_nonneg (show 0 ≤ 1-clipMark x by linarith only [h₂])
          (show 0 ≤ 1+clipMark x by linarith only [h₁])]
      have hy : (1-clipMark y)^2 ≤ 4 := by
        nlinarith only [mul_nonneg (show 0 ≤ 1-clipMark y by linarith only [h₄])
          (show 0 ≤ 1+clipMark y by linarith only [h₃])]
      constructor <;> linarith only [hx,hy,sq_nonneg (1-clipMark x),sq_nonneg (1-clipMark y)]⟩⟩

/-- Weak convergence to the single positive jump forces the grid to have
vanishing error under the high-mark indicator and the correct total rate. -/
theorem grid_marks_limit {ι : ℕ → Type*} [∀ i, Fintype (ι i)]
    (r : ∀ i, ι i → ℝ≥0) (b : ∀ i, ι i → ℝ) (v : ℕ → ℝ≥0)
    (hb : ∀ i c, |b i c| ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam)
    (κ : ℕ → FiniteMeasure ℝ) (hκ : ∀ i, (κ i : Measure ℝ) = poissonGridMeasure (r i) (b i) (v i))
    (κ₀ : FiniteMeasure ℝ) (hκ₀ : (κ₀ : Measure ℝ) = ENNReal.ofReal lam • Measure.dirac 1)
    (hT : Tendsto κ atTop (𝓝 κ₀)) :
    Tendsto (fun i => (v i : ℝ)+∑ c, (r i c : ℝ)*(b i c-highMark (b i) c)^2) atTop (𝓝 0) ∧
    Tendsto (fun i => ∑ c, (r i c : ℝ)*highMark (b i) c) atTop (𝓝 lam) := by
  classical
  let V (i : ℕ) := (v i : ℝ)+∑ c, (r i c : ℝ)*(b i c)^2
  let L (i : ℕ) := (v i : ℝ)+∑ c, (r i c : ℝ)*(b i c)^2*(1-b i c)^2
  let T (i : ℕ) := ∑ c, (r i c : ℝ)*highMark (b i) c
  let E (i : ℕ) := (v i : ℝ)+∑ c, (r i c : ℝ)*(b i c-highMark (b i) c)^2
  have hL (i : ℕ) : (∫ x, markLoss x ∂(κ i : Measure ℝ)) = L i := by
    rw [hκ,poissonGrid_integral _ _ _ _ markLoss.continuous.measurable]
    have h₁ : markLoss 0 = 1 := by norm_num [markLoss,clipMark]
    have h₂ (c : ι i) : markLoss (b i c) = (1-b i c)^2 :=
      by change (1-clipMark (b i c))^2 = _; rw [clipMark_eq (hb i c)]
    simp only [h₁,h₂,L,mul_one]
  have hL₀ : (∫ x, markLoss x ∂(κ₀ : Measure ℝ)) = 0 := by
    rw [hκ₀,integral_smul_measure,integral_dirac']
    · have h : markLoss 1 = 0 := by norm_num [markLoss,clipMark]
      simp only [h,smul_zero]
    · exact markLoss.continuous.stronglyMeasurable
  have hLT : Tendsto L atTop (𝓝 0) := by
    simpa only [hL,hL₀] using (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hT markLoss
  have hV : Tendsto V atTop (𝓝 lam) := by
    let one : ℝ →ᵇ ℝ := 1
    have h := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hT one
    have h₁ (i : ℕ) : (∫ x, one x ∂(κ i : Measure ℝ)) = V i := by
      rw [hκ,poissonGrid_integral _ _ _ _ one.continuous.measurable]
      simp [one,V]
    have h₂ : (∫ x, one x ∂(κ₀ : Measure ℝ)) = lam := by
      simp [hκ₀,one,integral_smul_measure,ENNReal.toReal_ofReal hlam]
    simpa only [h₁,h₂] using h
  have hEL (i : ℕ) : 0 ≤ E i ∧ E i ≤ 4*L i := by
    refine ⟨by unfold E; positivity,?_⟩
    have hh (c : ι i) : (r i c : ℝ)*(b i c-highMark (b i) c)^2 ≤
        4*((r i c : ℝ)*(b i c)^2*(1-b i c)^2) := by
      unfold highMark
      split_ifs with h
      · have he : (1/2 : ℝ)^2 ≤ (b i c)^2 := pow_le_pow_left₀ (by norm_num) h 2
        have hp := mul_le_mul_of_nonneg_right he
          (mul_nonneg (NNReal.coe_nonneg (r i c)) (sq_nonneg (1-b i c)))
        nlinarith only [hp]
      · have h' : (1/2 : ℝ) ≤ 1-b i c := by linarith only [lt_of_not_ge h]
        have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) h' 2
        have hp := mul_le_mul_of_nonneg_right he (mul_nonneg (NNReal.coe_nonneg (r i c)) (sq_nonneg (b i c)))
        nlinarith only [hp]
    have h := sum_le_sum (s := univ) fun c _ => hh c
    rw [← mul_sum] at h
    unfold E L
    linarith only [h,NNReal.coe_nonneg (v i)]
  have hET : Tendsto E atTop (𝓝 0) := squeeze_zero (fun i => (hEL i).1) (fun i => (hEL i).2)
    (by simpa only [mul_zero] using hLT.const_mul (4 : ℝ))
  refine ⟨hET,?_⟩
  have hTV (i : ℕ) : T i ≤ 4*V i := by
    have h (c : ι i) : (r i c : ℝ)*highMark (b i) c ≤ 4*((r i c : ℝ)*(b i c)^2) := by
      unfold highMark
      split_ifs with h
      · have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) h 2
        have hl := mul_le_mul_of_nonneg_left hh (NNReal.coe_nonneg (r i c))
        nlinarith only [hl]
      · rw [mul_zero]; positivity
    have he := sum_le_sum (s := univ) fun c _ => h c
    rw [← mul_sum] at he
    unfold T V
    linarith only [he,NNReal.coe_nonneg (v i)]
  let A (i : ℕ) := ∑ c, (r i c : ℝ)*highMark (b i) c*(1-b i c)
  have hA₀ (i : ℕ) : 0 ≤ A i := sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (by unfold highMark; split <;> norm_num))
      (sub_nonneg.mpr (abs_le.mp (hb i c)).2)
  have hA₂ (i : ℕ) : (A i)^2 ≤ T i*E i := by
    apply (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (f := fun c => (r i c : ℝ)*highMark (b i) c)
      (g := fun c => (r i c : ℝ)*(b i c-highMark (b i) c)^2)
      (r := fun c => (r i c : ℝ)*highMark (b i) c*(1-b i c))
      (fun c _ => mul_nonneg (NNReal.coe_nonneg _) (by unfold highMark; split <;> norm_num))
      (fun c _ => by positivity) (fun c _ => by unfold highMark; split_ifs <;> ring_nf <;> simp)).trans
    apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (NNReal.coe_nonneg (v i)))
    exact sum_nonneg fun c _ => mul_nonneg (NNReal.coe_nonneg _) (by unfold highMark; split <;> norm_num)
  have hAT : Tendsto A atTop (𝓝 0) := by
    have hU : Tendsto (fun i => Real.sqrt (4*V i*E i)) atTop (𝓝 0) := by
      simpa only [mul_zero,Real.sqrt_zero] using ((hV.const_mul (4 : ℝ)).mul hET).sqrt
    refine squeeze_zero hA₀ ?_ hU
    intro i
    have hE := (hEL i).1
    have hV₀ : 0 ≤ V i := by unfold V; positivity
    apply (Real.le_sqrt (hA₀ i) (by positivity)).mpr
    exact (hA₂ i).trans (mul_le_mul_of_nonneg_right (hTV i) hE)
  have hErr (i : ℕ) : |T i-V i| ≤ E i+2*A i := by
    have hBound (c : ι i) : |(r i c : ℝ)*highMark (b i) c-(r i c : ℝ)*(b i c)^2| ≤
        (r i c : ℝ)*(b i c-highMark (b i) c)^2+2*((r i c : ℝ)*highMark (b i) c*(1-b i c)) := by
      unfold highMark
      split_ifs with h
      · have h₀ : 0 ≤ b i c := (by norm_num : (0 : ℝ) ≤ 1/2).trans h
        have h₁ : b i c ≤ 1 := (abs_le.mp (hb i c)).2
        have h₂ := pow_le_pow_left₀ h₀ h₁ 2
        have hp : 0 ≤ (r i c : ℝ)*1-(r i c : ℝ)*(b i c)^2 := by
          nlinarith only [mul_le_mul_of_nonneg_left h₂ (NNReal.coe_nonneg (r i c))]
        rw [abs_of_nonneg hp]
        nlinarith only [mul_nonneg (NNReal.coe_nonneg (r i c)) (sq_nonneg (1-b i c))]
      · simp only [mul_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r i c : ℝ)*(b i c)^2),
          sub_zero,zero_mul,mul_zero,add_zero,le_refl]
    have hi := abs_sum_le_sum_abs (f := fun c : ι i =>
      (r i c : ℝ)*highMark (b i) c-(r i c : ℝ)*(b i c)^2) (s := univ)
    rw [sum_sub_distrib] at hi
    have hh := sum_le_sum (s := univ) fun c _ => hBound c
    rw [sum_add_distrib,← mul_sum] at hh
    unfold T V E
    rw [show (∑ c, (r i c : ℝ)*highMark (b i) c)-((v i : ℝ)+∑ c, (r i c : ℝ)*(b i c)^2) =
        ((∑ c, (r i c : ℝ)*highMark (b i) c)-(∑ c, (r i c : ℝ)*(b i c)^2))-(v i : ℝ) by ring]
    have hTri := abs_add_le
      ((∑ c, (r i c : ℝ)*highMark (b i) c)-(∑ c, (r i c : ℝ)*(b i c)^2)) (-(v i : ℝ))
    rw [← sub_eq_add_neg,abs_neg,abs_of_nonneg (NNReal.coe_nonneg (v i))] at hTri
    unfold A
    linarith only [hi,hh,hTri]
  have hd : Tendsto (fun i => T i-V i) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero (fun _ => abs_nonneg _) hErr (by simpa only [mul_zero,add_zero] using hET.add (hAT.const_mul (2 : ℝ))))
  have h := hV.add hd
  rw [add_zero] at h
  exact h.congr fun i => by ring

end Window.Recover
