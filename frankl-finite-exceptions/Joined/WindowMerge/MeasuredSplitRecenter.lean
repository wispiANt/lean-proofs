module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Joined.WindowMerge.MeasuredIndependentSplitPower

@[expose] public section

open MeasureTheory

namespace WindowMerge

noncomputable section

theorem measured_power_norm_recenter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Ω → ℝ) (hm : Measurable S)
    (p a b : ℝ) (hp : 1 ≤ p) :
    (∫ x, |S x-b|^p ∂μ)^(1/p) ≤ (∫ x, |S x-a|^p ∂μ)^(1/p)+|a-b| := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q, ENNReal.le_ofReal_iff_toReal_le] using hp
  have hq₀ : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  have hq' : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hreal : q.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hconst : MemLp (fun _ : Ω => a-b) q μ := memLp_const (a-b)
  have he : ((fun x => S x-a) + (fun _ => a-b)) = fun x => S x-b := by
    funext x
    change S x-a+(a-b) = S x-b
    ring
  have h := lpNorm_add_le' (f := fun x => S x-a) hconst hq
  rw [he, lpNorm_const' hq₀ hq', measureReal_def, measure_univ] at h
  have ha : AEStronglyMeasurable (fun x => S x-a) μ := (hm.sub measurable_const).aestronglyMeasurable
  have hb : AEStronglyMeasurable (fun x => S x-b) μ := (hm.sub measurable_const).aestronglyMeasurable
  rw [lpNorm_eq_integral_norm_rpow_toReal hq₀ hq' hb, lpNorm_eq_integral_norm_rpow_toReal hq₀ hq' ha] at h
  simpa only [hreal, ENNReal.toReal_one, Real.one_rpow, Real.norm_eq_abs, mul_one, one_div] using h

private theorem raw_merge_power_envelope (A B D L α k : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L) (hα : 0 ≤ α)
    (hk₀ : 0 < k) (hk₁ : k ≤ 1) :
    ((1+α)*(A+B)+24*D^(1/k)+L)^k ≤ (1+α)*(A^k+B^k)+24^k*D+L^k := by
  have hα' : (1+α)^k ≤ 1+α :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+α) hk₁).trans_eq (Real.rpow_one _)
  have hAB : 0 ≤ (1+α)*(A+B) := by positivity
  have h24D : 0 ≤ 24*D^(1/k) := by positivity
  refine (Real.rpow_add_le_add_rpow (add_nonneg hAB h24D) hL hk₀.le hk₁).trans ?_
  refine (add_le_add (Real.rpow_add_le_add_rpow hAB h24D hk₀.le hk₁) le_rfl).trans ?_
  rw [Real.mul_rpow (by positivity : 0 ≤ 1+α) (add_nonneg hA hB),
    Real.mul_rpow (by norm_num : 0 ≤ (24:ℝ)) (Real.rpow_nonneg hD _),
    ← Real.rpow_mul hD, show (1/k)*k = 1 by field_simp, Real.rpow_one]
  gcongr
  exact Real.rpow_add_le_add_rpow hA hB hk₀.le hk₁

/-- Convert the raw continuous split comparison into the centered squared
h-norm estimate, retaining the additive exceptional mean error. -/
theorem measured_split_power_with_exception {Ω Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω) (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (S : Ω → ℝ) (X : Ω₁ → ℝ) (Y : Ω₂ → ℝ)
    (hS : Measurable S) (hX : Measurable X) (hY : Measurable Y)
    (B C p m α η L e : ℝ) (hp : 2 ≤ p) (hp₃ : p ≤ 3) (hα : 0 ≤ α) (hη : 0 ≤ η) (hL : 0 ≤ L)
    (he : 0 ≤ e) (hB : ∀ x, |X x| ≤ B) (hC : ∀ x, |Y x| ≤ C) :
    let A₁ := ∫ x, |X x|^p ∂ν₁
    let A₂ := ∫ y, |Y y|^p ∂ν₂
    let H := A₁^(2/p)+A₂^(2/p)
    let V := (∫ x, (X x)^2 ∂ν₁)+(∫ y, (Y y)^2 ∂ν₂)
    let M := ∫ z, S z ∂μ
    (∫ z, |S z-m|^p ∂μ) ≤ (∫ w, |X w.1+Y w.2|^p ∂ν₁.prod ν₂)+α*(A₁+A₂)+L →
    |M-m| ≤ η*Real.sqrt H+e →
    (∫ z, |S z-M|^p ∂μ)^(2/p) ≤
      (1+e)*((1+η)*(1+α+η)*H+(1+η)*24^(2/p)*V+(1+η)*L^(2/p))+e+e^2 := by
  intro A₁ A₂ H V M hraw hmean
  let k := 2/p
  let R := ∫ z, |S z-m|^p ∂μ
  let N := R^(1/p)
  let T := (∫ z, |S z-M|^p ∂μ)^(1/p)
  have hp₀ : 0 < p := by linarith
  have hk₀ : 0 < k := by positivity
  have hk₁ : k ≤ 1 := (div_le_one hp₀).2 hp
  have hA₁ : 0 ≤ A₁ := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hA₂ : 0 ≤ A₂ := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hV : 0 ≤ V := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)
  have hH : 0 ≤ H := by dsimp only [H, A₁, A₂]; positivity
  have hR : 0 ≤ R := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hT : 0 ≤ T := Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x^(1/p))^2 = x^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    dsimp only [k]
    push_cast
    ring
  have hraw' : R ≤ (1+α)*(A₁+A₂)+24*V^(1/k)+L := by
    have h := measured_independent_split_power ν₁ ν₂ X Y hX hY B C p hB hC hp hp₃
    have he : 1/k = p/2 := by dsimp only [k]; field_simp
    rw [he]
    dsimp only [R, A₁, A₂, V] at *
    linarith only [hraw, h]
  have hN : N^2 ≤ (1+α)*H+24^k*V+L^k := by
    rw [show N^2 = R^k from hpow R hR]
    exact (Real.rpow_le_rpow hR hraw' hk₀.le).trans
      (raw_merge_power_envelope A₁ A₂ V L α k hA₁ hA₂ hV hL hα hk₀ hk₁)
  have hTN : T ≤ N+(η*Real.sqrt H+e) := by
    have h := measured_power_norm_recenter (μ := μ) S hS p m M (by linarith)
    rw [abs_sub_comm] at h
    exact h.trans (add_le_add (le_refl N) hmean)
  have hy : 2*N*(η*Real.sqrt H) ≤ η*N^2+η*H := by
    have hs := mul_nonneg hη (sq_nonneg (N-Real.sqrt H))
    have hR : η*(Real.sqrt H)^2 = η*H := congrArg (η * ·) (Real.sq_sqrt hH)
    nlinarith only [hs, hR]
  let D := N+η*Real.sqrt H
  have hD : D^2 ≤ (1+η)*N^2+(η+η^2)*H := by
    have hR : η^2*(Real.sqrt H)^2 = η^2*H := congrArg (η^2 * ·) (Real.sq_sqrt hH)
    dsimp only [D]
    nlinarith only [hy, hR]
  have hT' : T^2 ≤ (1+e)*D^2+e+e^2 := by
    rw [← add_assoc] at hTN
    have ht : T^2 ≤ (D+e)^2 := pow_le_pow_left₀ hT hTN 2
    nlinarith only [ht, mul_nonneg he (sq_nonneg (D-1))]
  rw [← hpow _ (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  refine hT'.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 1+e)) le_rfl) le_rfl)
  refine hD.trans ((add_le_add (mul_le_mul_of_nonneg_left hN (add_nonneg zero_le_one hη)) le_rfl).trans_eq ?_)
  dsimp only [k]
  ring

/-- Convert the raw continuous split comparison into the centered squared
h-norm estimate, using only the two kernel error budgets. -/
theorem measured_centered_split_power {Ω Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω) (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (S : Ω → ℝ) (X : Ω₁ → ℝ) (Y : Ω₂ → ℝ)
    (hS : Measurable S) (hX : Measurable X) (hY : Measurable Y)
    (B C p m α η L : ℝ) (hp : 2 ≤ p) (hp₃ : p ≤ 3) (hα : 0 ≤ α) (hη : 0 ≤ η) (hL : 0 ≤ L)
    (hB : ∀ x, |X x| ≤ B) (hC : ∀ x, |Y x| ≤ C) :
    let A₁ := ∫ x, |X x|^p ∂ν₁
    let A₂ := ∫ y, |Y y|^p ∂ν₂
    let H := A₁^(2/p)+A₂^(2/p)
    let V := (∫ x, (X x)^2 ∂ν₁)+(∫ y, (Y y)^2 ∂ν₂)
    let M := ∫ z, S z ∂μ
    (∫ z, |S z-m|^p ∂μ) ≤ (∫ w, |X w.1+Y w.2|^p ∂ν₁.prod ν₂)+α*(A₁+A₂)+L →
    |M-m| ≤ η*Real.sqrt H →
    (∫ z, |S z-M|^p ∂μ)^(2/p) ≤
      (1+η)*(1+α+η)*H+(1+η)*24^(2/p)*V+(1+η)*L^(2/p) := by
  intro A₁ A₂ H V M hraw hmean
  simpa only [add_zero, zero_pow (by decide : (2:ℕ) ≠ 0), one_mul] using
    measured_split_power_with_exception μ ν₁ ν₂ S X Y hS hX hY B C p m α η L 0 hp hp₃
      hα hη hL le_rfl hB hC hraw (by simpa only [add_zero] using hmean)

end
end WindowMerge
