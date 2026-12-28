module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Joined.WindowPair.TrialGain

@[expose] public section

/-! Step (1) of 17.2: marks of two kinds that exclude each other have small maximal
correlation, and this tensorizes. -/

namespace WindowPair

open MeasureTheory Set

section Var
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The variance, as `Ef²-(Ef)²`. -/
noncomputable def var2 (μ : Measure Ω) (f : Ω → ℝ) : ℝ := (∫ x, f x^2 ∂μ)-(∫ x, f x ∂μ)^2

theorem integrable_of_abs_le {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

theorem abs_mul_le_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem abs_sq_le {a A : ℝ} (ha : |a| ≤ A) : |a^2| ≤ A*A := by
  rw [pow_two]; exact abs_mul_le_mul ha ha

theorem var2_nonneg {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) : 0 ≤ var2 μ f := by
  have h := abs_integral_mul_le (P := μ) (MemLp.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall hB)) (memLp_const (1:ℝ))
  simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] at h
  have h₁ := (Real.le_sqrt (abs_nonneg _) (integral_nonneg fun x => sq_nonneg _)).mp h
  rw [sq_abs] at h₁
  unfold var2; linarith

theorem var2_le {μ : Measure Ω} (f : Ω → ℝ) : var2 μ f ≤ ∫ x, f x^2 ∂μ := by
  unfold var2; linarith [sq_nonneg (∫ x, f x ∂μ)]

theorem integral_sub_const {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (c : ℝ) : (∫ x, (f x-c) ∂μ) = (∫ x, f x ∂μ)-c := by
  rw [integral_sub hf (integrable_const c)]; simp

theorem var2_sub_const {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) (c : ℝ) : var2 μ (fun x => f x-c) = var2 μ f := by
  have i₁ : Integrable f μ := integrable_of_abs_le hf hB
  have i₂ : Integrable (fun x => f x^2) μ := integrable_of_abs_le (hf.pow_const 2)
    fun x => abs_sq_le (hB x)
  unfold var2
  rw [integral_sub_const i₁]
  have : (fun x => (f x-c)^2) = fun x => (f x^2-2*c*f x)-(-c^2) := by funext x; ring
  have i₃ : Integrable (fun x => 2*c*f x) μ := i₁.const_mul _
  have i₄ : Integrable (fun x => f x^2-2*c*f x) μ := i₂.sub i₃
  rw [this,integral_sub_const i₄,integral_sub i₂ (i₁.const_mul (2*c)),
    integral_const_mul]
  ring
end Var

/-- The maximal correlation of `π₁` and `π₂` is at most `ρ`. -/
def CorrLe {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (π₁ : Ω → X) (π₂ : Ω → Y) (ρ : ℝ) : Prop :=
  ∀ (f : X → ℝ) (g : Y → ℝ) (B : ℝ), Measurable f → Measurable g → (∀ x, |f x| ≤ B) →
    (∀ y, |g y| ≤ B) → |(∫ ω, f (π₁ ω)*g (π₂ ω) ∂μ)-(∫ ω, f (π₁ ω) ∂μ)*∫ ω, g (π₂ ω) ∂μ| ≤
      ρ*(Real.sqrt (var2 μ (f ∘ π₁))*Real.sqrt (var2 μ (g ∘ π₂)))

section One
variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {π₁ : Ω → X} {π₂ : Ω → Y}

private theorem rare_mean (h₁ : Measurable π₁) {x₀ : X} {p : ℝ} (hp : p ≤ 1/2)
    (hr : ∀ E : Set Ω, MeasurableSet E → (∀ ω, π₁ ω = x₀ → ω ∉ E) → μ.real E ≤ p)
    {f : X → ℝ} {B : ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    |∫ ω, (f (π₁ ω)-f x₀) ∂μ| ≤ Real.sqrt (2*p)*Real.sqrt (var2 μ (f ∘ π₁)) := by
  have hp₀ : 0 ≤ p := by simpa using hr ∅ MeasurableSet.empty (by simp)
  let u (ω : Ω) := f (π₁ ω)-f x₀
  have hu : Measurable u := (hf.comp h₁).sub_const _
  have huB (ω) : |u ω| ≤ B+B := (abs_sub _ _).trans (add_le_add (hB _) (hB _))
  let E := {ω | u ω ≠ 0}
  have hE : MeasurableSet E := hu (measurableSet_singleton 0).compl
  have hEp : μ.real E ≤ p := hr E hE fun ω h hh => hh (by simp only [u,h,sub_self])
  let j := E.indicator (fun _ => (1:ℝ))
  have hj : Measurable j := measurable_const.indicator hE
  have hj₁ (ω) : |j ω| ≤ 1 := by
    simp only [j,indicator]; split_ifs <;> simp
  have hju (ω) : u ω = u ω*j ω := by
    simp only [j,indicator]; split_ifs with h
    · simp
    · have : u ω = 0 := by simpa [E] using h
      simp [this]
  have h := abs_integral_mul_le (P := μ)
    (MemLp.of_bound hu.aestronglyMeasurable _ (Filter.Eventually.of_forall huB))
    (MemLp.of_bound hj.aestronglyMeasurable _ (Filter.Eventually.of_forall hj₁))
  simp only [← hju] at h
  have hj₂ : (∫ ω, j ω^2 ∂μ) = μ.real E := by
    have : (fun ω => j ω^2) = j := by
      funext ω; simp only [j,indicator]; split_ifs <;> simp
    rw [this]; simp only [j]; rw [integral_indicator hE]; simp
  rw [hj₂] at h
  have hs : 0 ≤ ∫ ω, u ω^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h₂ : (∫ ω, u ω ∂μ)^2 ≤ p*∫ ω, u ω^2 ∂μ := by
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hs,Real.sq_sqrt measureReal_nonneg] at h₃
    exact h₃.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hEp hs)
  have hv : var2 μ u = var2 μ (f ∘ π₁) := var2_sub_const (hf.comp h₁) (fun ω => hB _) _
  rw [← Real.sqrt_mul (by positivity),← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [← hv]
  change (∫ ω, u ω ∂μ)^2 ≤ _
  unfold var2
  nlinarith

/-- One pair of exclusive rare marks. -/
theorem exclusive_corr (h₁ : Measurable π₁) (h₂ : Measurable π₂) {x₀ : X} {y₀ : Y} {p : ℝ}
    (hp : p ≤ 1/2) (hex : ∀ᵐ ω ∂μ, π₁ ω = x₀ ∨ π₂ ω = y₀)
    (hr₁ : ∀ E : Set Ω, MeasurableSet E → (∀ ω, π₁ ω = x₀ → ω ∉ E) → μ.real E ≤ p)
    (hr₂ : ∀ E : Set Ω, MeasurableSet E → (∀ ω, π₂ ω = y₀ → ω ∉ E) → μ.real E ≤ p) :
    CorrLe μ π₁ π₂ (2*p) := by
  intro f g B hf hg hfB hgB
  have hp₀ : 0 ≤ p := by simpa using hr₁ ∅ MeasurableSet.empty (by simp)
  have a₁ := rare_mean h₁ hp hr₁ hf hfB
  have a₂ := rare_mean h₂ hp hr₂ hg hgB
  have i₁ : Integrable (fun ω => f (π₁ ω)) μ := integrable_of_abs_le (hf.comp h₁) fun ω => hfB _
  have i₂ : Integrable (fun ω => g (π₂ ω)) μ := integrable_of_abs_le (hg.comp h₂) fun ω => hgB _
  have i₃ : Integrable (fun ω => f (π₁ ω)*g (π₂ ω)) μ :=
    integrable_of_abs_le ((hf.comp h₁).mul (hg.comp h₂)) fun ω => abs_mul_le_mul (hfB _) (hgB _)
  rw [integral_sub_const i₁] at a₁
  rw [integral_sub_const i₂] at a₂
  have h₀ : (∫ ω, (f (π₁ ω)*g (π₂ ω)-f (π₁ ω)*g y₀-f x₀*g (π₂ ω)-(-(f x₀*g y₀))) ∂μ) = 0 := by
    rw [← integral_zero Ω ℝ (μ := μ)]
    refine integral_congr_ae (hex.mono fun ω h => ?_)
    rcases h with h|h <;> simp only [h] <;> ring
  have j₁ : Integrable (fun ω => f (π₁ ω)*g y₀) μ := i₁.mul_const _
  have j₂ : Integrable (fun ω => f x₀*g (π₂ ω)) μ := i₂.const_mul _
  have j₃ : Integrable (fun ω => f (π₁ ω)*g (π₂ ω)-f (π₁ ω)*g y₀) μ := i₃.sub j₁
  have j₄ : Integrable (fun ω => f (π₁ ω)*g (π₂ ω)-f (π₁ ω)*g y₀-f x₀*g (π₂ ω)) μ := j₃.sub j₂
  rw [integral_sub_const j₄,integral_sub j₃ j₂,integral_sub i₃ j₁,
    integral_mul_const,integral_const_mul] at h₀
  have h₄ : (∫ ω, f (π₁ ω)*g (π₂ ω) ∂μ)-(∫ ω, f (π₁ ω) ∂μ)*∫ ω, g (π₂ ω) ∂μ =
      -(((∫ ω, f (π₁ ω) ∂μ)-f x₀)*((∫ ω, g (π₂ ω) ∂μ)-g y₀)) := by linarith
  rw [h₄,abs_neg]
  refine (abs_mul_le_mul a₁ a₂).trans_eq ?_
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity : 0 ≤ 2*p)]
end One

theorem CorrLe.bound {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure Ω} {π₁ : Ω → X} {π₂ : Ω → Y} {ρ : ℝ}
    (h : CorrLe μ π₁ π₂ ρ) (hρ : 0 ≤ ρ) {f : X → ℝ} {g : Y → ℝ} {B : ℝ} (hf : Measurable f)
    (hg : Measurable g) (hfB : ∀ x, |f x| ≤ B) (hgB : ∀ y, |g y| ≤ B) :
    |(∫ ω, f (π₁ ω)*g (π₂ ω) ∂μ)-(∫ ω, f (π₁ ω) ∂μ)*∫ ω, g (π₂ ω) ∂μ| ≤
      ρ*(Real.sqrt (∫ ω, f (π₁ ω)^2 ∂μ)*Real.sqrt (∫ ω, g (π₂ ω)^2 ∂μ)) :=
  (h f g B hf hg hfB hgB).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (Real.sqrt_le_sqrt (var2_le _)) (Real.sqrt_le_sqrt (var2_le _))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hρ)

end WindowPair
