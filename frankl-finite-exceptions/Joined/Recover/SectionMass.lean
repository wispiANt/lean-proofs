module

public import Joined.Recover.SectionMeasurable

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Diffuse
open scoped ENNReal

namespace Window.Recover

def typedEvent {T V : Type*} (E : T → Set V) : Set (T × V) :=
  {x | x.2 ∈ E x.1}

theorem typedEvent_iUnion {T V : Type*} (E : T → Set V) :
    typedEvent E = ⋃ τ, ({τ} : Set T) ×ˢ E τ := by
  ext x
  simp [typedEvent]

theorem typedEvent_measurable {T V : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSpace V]
    [MeasurableSingletonClass T] {E : T → Set V} (hE : ∀ τ, MeasurableSet (E τ)) :
    MeasurableSet (typedEvent E) := by
  rw [typedEvent_iUnion]
  exact MeasurableSet.iUnion fun τ => (measurableSet_singleton τ).prod (hE τ)

theorem typedEvent_prod_mass {T V : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSpace V]
    [MeasurableSingletonClass T] (μ : Measure T) (γ : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    {E : T → Set V} (hE : ∀ τ, MeasurableSet (E τ)) :
    (μ.prod γ).real (typedEvent E) = ∑ τ, μ.real {τ}*γ.real (E τ) := by
  classical
  rw [typedEvent_iUnion]
  have h : (⋃ τ, ({τ} : Set T) ×ˢ E τ) = ⋃ τ ∈ (univ : Finset T), ({τ} : Set T) ×ˢ E τ := by simp
  rw [h,measureReal_biUnion_finset]
  · simp only [Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
  · intro τ _ υ _ hne
    change Disjoint (({τ} : Set T) ×ˢ E τ) (({υ} : Set T) ×ˢ E υ)
    rw [Set.disjoint_left]
    rintro ⟨x,y⟩ ⟨hx,_⟩ ⟨hx',_⟩
    exact hne ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hx'))
  · exact fun τ _ => (measurableSet_singleton τ).prod (hE τ)

theorem section_mass_change_type {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (ν : Measure (EndType (σ.B i))) (E : EndType (σ.B i) → Set (Vec (σ.middle i))) :
    σ.mass i E ≤ (∑ τ, ν.real {τ}*(stdGaussian (Vec (σ.middle i))).real (E τ)) +
      ∑ τ, |(endTypeLaw (s.params i) (σ.B i)).real {τ}-ν.real {τ}| := by
  unfold SectionSpec.mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro τ _
  let p := (endTypeLaw (s.params i) (σ.B i)).real {τ}
  let q := ν.real {τ}
  let z := (stdGaussian (Vec (σ.middle i))).real (E τ)
  have hz₀ : 0 ≤ z := measureReal_nonneg
  have hz₁ : z ≤ 1 := measureReal_le_one
  change p*z ≤ q*z+|p-q|
  have hpq := mul_le_mul_of_nonneg_right (le_abs_self (p-q)) hz₀
  have he := mul_le_of_le_one_right (abs_nonneg (p-q)) hz₁
  linarith only [hpq,he]

end Window.Recover
