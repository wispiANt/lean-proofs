module

public import Joined.GainNodes.Observe
public import Joined.WindowPair.RowRead

@[expose] public section

/-! Two finite coins over tests with mean `f` give the same split sum as two uniform variables. -/

open MeasureTheory Finset WindowMerge WindowPair Filter
open scoped BigOperators ENNReal Topology

namespace GainNodes
noncomputable section
attribute [local instance] finsetMeasurable

open Classical in
theorem split_sum {N : ℕ} {R z : ℝ} {f : Finset (Fin N) → ℝ} {C₁ C₂ : Type*} [Fintype C₁]
    [Fintype C₂] {α₁ : C₁ → ℝ} {α₂ : C₂ → ℝ} (h₀ : ∀ q, 0 ≤ α₁ q) (h₁ : ∑ q, α₁ q = 1)
    (h₂ : ∑ q, α₂ q = 1) (hR : 0 ≤ R) (h : ∀ U, 0 ≤ f U ∧ f U ≤ 1) {X Y : Path N}
    (hX : LeftCont X) (hY : LeftCont Y)
    (hm : ∀ s ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc (-R) R, s ≤ t → f (X t) ≤ f (X s))
    {T : C₁ → ℝ} (hT : ∀ q, T q ∈ Set.Icc (-R) R) {Q : ℝ → C₂ → ℝ}
    (hQ : ∀ t q, Q t q ∈ Set.Icc (-R) R) {F₁ : C₁ → Finset (Fin N) → Prop}
    {F₂ : C₂ → Finset (Fin N) → Prop}
    (r₁ : ∀ q, ∀ s ∈ Set.Ioc (-R) R, s ≤ T q ↔ F₁ q (X s))
    (r₂ : ∀ q t, z-t ∈ Set.Ioc (-R) R → (z-t ≤ Q t q ↔ F₂ q (Y t)))
    (m₁ : ∀ s, ∑ q, α₁ q*(if F₁ q (X s) then 1 else 0) = f (X s))
    (m₂ : ∀ s, ∑ q, α₂ q*(if F₂ q (Y s) then 1 else 0) = f (Y s)) :
    ∑ q : C₁ × C₂, α₁ q.1*α₂ q.2*(if z ≤ T q.1+Q (T q.1) q.2 then 1 else 0) =
      ∫ θ, splitRead R z f Y (cutoff R f θ X) ∂coinLaw := by
  have hb : Measurable (splitRead R z f Y) :=
    (splitRead_measurable (Ω := Unit) (Y := fun _ => Y) (fun _ => measurable_const)
      (fun _ => hY) f).comp (measurable_const.prodMk measurable_id : Measurable fun t : ℝ => ((),t))
  rw [← coin_read h₀ h₁ hR h hX T hT (fun q s => F₁ q (X s)) r₁ (fun s _ => m₁ s)
    (fun θ s hs => le_cut_iff hX hm hs) hb,Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  simp only [mul_assoc,← mul_sum]
  congr 1
  unfold splitRead
  by_cases k₁ : z+R ≤ T q
  · rw [ite_eq_left k₁]
    refine Eq.trans (sum_congr rfl fun p _ => ?_) h₂
    rw [ite_eq_left (show z ≤ T q+Q (T q) p by linarith [(hQ (T q) p).1]),mul_one]
  rw [ite_eq_right k₁]
  by_cases k₂ : z-R ≤ T q
  · rw [ite_eq_left k₂,← m₂]
    refine sum_congr rfl fun p _ => ?_
    have := r₂ p (T q) ⟨by linarith,by linarith⟩
    have k₃ : z ≤ T q+Q (T q) p ↔ F₂ p (Y (T q)) := by
      rw [← this]; constructor <;> intro h <;> linarith
    simp only [k₃]
  · rw [ite_eq_right k₂]
    refine sum_eq_zero fun p _ => ?_
    rw [ite_eq_right (show ¬z ≤ T q+Q (T q) p by linarith [(hQ (T q) p).2]),mul_zero]

end
end GainNodes
