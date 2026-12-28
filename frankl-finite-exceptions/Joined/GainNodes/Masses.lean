module

public import Joined.GainNodes.FineGain

@[expose] public section

/-! The gain at `z` and the masses of the pools in a second experiment with nearly the same law. -/

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Topology BigOperators

namespace GainNodes
noncomputable section

variable {Ω Ω' U Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace U]
  [Fintype Λ] [DecidableEq Λ]

theorem real_split {P : Measure Ω} [IsFiniteMeasure P] {A : Set Ω} {W : Ω → Λ}
    (hA : MeasurableSet A) (hW : ∀ l, MeasurableSet {x | W x = l}) (E : Finset Λ) :
    P.real {x | x ∈ A ∧ W x ∈ E} = ∑ l ∈ E, P.real {x | x ∈ A ∧ W x = l} := by
  rw [← measureReal_biUnion_finset]
  · congr 1; ext x; simp
  · intro l _ m _ hlm
    exact Set.disjoint_left.mpr fun x hx hy => hlm (hx.2.symm.trans hy.2)
  · exact fun l _ => hA.inter (hW l)

/-- A bound for signed sums from a bound for all events. -/
theorem signed_sum {a b c : Λ → ℝ} {D : ℝ} (hc : ∀ l, |c l| ≤ 1)
    (h : ∀ E : Finset Λ, |(∑ l ∈ E, a l)-∑ l ∈ E, b l| ≤ D) :
    ∑ l, c l*a l ≤ (∑ l, c l*b l)+2*D := by
  have h₁ := (abs_le.mp (h (univ.filter fun l => b l ≤ a l))).2
  have h₂ := (abs_le.mp (h (univ.filter fun l => ¬b l ≤ a l))).1
  rw [← sum_sub_distrib] at h₁ h₂
  have h₃ : ∑ l, c l*(a l-b l) ≤ ∑ l, |a l-b l| := sum_le_sum fun l _ =>
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hc l))
  have h₄ : ∑ l, |a l-b l| = (∑ l ∈ univ.filter (fun l => b l ≤ a l), (a l-b l))-
      ∑ l ∈ univ.filter (fun l => ¬b l ≤ a l), (a l-b l) := by
    rw [← sum_filter_add_sum_filter_not univ (fun l => b l ≤ a l),sub_eq_add_neg,← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun l hl => abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hl).2)
    · exact sum_congr rfl fun l hl => abs_of_neg (sub_neg.mpr (not_le.mp (mem_filter.mp hl).2))
  have h₅ : ∑ l, c l*(a l-b l) = (∑ l, c l*a l)-∑ l, c l*b l := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun l _ => mul_sub _ _ _
  linarith

variable {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ} {u : Ω → U}

theorem guess_sum (hS : Measurable S) {W : Ω → Λ} (hW : ∀ l, MeasurableSet {x | W x = l})
    (t : Λ → ℝ) (z : ℝ) : ∫ x, (t (W x)^2+(1-2*t (W x))*step z (S x)) ∂P =
      (∑ l, t l^2*P.real {x | W x = l})+∑ l, (1-2*t l)*P.real {x | z ≤ S x ∧ W x = l} := by
  have m (l) : MeasurableSet {x | z ≤ S x ∧ W x = l} :=
    (measurableSet_le measurable_const hS).inter (hW l)
  have e (x : Ω) : t (W x)^2+(1-2*t (W x))*step z (S x) =
      ∑ l, (t l^2*{x | W x = l}.indicator (fun _ => (1:ℝ)) x+
        (1-2*t l)*{x | z ≤ S x ∧ W x = l}.indicator (fun _ => (1:ℝ)) x) := by
    rw [sum_eq_single (W x)]
    · rw [indicator_of_mem (by simp : x ∈ {y | W y = W x}),mul_one]
      congr 2
      by_cases h : z ≤ S x
      · rw [step_of h,indicator_of_mem (by exact ⟨h,rfl⟩)]
      · rw [step_not h,indicator_of_notMem (by exact fun k => h k.1)]
    · intro l _ hl
      rw [indicator_of_notMem (by exact fun k => hl (Eq.symm k)),
        indicator_of_notMem (by exact fun k => hl k.2.symm)]; ring
    · simp
  have i₁ (l) : Integrable ({x | W x = l}.indicator fun _ => (1:ℝ)) P :=
    (integrable_const _).indicator (hW l)
  have i₂ (l) : Integrable ({x | z ≤ S x ∧ W x = l}.indicator fun _ => (1:ℝ)) P :=
    (integrable_const _).indicator (m l)
  simp only [e]
  rw [integral_finsetSum _ fun l _ => by
    simpa only [Pi.add_def] using ((i₁ l).const_mul (t l^2)).add ((i₂ l).const_mul (1-2*t l)),
    ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_add ((i₁ l).const_mul _) ((i₂ l).const_mul _),integral_const_mul,integral_const_mul]
  congr 2
  · exact integral_indicator_one (hW l)
  · exact integral_indicator_one (m l)

/-- **The step of §17 at a node.** `μ` is the law of the merge, `P` the law of the pair with the
data `u`, and the pools `V`, `W ∘ u` with the events `{z ≤ S}` have laws within `D`. -/
theorem trial_step {μ : Measure Ω'} [IsProbabilityMeasure μ] {S' : Ω' → ℝ} {V : Ω' → Λ}
    {W : U → Λ} {z D : ℝ} (hS : Measurable S) (hu : Measurable u) (hS' : Measurable S')
    (hW : ∀ l, MeasurableSet {y | W y = l}) (hV : ∀ l, MeasurableSet {x | V x = l})
    (h₁ : ∀ E : Λ → Prop, |μ.real {x | z ≤ S' x ∧ E (V x)}-
      P.real {x | z ≤ S x ∧ E (W (u x))}| ≤ D)
    (h₂ : ∀ E : Λ → Prop, |μ.real {x | E (V x)}-P.real {x | E (W (u x))}| ≤ D)
    (Q : Λ → Prop) : μ.real {x | z ≤ S' x}+fineGain S u P z ≤
      μ.real {x | Q (V x)}+2*μ.real {x | z ≤ S' x ∧ ¬Q (V x)}+4*D := by
  classical
  let F (l : Λ) := μ.real {x | z ≤ S' x ∧ V x = l}
  let G (l : Λ) := μ.real {x | V x = l}
  have hF (l) : 0 ≤ F l := measureReal_nonneg
  have hFG (l) : F l ≤ G l := measureReal_mono fun x hx => hx.2
  let t (l : Λ) := F l/G l
  have ht (l) : 0 ≤ t l ∧ t l ≤ 1 := ⟨div_nonneg (hF l) ((hF l).trans (hFG l)),
    div_le_one_of_le₀ (hFG l) ((hF l).trans (hFG l))⟩
  have htG (l) : t l*G l = F l := by
    by_cases h : G l = 0
    · have : F l = 0 := le_antisymm (h ▸ hFG l) (hF l)
      rw [this,h,mul_zero]
    · exact div_mul_cancel₀ _ h
  have hWu (l) : MeasurableSet {x | W (u x) = l} := hu (hW l)
  have hc : Measurable fun y => t (W y) := by
    intro A _
    have : (fun y => t (W y)) ⁻¹' A = ⋃ l ∈ univ.filter (fun l => t l ∈ A), {y | W y = l} := by
      ext y; simp
    rw [this]; exact Finset.measurableSet_biUnion _ fun l _ => hW l
  have mz := measurableSet_le (measurable_const (a := z)) hS
  have mz' := measurableSet_le (measurable_const (a := z)) hS'
  have k₀ := fineGain_guess (P := P) hS hu z hc fun y => abs_le.mpr
    ⟨by linarith [(ht (W y)).1],(ht (W y)).2⟩
  rw [guess_sum (W := fun x => W (u x)) hS hWu t z] at k₀
  have s₁ (E : Finset Λ) := real_split (P := μ) (A := {x | z ≤ S' x}) mz' hV E
  have s₂ (E : Finset Λ) := real_split (P := P) (A := {x | z ≤ S x}) (W := fun x => W (u x)) mz hWu E
  have s₃ (E : Finset Λ) := real_split (P := μ) (A := Set.univ) MeasurableSet.univ hV E
  have s₄ (E : Finset Λ) :=
    real_split (P := P) (A := Set.univ) (W := fun x => W (u x)) MeasurableSet.univ hWu E
  simp only [Set.mem_univ,true_and] at s₃ s₄
  have k₁ := signed_sum (a := fun l => P.real {x | z ≤ S x ∧ W (u x) = l}) (b := F)
    (c := fun l => 1-2*t l) (D := D) (fun l => abs_le.mpr ⟨by linarith [(ht l).2],by
      linarith [(ht l).1]⟩) fun E => by
      have := h₁ (· ∈ E)
      rw [abs_sub_comm]
      exact (s₁ E) ▸ (s₂ E) ▸ this
  have k₂ := signed_sum (a := fun l => P.real {x | W (u x) = l}) (b := G)
    (c := fun l => t l^2) (D := D) (fun l => abs_le.mpr ⟨by nlinarith [ht l],by
      nlinarith [ht l]⟩) fun E => by
      have := h₂ (· ∈ E)
      rw [abs_sub_comm]
      exact (s₃ E) ▸ (s₄ E) ▸ this
  have e₀ : μ.real {x | z ≤ S' x} = ∑ l, F l := by
    have := s₁ univ; simpa using this
  have e₁ : μ.real {x | Q (V x)} = ∑ l, if Q l then G l else 0 := by
    have := s₃ (univ.filter Q); rw [← sum_filter]; simpa using this
  have e₂ : μ.real {x | z ≤ S' x ∧ ¬Q (V x)} = ∑ l, if Q l then 0 else F l := by
    have := s₁ (univ.filter fun l => ¬Q l)
    rw [sum_filter] at this
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at this
    exact this.trans (sum_congr rfl fun l _ => by by_cases h : Q l <;> simp [h,F])
  have k₃ : (∑ l, F l)+((∑ l, t l^2*G l)+∑ l, (1-2*t l)*F l) ≤
      (∑ l, if Q l then G l else 0)+2*∑ l, if Q l then 0 else F l := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    have h₃ : t l^2*G l = t l*F l := by rw [← htG l]; ring
    have h₄ : t l*F l = t l^2*G l := h₃.symm
    obtain ⟨h₅,h₆⟩ := ht l
    have hG : 0 ≤ G l := (hF l).trans (hFG l)
    have h₇ : 0 ≤ (1-t l)^2*G l := mul_nonneg (sq_nonneg _) hG
    have h₈ := mul_nonneg h₅ (hF l)
    split_ifs
    · rw [h₃]; have := htG l; nlinarith
    · rw [h₃]; linarith
  rw [e₀,e₁,e₂]
  linarith

end
end GainNodes
