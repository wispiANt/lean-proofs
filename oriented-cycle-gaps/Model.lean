module

public import Cut
public import Transfer

@[expose] public section

/-! Combining bounded approximation and the quantitative transfer lemma. -/
namespace YK3.Transfer
open Finset
open scoped Classical
noncomputable section

variable {R : Type} [Fintype R] [Nonempty R]

lemma mean_error {a b : R × R → ℝ} {η : ℝ}
    (h : Cut.Bound (fun z => a z - b z) η) : |avg a - avg b| ≤ η := by
  rw [← avg_sub, avg, abs_div, abs_of_pos (by positivity : (0:ℝ) < Fintype.card (R × R))]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa [Cut.rect] using h (fun _ => True) (fun _ => True)

/-- Local matrix conditions for the two counting estimates. -/
inductive Regime where
  | sparse
  | bounded (B : ℝ)

def Regime.good (r : Regime) {k : ℕ} (v : Fin k → R × R → ℝ) : Prop :=
  match r with
  | .bounded B => 1 ≤ B ∧ ∀ i z, v i z ≤ B
  | .sparse =>
    (∀ i a, (∑ b, v i (a,b)) ≤ 2 * (Fintype.card R : ℝ)) ∧
    (∀ i b, (∑ a, v i (a,b)) ≤ 2 * (Fintype.card R : ℝ)) ∧
    ∃ i j, i ≠ j ∧ (∀ z, v i z = 1) ∧ (∀ z, v j z = 1)

def Regime.factor (r : Regime) (k : ℕ) : ℝ :=
  match r with
  | .bounded B => k * B^(k-1)
  | .sparse => (k : ℝ) * 2^(k-3)

/-- The counting estimate in the sparse or the bounded regime. -/
def Counting (k : ℕ) (r : Regime) : Prop :=
  ∀ {T : Type} [Fintype T] [Nonempty T] (η : ℝ), 0 < η →
  ∀ v f g : Fin k → T × T → ℝ, r.good v →
    (∀ i z, 0 ≤ f i z ∧ f i z ≤ v i z) →
    (∀ i, Cut.Unit (g i)) →
    (∀ i, Cut.Bound (fun z => f i z - g i z) η) →
    (∀ i, (∀ z, v i z = 1) → g i = f i) →
    |avg (fun t : Fin k → T => ∏ i, f i (edge t i)) -
      avg (fun t : Fin k → T => ∏ i, g i (edge t i))| ≤ r.factor k * η

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable {w x : E → ℝ} {F : Finset (Finset E)} {C : ℝ}

/-- Uniform transfer for every retained subset, conditional only on counting
in the specified regime and the old system's strict gap. -/
theorem cut_transfer {k : ℕ} {r : Regime} (count : Counting k r) (src dst : E → V)
    (loopless : ∀ e, src e ≠ dst e)
    (hw : ∀ e, 0 ≤ w e) (hx : ∀ e, 0 ≤ x e) (hc : 0 ≤ C)
    (nonempty : ∀ A ∈ F, A.Nonempty)
    (gap : ∀ U : Finset E, (∀ A ∈ F, ¬ A ⊆ U) →
      C * (∑ e, w e * x e) < (∑ e, w e) - ∑ e ∈ U, w e) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {T : Type} [Fintype T] [Nonempty T] (v f : E → T × T → ℝ),
      (∀ e, Cut.Bound (fun z => v e z - 1) ρ) →
      (∀ e z, 0 ≤ f e z ∧ f e z ≤ v e z) →
      (∀ A ∈ F, ∃ z : Fin k → E, A = univ.image z ∧ Function.Injective (src ∘ z) ∧
        (∀ i, dst (z i) = src (z (finRotate k i))) ∧
        (∀ t : Fin k → T, ∏ i, f (z i) (edge t i) = 0) ∧ r.good (v ∘ z)) →
      C * (∑ e, w e * x e * avg (v e)) < ∑ e, w e * (avg (v e) - avg (f e)) := by
  obtain ⟨η,hη,h1,transfer⟩ := matrix_transfer k (r.factor k) src dst loopless hw hx hc nonempty gap
  obtain ⟨ρ,hρ,approx⟩ := Cut.bounded_approximation hη h1
  refine ⟨min ρ η,lt_min hρ hη,?_⟩
  intro T _ _ v f hv hf marks
  have model (e : E) : ∃ g, Cut.Unit g ∧ Cut.Bound (fun z => f e z - g z) η ∧
      ((∀ z, v e z = 1) → g = f e) := by
    by_cases free : ∀ z, v e z = 1
    · refine ⟨f e,fun z => ⟨(hf e z).1,(hf e z).2.trans_eq (free z)⟩,?_,fun _ => rfl⟩
      intro P Q
      simp only [Cut.rect, sub_self, ite_self, sum_const_zero, abs_zero]
      positivity
    have bound : Cut.Bound (fun z => v e z - 1) ρ :=
      fun P Q => (hv e P Q).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    obtain ⟨g,hg,he⟩ := approx (f e) (v e) (fun z => (hf e z).1) (fun z => (hf e z).2) bound
    exact ⟨g,hg,he,fun h => (free h).elim⟩
  choose g hg he keep using model
  refine transfer v f g ?_ hg (fun e => mean_error (he e)) ?_
  · intro e
    have h := mean_error (a := v e) (b := fun _ => 1) (hv e)
    rw [avg_const] at h
    exact h.trans (min_le_right _ _)
  intro A hA
  obtain ⟨z,eq,inj,adj,zero,good⟩ := marks A hA
  exact ⟨z,eq,inj,adj,zero,count η hη (v ∘ z) (f ∘ z) (g ∘ z) good
    (fun i => hf (z i)) (fun i => hg (z i)) (fun i => he (z i)) (fun i => keep (z i))⟩

end
end YK3.Transfer
