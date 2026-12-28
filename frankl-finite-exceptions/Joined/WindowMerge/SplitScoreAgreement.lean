module

public import Joined.WindowMerge.ProbabilityMesh

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
namespace WindowMerge
open Filter Topology in
theorem split_score_agreement {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (A B W : ∀ n, Ω n → ℝ) (s₀ : ℝ)
    (X Y : ∀ n, ℝ → Ω n → ℝ) (P Q : ∀ n, ℝ → Ω n → Prop) (S : ∀ n, Ω n → Prop)
    (ht : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (μ n).real {x | R < |(A n x-B n x+s₀)/2|} ≤ ε)
    (hs : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      (μ n).real {x | |A n x+B n x-s₀| ≤ δ} ≤ ε)
    (hw : ∀ δ > 0, Tendsto (fun n => (μ n).real
      {x | δ < |W n x-(A n x+B n x-s₀)|}) atTop (𝓝 0))
    (hx : ∀ s, ∀ δ > 0, Tendsto (fun n => (μ n).real
      {x | δ < |X n s x-(A n x-s)|}) atTop (𝓝 0))
    (hy : ∀ s, ∀ δ > 0, Tendsto (fun n => (μ n).real
      {x | δ < |Y n s x-(B n x-s₀+s)|}) atTop (𝓝 0))
    (hp : ∀ s, Tendsto (fun n => (μ n).real {x | ¬ (P n s x ↔ 0 ≤ X n s x)}) atTop (𝓝 0))
    (hq : ∀ s, Tendsto (fun n => (μ n).real {x | ¬ (Q n s x ↔ 0 ≤ Y n s x)}) atTop (𝓝 0))
    (hcut : ∀ s, ∀ᶠ n in atTop, ∀ x, (P n s x → Q n s x → S n x) ∧
      (S n x → P n s x ∨ Q n s x)) :
    Tendsto (fun n => (μ n).real {x | ¬ (S n x ↔ 0 ≤ W n x)}) atTop (𝓝 0) := by
  apply probability_mesh_zero μ (fun n x => (A n x-B n x+s₀)/2) _ ht
  intro ε hε
  obtain ⟨δ,hδ,hf⟩ := hs ε hε
  let d := δ/8
  have hd : 0 < d := by unfold d; positivity
  let F := fun n => {x | |A n x+B n x-s₀| ≤ δ}
  let H := fun n => {x | d < |W n x-(A n x+B n x-s₀)|}
  let U := fun s n => {x | d < |X n s x-(A n x-s)|}
  let V := fun s n => {x | d < |Y n s x-(B n x-s₀+s)|}
  let C := fun s n => {x | ¬ (P n s x ↔ 0 ≤ X n s x)}
  let D := fun s n => {x | ¬ (Q n s x ↔ 0 ≤ Y n s x)}
  refine ⟨d,F,fun s n => H n ∪ ((U s n ∪ V s n) ∪ (C s n ∪ D s n)),hd,hf,?_,?_⟩
  · intro s
    exact probability_union_zero μ H _ (hw d hd) (probability_union_zero μ _ _
      (probability_union_zero μ (U s) (V s) (hx s d hd) (hy s d hd))
      (probability_union_zero μ (C s) (D s) (hp s) (hq s)))
  intro s
  filter_upwards [hcut s] with n hn
  intro x hx hm
  by_contra he
  simp only [F,H,U,V,C,D,mem_union,mem_ofPred_eq,not_or,not_le,not_lt,not_not] at he
  obtain ⟨ht',hw',⟨hu,hv⟩,hp',hq'⟩ := he
  obtain ⟨h₁,h₂⟩ := hn x
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hm
  obtain ⟨h₅,h₆⟩ := abs_le.mp hw'
  obtain ⟨h₇,h₈⟩ := abs_le.mp hu
  obtain ⟨h₉,h₁₀⟩ := abs_le.mp hv
  unfold d at *
  apply hx
  rcases lt_abs.mp ht' with h|h
  · exact iff_of_true (h₁ (hp'.mpr (by linarith)) (hq'.mpr (by linarith))) (by linarith)
  · refine iff_of_false (fun hS => ?_) (by linarith)
    rcases h₂ hS with hS|hS
    · linarith [hp'.mp hS]
    · linarith [hq'.mp hS]
end WindowMerge
