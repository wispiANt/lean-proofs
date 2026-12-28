module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology
namespace WindowMerge

theorem probability_union_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (A B : ∀ n, Set (Ω n))
    (ha : Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 0))
    (hb : Tendsto (fun n => (μ n).real (B n)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real (A n ∪ B n)) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ha.add hb : Tendsto (fun n => (μ n).real (A n)+(μ n).real (B n)) atTop (𝓝 0))
    (fun _ => measureReal_nonneg) (fun _ => measureReal_union_le _ _)

theorem probability_mesh_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (T : ∀ n, Ω n → ℝ) (E : ∀ n, Set (Ω n))
    (ht : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, (μ n).real {x | R < |T n x|} ≤ ε)
    (h : ∀ ε > 0, ∃ (δ : ℝ) (F : ∀ n, Set (Ω n)) (G : ℝ → ∀ n, Set (Ω n)),
      0 < δ ∧ (∀ᶠ n in atTop, (μ n).real (F n) ≤ ε) ∧
      (∀ s, Tendsto (fun n => (μ n).real (G s n)) atTop (𝓝 0)) ∧
      ∀ s, ∀ᶠ n in atTop, ∀ x ∈ E n, |T n x-s| < δ → x ∈ F n ∪ G s n) :
    Tendsto (fun n => (μ n).real (E n)) atTop (𝓝 0) := by
  classical
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun n =>
    ha.trans_le measureReal_nonneg,?_⟩
  intro ε hε
  have h₀ : 0 < ε/4 := by positivity
  obtain ⟨R,hR⟩ := ht _ h₀
  obtain ⟨δ,F,G,hδ,hF,hG,he⟩ := h _ h₀
  obtain ⟨S,_,hf,hcover⟩ := (isCompact_Icc (a := -R) (b := R)).finite_cover_balls hδ
  let grid := hf.toFinset
  have hh : Tendsto (fun n => ∑ s ∈ grid, (μ n).real (G s n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum grid (fun s _ => hG s)
  filter_upwards [hR,hF,hh.eventually (gt_mem_nhds h₀),eventually_all_finset grid
    |>.mpr (fun s _ => he s)] with n hn hm hk hgood
  let A := {x | R < |T n x|}
  have hs : E n ⊆ A ∪ (F n ∪ ⋃ s ∈ grid, G s n) := by
    intro x hx
    by_cases hx' : R < |T n x|
    · exact Or.inl hx'
    obtain ⟨s,hs,hd⟩ := mem_iUnion₂.mp (hcover (abs_le.mp (le_of_not_gt hx')))
    rw [Metric.mem_ball,Real.dist_eq] at hd
    have hs' : s ∈ grid := hf.mem_toFinset.mpr hs
    exact Or.inr ((hgood s hs' x hx hd).imp_right fun hg => mem_iUnion₂.mpr ⟨s,hs',hg⟩)
  have hu := (measureReal_mono (μ := μ n) hs).trans ((measureReal_union_le _ _).trans
    (add_le_add hn ((measureReal_union_le _ _).trans
      (add_le_add hm (measureReal_biUnion_finset_le grid (fun s => G s n))))))
  exact hu.trans_lt (by linarith)
end WindowMerge
