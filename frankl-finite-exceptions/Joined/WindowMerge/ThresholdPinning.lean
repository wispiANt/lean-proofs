module

public import Joined.WindowMerge.ThresholdMoment

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace WindowMerge

open Filter Topology in
theorem score_threshold_pinning {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (V J : ∀ n, Ω n → ℝ) (θ : ℕ → ℝ) (W : ∀ n, Ω n → ℝ → ℝ)
    (P : ∀ n, Ω n → ℝ → Prop)
    (ht : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, (μ n).real {x | R < |V n x|} ≤ ε)
    (hw : ∀ s, ∀ δ > 0, Tendsto (fun n => (μ n).real
      {x | δ < |W n x s-(V n x-s)|}) atTop (𝓝 0))
    (hp : ∀ s, ∀ δ > 0, Tendsto (fun n => (μ n).real
      {x | s+δ ≤ V n x ∧ ¬ P n x s}) atTop (𝓝 0))
    (hc : ∀ s, ∀ᶠ n in atTop, ∀ x,
      (s < J n x → -θ n ≤ W n x s) ∧ (P n x s → -θ n < W n x s → s ≤ J n x))
    (hi : ∀ n, Integrable (fun x => J n x-V n x) (μ n))
    (hm : Tendsto (fun n => ∫ x, J n x-V n x ∂μ n) atTop (𝓝 0))
    (K : ℝ) (hk : ∀ᶠ n in atTop, Integrable (fun x => (max (J n x-V n x) 0)^2) (μ n) ∧
      (∫ x, (max (J n x-V n x) 0)^2 ∂μ n) ≤ K) :
    (∀ δ > 0, ∀ᶠ n in atTop, -δ ≤ θ n) ∧
    (∀ δ > 0, Tendsto (fun n => (μ n).real {x | δ < V n x-J n x}) atTop (𝓝 0)) := by
  let E (δ : ℝ) n := {x | (θ n < -δ ∧ -(δ/4) < J n x-V n x) ∨
    (-(δ/16) ≤ θ n ∧ δ < V n x-J n x)}
  have he (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => (μ n).real (E δ n)) atTop (𝓝 0) := by
    apply probability_mesh_zero μ V _ ht
    intro ε hε
    let d := δ/16
    have hd : 0 < d := by unfold d; positivity
    let shift := fun t => t-3*δ/8
    let G := fun s n => {x | d < |W n x s-(V n x-s)|}
    let F := fun s n => {x | s+d ≤ V n x ∧ ¬ P n x s}
    refine ⟨d,fun _ => ∅,fun t n => G (shift t) n ∪ F (shift t) n,hd,
      Eventually.of_forall (fun _ => by simpa using hε.le),fun t =>
        probability_union_zero μ _ _ (hw (shift t) d hd) (hp (shift t) d hd),?_⟩
    intro t
    filter_upwards [hc (shift t)] with n hn
    intro x hx hdist
    right
    by_contra h
    simp only [G,F,mem_union,mem_ofPred_eq,not_or,not_lt,not_and,not_not] at h
    obtain ⟨hl,hr⟩ := abs_lt.mp hdist
    obtain ⟨ha,hb⟩ := abs_le.mp h.1
    have hs : shift t = t-3*δ/8 := rfl
    have hd' : d = δ/16 := rfl
    rcases hx with ⟨hθ,hx⟩ | ⟨hθ,hx⟩
    · linarith [(hn x).1 (by linarith)]
    · have hpass := h.2 (by linarith)
      linarith [(hn x).2 hpass (by linarith)]
  have hθ (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, -δ ≤ θ n := by
    let d := δ/4
    have hd : 0 < d := by unfold d; positivity
    let R := (4*|K|+1)/d
    have hr : 0 < R := by unfold R; positivity
    have hR : K/R < d/2 := by
      rw [div_lt_iff₀ hr]
      have hu : d*R = 4*|K|+1 := by unfold R; field_simp
      linarith [le_abs_self K,abs_nonneg K]
    have hm' := hm.eventually (lt_mem_nhds (show -(d/4) < 0 by linarith))
    have he' := (he δ hδ).eventually (gt_mem_nhds (show 0 < d/4/(R+d) by positivity))
    filter_upwards [hk,hm',he'] with n hn hm₀ he₀
    by_contra! hneg
    have hs : {x | -d < J n x-V n x} ⊆ E δ n := fun x hx => Or.inl ⟨hneg,hx⟩
    have h₁ := (lt_div_iff₀ (show 0 < R+d by positivity)).mp
      ((measureReal_mono (μ := μ n) hs).trans_lt he₀)
    have h₂ := (div_le_div_of_nonneg_right hn.2 hr.le).trans_lt hR
    have h₃ := threshold_mean_obstruction (μ n) _ (hi n) hn.1 d R hd hr
    linarith
  refine ⟨hθ,?_⟩
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (he δ hδ)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hθ (δ/16) (by positivity)] with n hn
  exact measureReal_mono fun x hx => Or.inr ⟨hn,hx⟩
end WindowMerge
