module

public import GeneralPosition.Failure

@[expose] public section

open Set Filter Topology
namespace Cascade

/-- Absence of nonzero solutions of closed, positively homogeneous
constraints is open in the parameters. Normalize the entire solution,
including coefficients, avoiding any choice of left inverses. -/
theorem stable_homogeneous {P W : Type} [TopologicalSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (C : P → W → Prop) (hc : IsClosed {q : P × W | C q.1 q.2})
    (hs : ∀ p w, C p w → ∀ t : ℝ, 0 < t → C p (t • w))
    {p : P} (hp : ∀ w, C p w → w = 0) :
    ∀ᶠ q in 𝓝 p, ∀ w, C q w → w = 0 := by
  have h : ({p} : Set P) ×ˢ Metric.sphere (0:W) 1 ⊆ {q : P × W | C q.1 q.2}ᶜ := by
    rintro ⟨q,w⟩ ⟨rfl : q = p, hw⟩ hcw
    have he := hp w hcw
    change w ∈ Metric.sphere (0:W) 1 at hw
    simp [he] at hw
  obtain ⟨u,v,hu,_,hpu,hv,hnot⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) hc.isOpen_compl h
  filter_upwards [hu.mem_nhds (hpu (mem_singleton p))] with q hq
  intro w hw
  by_contra hne
  have hpos := norm_pos_iff.mpr hne
  have hm : ‖w‖⁻¹ • w ∈ Metric.sphere (0:W) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  exact hnot (show (q, ‖w‖⁻¹ • w) ∈ u ×ˢ v from ⟨hq,hv hm⟩)
    (hs q w hw _ (inv_pos.mpr hpos))

section
variable {I L V : Type} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {E : I → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {J : I → Type} [∀ i, Fintype (J i)]

abbrev Data (V L : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : I → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] :=
  (∀ i, V →L[ℝ] E i) × (L → V)

def Solves (j : ∀ i, J i → L) (p : Data V L E) (w : V × (∀ i, J i → ℝ)) : Prop :=
  ∀ i, (∀ u, 0 ≤ w.2 i u) ∧ p.1 i w.1 = ∑ u, w.2 i u • p.1 i (p.2 (j i u))

private theorem closed_all {P : Type} [TopologicalSpace P] {α : Type} {C : P → α → Prop}
    (h : ∀ a, IsClosed {p | C p a}) : IsClosed {p | ∀ a, C p a} := by
  rw [show {p | ∀ a, C p a} = ⋂ a, {p | C p a} by ext; simp]
  exact isClosed_iInter h

theorem stable_assignment (j : ∀ i, J i → L) (p : Data V L E)
    (hind : ∀ i, LinearIndependent ℝ fun u => p.1 i (p.2 (j i u)))
    (h : ∀ w, Solves j p w → w.1 = 0) :
    ∀ᶠ q in 𝓝 p, ∀ w, Solves j q w → w = 0 := by
  apply stable_homogeneous (Solves j)
  · unfold Solves
    apply closed_all
    intro i
    rw [Set.ofPred_and]
    apply IsClosed.inter
    · apply closed_all
      intro u
      exact isClosed_le continuous_const (by fun_prop)
    · apply isClosed_eq
      · fun_prop
      · apply continuous_finsetSum
        intro u _
        fun_prop
  · intro q w hw t ht i
    constructor
    · intro u
      exact mul_nonneg ht.le ((hw i).1 u)
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_smul,
        (hw i).2, Finset.smul_sum, mul_smul]
  · intro w hw
    have hz := h w hw
    refine Prod.ext hz (funext fun i => funext fun u => ?_)
    exact Fintype.linearIndependent_iff.mp (hind i) (w.2 i)
      (by rw [← (hw i).2,hz,map_zero]) u
end
end Cascade
