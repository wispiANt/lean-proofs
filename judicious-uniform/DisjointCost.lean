module

public import BillReduction

@[expose] public section

open Finset MeasureTheory TwoColours TwoColours.Greedy
noncomputable section
namespace AllColours
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {a : ℝ}
    {C : Clock r} {T : Family V} {W : Finset V → ℝ} {π : Finset V → ℝ}

/-- Suppress U. Only traces disjoint from U can pay the constant term.
The weights W contain the factor 1/(2^r a^r). -/
theorem disjoint_cost (roots : C.Roots T W π) (hw : ∀ S ∈ T, 0 ≤ W S)
    (ht : ∀ S ∈ T, S.card < r) (ha : 0 < a) (Y : ℝ → ℝ)
    (budget : ∀ p ∈ Set.Ioo (0:ℝ) 1, Y p ≤ y C a p)
    (U : Finset V) (L : List V) (cover : ∀ S ∈ T, ∀ i ∈ S, i ∈ L) :
    (∫ σ, Y (π (forced π U L σ ∅)) ∂iid C.distribution.measure) ≤
      ∑ S ∈ T with Disjoint S U, (2^r*a^r)*W S := by
  let l := L.filter (fun i => decide (i ∉ U))
  let μ := C.distribution.measure
  let w := fun S => (2^r*a^r)*W S
  have eq : scale r a 1 w = W := by
    funext S
    unfold scale w
    field_simp
  have roots' : C.Roots T (scale r a 1 w) π := by rw [eq]; exact roots
  have sum (σ : V → ℝ) : y C a (π (outcome π l σ)) =
      ∑ S ∈ T with Disjoint S U, w S * forcedWeight C π S (outcome π l σ) := by
    rw [identity C ha zero_lt_one roots' ht, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases hd : Disjoint S U
    · simp [hd]
    obtain ⟨i,hS,hU⟩ := not_disjoint_iff.mp hd
    have no : ¬ S ⊆ outcome π l σ := by
      intro h
      have ho := forced_inter π U L σ (empty_subset U)
      have : i ∈ (∅ : Finset V) := ho ▸ (show i ∈ forced π U L σ ∅ ∩ U from
        mem_inter.mpr ⟨h hS,hU⟩)
      contradiction
    simp [hd,forcedWeight,no]
  have lower := integrable_outcome μ π l (fun Q => Y (π Q))
  have upper := integrable_outcome μ π l (fun Q => y C a (π Q))
  apply (integral_mono lower upper (fun _ => budget _ (roots _).1)).trans
  simp_rw [sum]
  rw [integral_finsetSum _ (fun S _ =>
    (integrable_outcome μ π l (forcedWeight C π S)).const_mul (w S))]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨hs,hd⟩ := mem_filter.mp hS
  rw [integral_const_mul]
  have hn : 0 ≤ w S := mul_nonneg (by positivity) (hw S hs)
  exact mul_le_of_le_one_right hn (forcing roots hw S l fun i hi =>
    List.mem_filter.mpr ⟨cover S hs i hi,decide_eq_true (disjoint_left.mp hd hi)⟩)

end AllColours
