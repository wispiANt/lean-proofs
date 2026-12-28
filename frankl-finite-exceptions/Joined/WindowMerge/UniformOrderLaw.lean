module

public import Joined.WindowMerge.DisjointScoreJointLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Pointwise BigOperators
namespace WindowMerge
theorem uniform_order_score_law {Ω P : Type*} [MeasurableSpace Ω] [Fintype P] [DecidableEq P]
    {n d q : ℕ} (h : q*d ≤ n) (v : Fin n → ℝ) (μ : ProbabilityMeasure Ω)
    (order : Ω → (P ≃ Fin n)) (e : P ≃ Fin n)
    (B : Fin q → Window.Row n) (hB : B ∈ Window.disjointRows n d q)
    (ho : ∀ F : (P ≃ Fin n) → ℝ, (∫ x, F (order x) ∂(μ : Measure Ω)) = 𝔼 p, F p)
    (hm : ∀ F : (P ≃ Fin n) → ℝ, Measurable (F ∘ order)) :
    let rows := fun x i => (B i).image (e.symm.trans (order x))
    μ.map (fun x => (WithLp.toLp 2 (fun i => Window.score v (rows x i)) :
      EuclideanSpace ℝ (Fin q))) = disjointScoreLaw h v := by
  classical
  intro rows
  let T := fun X : Fin q → Window.Row n =>
    (WithLp.toLp 2 (fun i => Window.score v (X i)) : EuclideanSpace ℝ (Fin q))
  let E := Equiv.equivCongr e (Equiv.refl (Fin n))
  have hrows : Measurable rows := by
    intro S _
    let F (p : P ≃ Fin n) : ℝ := if (E p • B) ∈ S then 1 else 0
    have he : rows ⁻¹' S = {x | (F ∘ order) x = 1} := by
      ext x
      change E (order x) • B ∈ S ↔ _
      simp [F]
    rw [he]
    exact measurableSet_eq_fun (hm F) measurable_const
  have hmap : μ.map rows = disjointRowLaw h := by
    apply Subtype.ext
    refine Measure.ext fun S hS => ?_
    change ((μ : Measure Ω).map rows) S = (disjointRowLaw h : Measure _) S
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change ((μ : Measure Ω).map rows).real S = (disjointRowLaw h : Measure _).real S
    rw [map_measureReal_apply hrows hS,← integral_indicator_one (hrows hS)]
    let F := S.indicator (1 : (Fin q → Window.Row n) → ℝ)
    have he : (rows ⁻¹' S).indicator (1 : Ω → ℝ) = fun x => F (E (order x) • B) := rfl
    rw [he,ho (fun p => F (E p • B)),Fintype.expect_equiv E _ (fun π => F (π • B)) (fun _ => rfl),
      WindowCompare.disjoint_row_orbit hB F]
    have hr := rowLaw_real_event h (fun X => X ∈ S)
    rw [← show {X | X ∈ S} = S by rfl,hr]
    simp only [Finset.expect_eq_sum_div_card,Window.density,F,Set.indicator,Pi.one_apply,
      ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold disjointScoreLaw
  rw [← hmap]
  apply Subtype.ext
  exact (Measure.map_map (measurable_of_finite T) hrows).symm
end WindowMerge
