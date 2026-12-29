module
public import Critical.Intensity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

variable {L : ℝ}

def vertex (i : Fin r) (A : PointSet k) : Cells r k :=
  fun j B => if i = j ∧ A = B then 1 else 0

def incidence (A : Fin r → PointSet k) : Cells r k := ∑ i, vertex i (A i)
def edges (r t k : ℕ) := {A : Fin r → PointSet k | k-(univ.biUnion A).card < t}
def vector (μ : Fin r → Measure Ω) (k : ℕ) : Cells r k :=
  ∑ i, ∑ A, (μ i).real (cyl A) • vertex i A

theorem incidence_apply (A : Fin r → PointSet k) (i B) :
    incidence A i B = if A i = B then 1 else 0 := by
  simp [incidence,Finset.sum_apply,vertex,ite_and]

theorem vector_apply (μ : Fin r → Measure Ω) (i) (A : PointSet k) :
    vector μ k i A = (μ i).real (cyl A) := by
  simp [vector,Finset.sum_apply,vertex,ite_and,mul_ite]

theorem integral_any (μ : Measure Ω) [IsFiniteMeasure μ] (f : PointSet k → ℝ) :
    (∫ x, f (pref k x) ∂μ) = ∑ A, μ.real (cyl A) * f A := by
  simp_rw [cyl_sum f]
  rw [integral_finsetSum _ (fun A _ => (integrable_const _).indicator (cyl_clopen A).isClosed.measurableSet)]
  refine sum_congr rfl fun A _ => ?_
  rw [integral_indicator (cyl_clopen A).isClosed.measurableSet,setIntegral_const,smul_eq_mul]

theorem hull (h : Positive p t P L) (k : ℕ) :
    vector (marginal p P L) k ∈ convexHull ℝ (incidence '' edges r t k) := by
  by_contra b
  obtain ⟨f,y,l,m⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((((Set.toFinite (edges r t k)).image incidence).isCompact_convexHull ℝ).isClosed) b
  let j : Fin r := ⟨0,by have := h.hp.rows; omega⟩
  let u : Cells r k := fun i A => f (vertex i A) - if i=j then y else 0
  have a : Allowed t u := by
    intro A g
    have w := l (incidence A) (subset_convexHull ℝ _ ⟨A,g,rfl⟩)
    rw [incidence,map_sum] at w
    simp [u,sum_sub_distrib,w.le]
  let μ := marginal p P L
  have pr (i) : IsProbabilityMeasure (μ i) := h.prob i
  have d (i) : (∫ x, u i (pref k x) ∂μ i) =
      (∑ A : PointSet k, (μ i).real (cyl A) * f (vertex i A)) - if i=j then y else 0 := by
    let g := fun A : PointSet k => f (vertex i A)
    have z : Integrable (fun x => g (pref k x)) (μ i) :=
      (continuous_pref g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold u
    rw [integral_sub z (integrable_const _),integral_const,probReal_univ,one_smul,integral_any]
  have w := h.tests a
  change (∑ i, ∫ x, u i (pref k x) ∂μ i) ≤ 0 at w
  simp only [d,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true] at w
  apply m.not_ge
  simp only [vector,map_sum,map_smul,smul_eq_mul]
  exact sub_nonpos.mp w

theorem finite_coupling (h : Positive p t P L) (k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (A : ι → Fin r → PointSet k),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∀ j, A j ∈ edges r t k) ∧
      ∀ i B, (∑ j, w j * (if A j i = B then 1 else 0)) = (marginal p P L i).real (cyl B) := by
  obtain ⟨ι,I,w,z,l,m,a,b⟩ := mem_convexHull_iff_exists_fintype.mp (hull h k)
  choose A e y using a
  refine ⟨ι,I,w,A,l,m,e,fun i B => ?_⟩
  have d := congrFun (congrFun b i) B
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← y,incidence_apply,vector_apply] using d
end Critical.Contact
