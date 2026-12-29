module
public import Critical.Incidence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

variable {L : ℝ}
abbrev Joint (r : ℕ) := Fin r → Ω

def pad (A : PointSet k) : Ω := fun j => if h : j < k then decide (⟨j,h⟩ ∈ A) else false
@[simp] theorem pref_pad (A : PointSet k) : pref k (pad A) = A := by ext; simp [pad]

theorem pad_limit (x : Ω) : Tendsto (fun k => pad (pref k x)) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with k hk
  simp [pad,hk]

theorem pad_integral (μ : Measure Ω) [IsFiniteMeasure μ] (f : BoundedContinuousFunction Ω ℝ) :
    Tendsto (fun k => ∫ x, f (pad (pref k x)) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun k => (continuous_pref (fun A : PointSet k => f (pad A))).aestronglyMeasurable)
    (integrable_const _) (fun k => Eventually.of_forall fun x => f.norm_coe_le_norm _) ?_
  exact Eventually.of_forall fun x => (f.continuous.tendsto x).comp (pad_limit x)

theorem pref_ext {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a : ∀ k (g : PointSet k → ℝ), (∫ x, g (pref k x) ∂μ) = ∫ x, g (pref k x) ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact tendsto_nhds_unique ((pad_integral μ f).congr'
    (Eventually.of_forall fun k => a k fun A => f (pad A))) (pad_integral ν f)

def GoodHead (r t k : ℕ) : Set (Joint r) :=
  {x | (fun i => pref k (x i)) ∈ edges r t k}

theorem head_mono (dk : d ≤ k) : GoodHead r t k ⊆ GoodHead r t d := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le dk
  intro x hx
  let A := fun i => pref (d+l) (x i)
  have a : d+l-(univ.biUnion A).card < t := hx
  have e := glue_biUnion (fun i => front l (A i)) (fun i => back d (A i))
  simp only [glue_split] at e
  rw [e,glue_card] at a
  have c : d-(univ.biUnion fun i => front l (A i)).card < t := by
    have := card_finset_fin_le (univ.biUnion fun i => back d (A i))
    omega
  simpa only [A,pref_front] using! c

theorem head_clopen (r t k : ℕ) : IsClopen (GoodHead r t k) := by
  have e : GoodHead r t k = ⋃ A : edges r t k, ⋂ i, (fun x : Joint r => x i) ⁻¹' cyl (A.val i) := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_iInter,Set.mem_preimage,cyl_mem]
    change (fun i => pref k (x i)) ∈ edges r t k ↔ _
    exact ⟨fun h => ⟨⟨_,h⟩,fun _ => rfl⟩,fun ⟨A,h⟩ => (funext h).symm ▸ A.property⟩
  rw [e]
  exact ⟨isClosed_iUnion_of_finite fun A => isClosed_iInter fun i =>
    (cyl_clopen _).isClosed.preimage (continuous_apply _),
    isOpen_iUnion fun A => isOpen_iInter_of_finite fun i =>
    (cyl_clopen _).isOpen.preimage (continuous_apply _)⟩

theorem prefix_law (h : Positive p t P L) (k : ℕ) :
    ∃ ν : ProbabilityMeasure (Joint r), (ν : Measure (Joint r)) (GoodHead r t k)ᶜ = 0 ∧
      ∀ i : Fin r, ∀ (f : PointSet k → ℝ), (∫ x, f (pref k (x i)) ∂(ν : Measure (Joint r))) =
        ∫ x, f (pref k x) ∂marginal p P L i := by
  obtain ⟨ι,I,w,A,l,m,b,y⟩ := finite_coupling h k
  let x := fun j i => pad (A j i)
  let μ := fun j => ENNReal.ofReal (w j) • Measure.dirac (x j)
  let ν := Measure.sum μ
  have pr : IsProbabilityMeasure ν := by
    constructor
    simp only [ν,Measure.sum_apply_of_countable,tsum_fintype,μ,smul_apply,measure_univ,
      smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => l j),m,ENNReal.ofReal_one]
  refine ⟨⟨ν,pr⟩,?_,fun i f => ?_⟩
  · change ν _ = 0
    rw [show ν = Measure.sum μ from rfl,Measure.sum_apply_of_countable,tsum_fintype]
    refine sum_eq_zero fun j _ => ?_
    have a : x j ∈ GoodHead r t k := by simp only [x,GoodHead,Set.mem_ofPred,pref_pad]; exact b j
    simp [μ,Measure.dirac_apply,Set.indicator, a]
  have r' := h.prob i
  have c : Continuous (fun z : Joint r => f (pref k (z i))) :=
    (continuous_pref f).comp (continuous_apply _)
  have u := c.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  rw [integral_any]
  change (∫ z, f (pref k (z i)) ∂Measure.sum μ) = _
  rw [integral_sum_measure u,tsum_fintype]
  simp_rw [← y i,sum_mul]
  rw [sum_comm (s := (univ : Family k))]
  refine sum_congr rfl fun j _ => ?_
  simp [μ,integral_smul_measure,ENNReal.toReal_ofReal (l j),x,mul_ite,ite_mul]
end Critical.Contact
