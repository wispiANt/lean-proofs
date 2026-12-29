module
public import Critical.Certificate
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

abbrev Ω := ℕ → Bool
def coin (a : ℝ) := bernoulliMeasure false true (Set.projIcc 0 1 zero_le_one a)
def law (a : ℝ) : Measure Ω := Measure.infinitePi fun _ => coin a

instance (a : ℝ) : IsProbabilityMeasure (coin a) := by unfold coin; infer_instance
instance (a : ℝ) : IsProbabilityMeasure (law a) := by unfold law; infer_instance

def pref (k : ℕ) (x : Ω) : PointSet k := univ.filter fun j => x j = true
def cyl (A : PointSet k) : Set Ω := pref k ⁻¹' {A}

@[simp] theorem pref_mem (x : Ω) (i : Fin k) : i ∈ pref k x ↔ x i = true := by simp [pref]
@[simp] theorem cyl_mem (x : Ω) (A : PointSet k) : x ∈ cyl A ↔ pref k x = A := Iff.rfl

theorem cyl_eq (A : PointSet k) :
    cyl A = ⋂ i : Fin k, {x : Ω | x i = decide (i ∈ A)} := by
  ext x
  simp only [cyl_mem,Set.mem_iInter,Set.mem_ofPred,Finset.ext_iff,pref_mem]
  apply forall_congr'
  intro i
  cases x i <;> simp

theorem cyl_clopen (A : PointSet k) : IsClopen (cyl A) := by
  rw [cyl_eq]
  exact ⟨isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const,
    isOpen_iInter_of_finite fun i => (isOpen_discrete ({decide (i ∈ A)} : Set Bool)).preimage (show Continuous (fun x : Ω => x i) from continuous_apply _)⟩

theorem pref_meas (k : ℕ) : Measurable (pref k) :=
  measurable_to_countable fun x => (cyl_clopen (pref k x)).isClosed.measurableSet

theorem coin_mass (ha : a ∈ Set.Ioo (0:ℝ) 1) (b : Bool) :
    (coin a).real {b} = if b then 1-a else a := by
  have w : (Set.projIcc 0 1 zero_le_one a : ℝ) = a := by
    simp [Set.projIcc,ha.1.le,ha.2.le]
  unfold coin
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  cases b <;> simp [w]
  simp [Set.projIcc,sub_nonneg.mpr ha.2.le,sub_le_self (1:ℝ) ha.1.le]

theorem cyl_mass (ha : a ∈ Set.Ioo (0:ℝ) 1) (A : PointSet k) :
    (law a).real (cyl A) = atomMass (1-a) A := by
  let f := fun n => if h : n < k then decide ((⟨n,h⟩ : Fin k) ∈ A) else false
  have e : cyl A = Set.pi (↑(univ.map (Fin.valEmbedding (n := k))) : Set ℕ) (fun n => {f n}) := by
    rw [cyl_eq]
    ext x
    simp only [Set.mem_iInter,Set.mem_ofPred,Set.mem_pi,mem_coe,Finset.mem_map,Set.mem_singleton_iff]
    constructor
    · rintro h _ ⟨i,_,rfl⟩
      simpa [f] using h i
    intro h i
    simpa [f] using h i.val ⟨i,mem_univ _,rfl⟩
  rw [e,measureReal_def,law,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod,prod_map]
  have w (i : Fin k) : (coin a {f (Fin.valEmbedding i)}).toReal = if i ∈ A then 1-a else a := by
    change (coin a).real _ = _
    rw [coin_mass ha]; simp [f]
  simp only [w,prod_ite,prod_const,show univ.filter (fun i => i ∈ A) = A by ext; simp,
    show univ.filter (fun i => i ∉ A) = Aᶜ by ext; simp,card_compl,Fintype.card_fin,atomMass,sub_sub_cancel]

theorem pref_front (x : Ω) (k l : ℕ) : front l (pref (k+l) x) = pref k x := by
  ext i; simp [front]
end Critical.Contact
