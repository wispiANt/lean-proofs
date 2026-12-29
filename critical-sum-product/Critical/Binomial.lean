module
public import Critical.Deficit
public import Critical.Statements
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset MeasureTheory ProbabilityTheory Real Filter Topology
namespace Critical
variable {q : ℝ}

theorem sigma_pos (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < σ q :=
  sqrt_pos.mpr (mul_pos hq.1 (sub_pos.mpr hq.2))

theorem sigma_sq (hq : q ∈ Set.Ioo (0 : ℝ) 1) : σ q ^ 2 = q*(1-q) :=
  sq_sqrt (mul_pos hq.1 (sub_pos.mpr hq.2)).le

theorem sigma_compl (q : ℝ) : σ (1-q) = σ q := by simp [σ,mul_comm]

namespace Binomial
open scoped Classical
def law (q : ℝ) (n : ℕ) (f : ℕ → ℝ) : Measure ℝ :=
  ∑ X : PointSet n, ENNReal.ofReal (wt n q X.card) • Measure.dirac (f X.card)

theorem law_apply (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (f : ℕ → ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    law q n f s = ENNReal.ofReal (μ q (univ.filter fun X : PointSet n => f X.card ∈ s)) := by
  classical
  rw [law,sum_apply,μ,ENNReal.ofReal_sum_of_nonneg (fun X _ => (wt_pos hq n X.card).le),
    sum_filter]
  refine sum_congr rfl fun X _ => ?_
  rw [smul_apply,Measure.dirac_apply' _ hs]
  by_cases h : f X.card ∈ s <;> simp [h,wt]

theorem law_prob (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (f : ℕ → ℝ) :
    IsProbabilityMeasure (law q n f) := by
  constructor
  simp [law_apply hq n f MeasurableSet.univ,mass_univ]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def avg (q : ℝ) (n : ℕ) (g : ℕ → E) := ∑ X : PointSet n, wt n q X.card • g X.card

theorem law_integral [CompleteSpace E] (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (f : ℕ → ℝ) (g : ℝ → E) :
    ∫ x, g x ∂law q n f = avg q n (fun a => g (f a)) := by
  rw [law,integral_finsetSum_measure]
  · refine sum_congr rfl fun X _ => ?_
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (wt_pos hq _ _).le]
  intro X _
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem avg_zero (q : ℝ) (g : ℕ → E) : avg q 0 g = g 0 := by
  have e : (univ : Family 0) = {∅} := by ext X; simp only [mem_univ, mem_singleton, true_iff]; exact Subsingleton.elim _ _
  rw [avg,e,sum_singleton]
  simp [wt]

theorem avg_succ (q : ℝ) (n : ℕ) (g : ℕ → E) :
    avg q (n+1) g = (1-q) • avg q n g + q • avg q n (fun a => g (a+1)) := by
  have e := split_family (univ : Family (n+1))
  rw [show absent (univ : Family (n+1)) = univ by ext; simp,
      show present (univ : Family (n+1)) = univ by ext; simp] at e
  have dis : Disjoint ((univ : Family n).image liftSet) (univ.image withLast) := by
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    obtain ⟨B,_,he⟩ := mem_image.mp hy
    exact last_out A (he ▸ (show Fin.last n ∈ withLast B from mem_insert_self _ _))
  unfold avg
  rw [e,sum_union dis,sum_image lift_inj.injOn,sum_image withLast_inj.injOn,smul_sum,smul_sum]
  congr 1
  · refine sum_congr rfl fun X _ => ?_
    rw [liftSet,card_map,smul_smul,wt,wt,Nat.succ_sub (card_finset_fin_le X),pow_succ]
    ring_nf
  · refine sum_congr rfl fun X _ => ?_
    rw [withLast,card_insert_of_notMem (last_out X),liftSet,card_map,smul_smul,
      wt,wt,Nat.succ_sub_succ_eq_sub,pow_succ]
    ring_nf

def stepSum (q : ℝ) (n j : ℕ) := ((j : ℝ)-n*q)/σ q

theorem centered (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x, id x ∂law q 1 (stepSum q 1) = 0 := by
  rw [law_integral hq,avg_succ,avg_zero,avg_zero]
  simp [stepSum]
  ring

theorem normalized (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x, (id ^ 2 : ℝ → ℝ) x ∂law q 1 (stepSum q 1) = 1 := by
  rw [law_integral hq,avg_succ,avg_zero,avg_zero]
  simp [stepSum,div_pow,sigma_sq hq]
  have a := hq.1
  have b := sub_pos.mpr hq.2
  field_simp
  ring

def phase (t x : ℝ) := Complex.exp ((t : ℂ)*x*Complex.I)

theorem phase_add (t x y : ℝ) : phase t (x+y) = phase t x * phase t y := by
  simp [phase, mul_add,add_mul,Complex.exp_add]

theorem avg_mul (q : ℝ) (n : ℕ) (g : ℕ → ℂ) (a : ℂ) :
    avg q n (fun j => g j * a) = avg q n g * a := by
  simp [avg, sum_mul,mul_assoc]

theorem avg_phase (n : ℕ) (q t : ℝ) :
    avg q n (fun j => phase t (stepSum q n j)) =
      (avg q 1 (fun j => phase t (stepSum q 1 j))) ^ n := by
  induction n with
  | zero => simp [avg_zero,phase,stepSum]
  | succ n ih =>
    rw [pow_succ,← ih,avg_succ,avg_succ q 0,avg_zero,avg_zero]
    have e (j : ℕ) : stepSum q (n+1) j = stepSum q n j + stepSum q 1 0 := by
      unfold stepSum; push_cast; ring
    have f (j : ℕ) : stepSum q (n+1) (j+1) = stepSum q n j + stepSum q 1 1 := by
      unfold stepSum; push_cast; ring
    simp_rw [f,e,phase_add,avg_mul]
    rw [mul_add,mul_smul_comm,mul_smul_comm]

def scaled (q : ℝ) (n j : ℕ) := (√n)⁻¹ * stepSum q n j

theorem char_eq (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (t : ℝ) :
    charFun (law q n (scaled q n)) t =
      charFun (law q 1 (stepSum q 1)) ((√n)⁻¹*t) ^ n := by
  rw [charFun_apply_real,charFun_apply_real,law_integral hq,law_integral hq]
  change avg q n (fun j => phase t (scaled q n j)) =
      avg q 1 (fun j => phase ((√n)⁻¹*t) (stepSum q 1 j)) ^ n
  rw [← avg_phase]
  exact congrArg (avg q n) (funext fun j => by simp [phase,scaled]; ring_nf)

def dist (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨law q n (scaled q n), law_prob hq _ _⟩

theorem weak (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (dist hq) atTop (𝓝 (⟨gaussianReal 0 1,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  have := law_prob hq 1 (stepSum q 1)
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have h := tendsto_charFun_inv_sqrt_mul_pow (X := id) (P := law q 1 (stepSum q 1))
    aemeasurable_id (centered hq) (normalized hq) t
  change Tendsto (fun n => charFun (law q n (scaled q n)) t) atTop
    (𝓝 (charFun (gaussianReal 0 1) t))
  simpa [char_eq hq,charFun_gaussianReal,neg_div] using h

end Binomial
end Critical
