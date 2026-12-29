module
public import Critical.Product
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset MeasureTheory Real
namespace Critical.Cert
variable {r k : ℕ} {q ε : ℝ}

def cut (U : Family k) (f : PointSet k → ℝ) (z : ℝ) := U.filter fun A => z ≤ min (f A) 1

theorem cut_int (hq : q ∈ Set.Ioo (0:ℝ) 1) (U : Family k) (f : PointSet k → ℝ) :
    IntervalIntegrable (fun z => μ q (cut U f z)) volume 0 1 := by
  apply Antitone.intervalIntegrable
  intro x y h
  apply mass_mono hq
  intro A ha
  obtain ⟨a,b⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨a,h.trans b⟩

theorem cut_mean (hq : q ∈ Set.Ioo (0:ℝ) 1) (U : Family k) (f : PointSet k → ℝ)
    (h : ∀ A ∈ U, 0 ≤ f A) :
    (∫ z in (0:ℝ)..1, μ q (cut U f z)) = ∑ A ∈ U, atomMass q A * min (f A) 1 := by
  let g := fun (A : PointSet k) => Set.indicator {z : ℝ | z ≤ min (f A) 1} (fun _ => atomMass q A)
  have e (z) : μ q (cut U f z) = ∑ A ∈ U, g A z := by
    simp [μ,cut,g,atomMass,sum_filter,Set.indicator]
    exact sum_congr rfl fun A _ => by split <;> rfl
  have a (A : PointSet k) (_ : A ∈ U) : IntervalIntegrable (g A) volume 0 1 := by
    apply Antitone.intervalIntegrable
    intro x y l
    simp only [g,Set.indicator,Set.mem_ofPred_eq]
    split <;> split
    · exact le_rfl
    · linarith
    · exact (wt_pos hq k A.card).le
    exact le_rfl
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum a]
  refine sum_congr rfl fun A ha => ?_
  unfold g
  rw [intervalIntegral.integral_indicator (show min (f A) 1 ∈ Set.Icc (0:ℝ) 1 from
    ⟨le_min (h A ha) zero_le_one,min_le_right _ _⟩),intervalIntegral.integral_const,smul_eq_mul]
  ring

def big (ε : ℝ) (f : PointSet k → ℝ) : Family k := univ.filter fun A => ε < f A
def smallMass (q ε : ℝ) (f : PointSet k → ℝ) := ∑ A ∈ (big ε f)ᶜ, atomMass q A * f A
def deficitMass (q ε : ℝ) (f : PointSet k → ℝ) := ∑ A ∈ big ε f, atomMass q A * (1-f A)
def deviation (q ε : ℝ) (f : PointSet k → ℝ) :=
  ∑ A, atomMass q A * |f A - if A ∈ big ε f then 1 else 0|

@[simp] theorem big_mem (f : PointSet k → ℝ) (A : PointSet k) : A ∈ big ε f ↔ ε < f A := by
  simp [big]

theorem mass_data (hq : q ∈ Set.Ioo (0:ℝ) 1) (he : 0 < ε) {f : PointSet k → ℝ}
    (h : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) :
    let b := μ q (big ε f)
    let l := smallMass q ε f
    let e := deficitMass q ε f
    0 ≤ l ∧ l ≤ ε ∧ 0 ≤ e ∧ b+l ≤ 1 ∧
    avg (1-q) f = b+l-e ∧ deviation q ε f = l+e := by
  have w (A : PointSet k) : 0 < atomMass q A := wt_pos hq _ _
  have z : smallMass q ε f ≤ (1-μ q (big ε f))*ε := by
    have a : μ q (big ε f) + μ q (big ε f)ᶜ = 1 := by
      rw [μ,μ,sum_add_sum_compl]; exact mass_univ _ _
    rw [show 1-μ q (big ε f) = μ q (big ε f)ᶜ by linarith,μ,sum_mul]
    exact sum_le_sum fun A ha => mul_le_mul_of_nonneg_left
      (le_of_not_gt (fun g => mem_compl.mp ha ((big_mem _ _).mpr g))) (w A).le
  have b := mass_mem hq (big ε f)
  refine ⟨sum_nonneg (fun A _ => mul_nonneg (w A).le (h A).1),
    z.trans (mul_le_of_le_one_left he.le (by linarith [b.1])),
    sum_nonneg (fun A _ => mul_nonneg (w A).le (sub_nonneg.mpr (h A).2)),?_,?_,?_⟩
  · have u : smallMass q ε f ≤ μ q (big ε f)ᶜ :=
      sum_le_sum fun A _ => mul_le_of_le_one_right (w A).le (h A).2
    have a : μ q (big ε f) + μ q (big ε f)ᶜ = 1 := by
      rw [μ,μ,sum_add_sum_compl]; exact mass_univ _ _
    linarith
  · rw [avg,sub_sub_cancel,← sum_add_sum_compl (big ε f)]
    unfold deficitMass smallMass
    simp only [mul_sub,mul_one,sum_sub_distrib]
    change _ = (∑ A ∈ big ε f, atomMass q A) + _ - _
    ring
  rw [deviation,← sum_add_sum_compl (big ε f),add_comm]
  congr 1
  · refine sum_congr rfl fun A ha => ?_
    rw [ite_eq_right (mem_compl.mp ha),sub_zero,abs_of_nonneg (h A).1]
  refine sum_congr rfl fun A ha => ?_
  rw [ite_eq_left ha,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h A).2)]
end Critical.Cert
