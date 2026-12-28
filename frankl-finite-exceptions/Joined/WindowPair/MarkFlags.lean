module

public import Joined.WindowMerge.ContinuousTwoEdge
public import Joined.WindowPair.Exclusive
public import Joined.WindowPair.FlagSum

@[expose] public section

/-! Step (2) of 17.2. A product of rare marks is a mixture over the sets of flagged slots:
each slot is flagged with probability `P` and the marks off the flagged slots are empty. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators ENNReal

section Weights
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability that the flagged slots are `F`. -/
noncomputable def flagWeight (P : ℝ) (F : Finset ι) : ℝ :=
  P^F.card*(1-P)^(Fintype.card ι-F.card)

theorem flagWeight_nonneg {P : ℝ} (h₀ : 0 ≤ P) (h₁ : P ≤ 1) (F : Finset ι) :
    0 ≤ flagWeight P F := mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (by linarith) _)

private theorem flagWeight_prod (P : ℝ) (F : Finset ι) :
    flagWeight P F = (∏ _i ∈ F, P)*∏ _i ∈ univ \ F, (1-P) := by
  rw [prod_const,prod_const,card_sdiff_of_subset (subset_univ F),card_univ]; rfl

theorem flagWeight_flags {P : ℝ} (h₀ : 0 ≤ P) (h₁ : P ≤ 1) :
    Flags (flagWeight (ι := ι) P) P where
  nonneg := flagWeight_nonneg h₀ h₁
  sum := by
    simp only [flagWeight_prod]
    rw [← powerset_univ,← prod_add]; simp
  mean := by
    have h (i : ι) : (∑ F : Finset ι, if i ∈ F then flagWeight P F else 0) = P := by
      have e := prod_add (fun _ : ι => P) (fun j => if j = i then 0 else 1-P) univ
      have e₁ : (∏ j : ι, (P+if j = i then 0 else 1-P)) = P := by
        rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]; simp
      rw [e₁,powerset_univ] at e
      refine Eq.trans ?_ e.symm
      refine sum_congr rfl fun F _ => ?_
      split_ifs with hF
      · rw [flagWeight_prod]; congr 1
        refine prod_congr rfl fun j hj => ?_
        rw [ite_eq_right]; rintro rfl; exact (mem_sdiff.mp hj).2 hF
      · rw [prod_eq_zero (i := i) (s := univ \ F) (by simp [hF]) (by simp)]; simp
    refine le_of_eq ?_
    calc ∑ F, flagWeight P F*F.card
        = ∑ F : Finset ι, ∑ i : ι, if i ∈ F then flagWeight P F else 0 :=
          sum_congr rfl fun F _ => by
            rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
      _ = ∑ i : ι, P := by rw [sum_comm]; exact sum_congr rfl fun i _ => h i
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
end Weights

section Expansion
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

/-- The marks given that the flagged slots are `F`. -/
noncomputable def flaggedLaw (ν : ι → Measure X) (x₀ : X) (F : Finset ι) : Measure (ι → X) :=
  Measure.pi fun i => if i ∈ F then ν i else Measure.dirac x₀

instance flagged_one (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] (x₀ : X)
    (F : Finset ι) (i : ι) :
    IsProbabilityMeasure (if i ∈ F then ν i else Measure.dirac x₀) := by
  split_ifs <;> infer_instance

instance (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] (x₀ : X) (F : Finset ι) :
    IsProbabilityMeasure (flaggedLaw ν x₀ F) := by unfold flaggedLaw; infer_instance

theorem pi_flags {P : ℝ} (h₀ : 0 ≤ P) (h₁ : P ≤ 1) (ν : ι → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)] (x₀ : X) :
    Measure.pi (fun i => ENNReal.ofReal P • ν i+ENNReal.ofReal (1-P) • Measure.dirac x₀) =
      ∑ F : Finset ι, ENNReal.ofReal (flagWeight P F) • flaggedLaw ν x₀ F := by
  have hp : ENNReal.ofReal P+ENNReal.ofReal (1-P) = 1 := by
    rw [← ENNReal.ofReal_add h₀ (by linarith)]; simp
  haveI (i : ι) : IsProbabilityMeasure
      (ENNReal.ofReal P • ν i+ENNReal.ofReal (1-P) • Measure.dirac x₀) := ⟨by simpa using hp⟩
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.add_apply,smul_eq_mul]
  rw [prod_add,powerset_univ]
  refine sum_congr rfl fun F _ => ?_
  rw [flaggedLaw,Measure.pi_pi,prod_mul_distrib,prod_mul_distrib,flagWeight_prod,
    ENNReal.ofReal_mul (prod_nonneg fun _ _ => h₀),ENNReal.ofReal_prod_of_nonneg fun _ _ => h₀,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => by linarith,
    ← prod_sdiff (subset_univ F) (f := fun i => (if i ∈ F then ν i else Measure.dirac x₀) (s i))]
  have e₁ : ∏ i ∈ F, (if i ∈ F then ν i else Measure.dirac x₀) (s i) = ∏ i ∈ F, ν i (s i) :=
    prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  have e₂ : ∏ i ∈ univ \ F, (if i ∈ F then ν i else Measure.dirac x₀) (s i) =
      ∏ i ∈ univ \ F, Measure.dirac x₀ (s i) :=
    prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.mp hi).2]
  rw [e₁,e₂]
  ring

theorem integral_flags {P : ℝ} (h₀ : 0 ≤ P) (h₁ : P ≤ 1) (ν : ι → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)] (x₀ : X) {h : (ι → X) → ℝ} (hh : Measurable h) {B : ℝ}
    (hB : ∀ x, |h x| ≤ B) :
    (∫ x, h x ∂Measure.pi
        fun i => ENNReal.ofReal P • ν i+ENNReal.ofReal (1-P) • Measure.dirac x₀) =
      ∑ F : Finset ι, flagWeight P F*∫ x, h x ∂flaggedLaw ν x₀ F := by
  rw [pi_flags h₀ h₁,integral_finsetSum_measure]
  · refine sum_congr rfl fun F _ => ?_
    rw [integral_smul_measure,ENNReal.toReal_ofReal (flagWeight_nonneg h₀ h₁ F),smul_eq_mul]
  · exact fun F _ => (integrable_of_abs_le hh hB).smul_measure ENNReal.ofReal_ne_top

theorem flagged_off (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] [MeasurableSingletonClass X]
    (x₀ : X) (F : Finset ι) : ∀ᵐ x ∂flaggedLaw ν x₀ F, ∀ i ∉ F, x i = x₀ := by
  rw [ae_all_iff]
  intro i
  by_cases hi : i ∈ F
  · exact Filter.Eventually.of_forall fun x h => absurd hi h
  have h := (measurePreserving_eval
    (fun i => if i ∈ F then ν i else Measure.dirac x₀) i).quasiMeasurePreserving.ae
      (p := fun y => y = x₀) (by rw [ite_eq_right hi]; simp)
  filter_upwards [h] with x hx _
  exact hx
end Expansion

/-- Private thinning of the marks of one edge. -/
theorem twoEdge_thin {p q u P : ℝ} (hP : 0 < P) (hP₁ : P ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 0 ≤ u) (h : p*u+q*u ≤ P) :
    continuousTwoEdgeLaw p q u u =
      ENNReal.ofReal P • continuousTwoEdgeLaw (p/P) (q/P) u u+
        ENNReal.ofReal (1-P) • Measure.dirac (u+1,u+1) := by
  have h₁ : 0 ≤ 1-p/P*u-q/P*u := by
    have : p/P*u+q/P*u = (p*u+q*u)/P := by ring
    have := (div_le_one hP).mpr h; linarith
  unfold continuousTwoEdgeLaw scaleContinuousMarks
  simp only [smul_add,smul_smul,← ENNReal.ofReal_mul hP.le]
  rw [mul_div_cancel₀ _ hP.ne',mul_div_cancel₀ _ hP.ne',
    add_assoc _ (ENNReal.ofReal (P*(1-p/P*u-q/P*u)) • _),← add_smul,
    ← ENNReal.ofReal_add (mul_nonneg hP.le h₁) (by linarith)]
  congr 3
  field_simp
  ring

end WindowPair
