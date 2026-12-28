module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic
public import Joined.ChernoffRate
public import Joined.TailArithmetic

@[expose] public section

universe u v w

open Finset
open scoped BigOperators

namespace WindowSlices

/-- Count of the successes in a vector of indicator outcomes. -/
def indicatorCount {n : ℕ} (a : Fin n → Bool) : ℝ := ∑ i, if a i then 1 else 0

/-- Product law of independent indicators with success probabilities p. -/
def indicatorWeight {n : ℕ} (p : Fin n → ℝ) (a : Fin n → Bool) : ℝ :=
  ∏ i, if a i then p i else 1 - p i

open Classical in
/-- The probability of an event on the number of successes. -/
noncomputable def indicatorProb {n : ℕ} (p : Fin n → ℝ) (P : ℝ → Prop) : ℝ :=
  ∑ a : Fin n → Bool, if P (indicatorCount a) then indicatorWeight p a else 0

private theorem indicatorWeight_nonneg {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (a : Fin n → Bool) :
    0 ≤ indicatorWeight p a := by
  apply prod_nonneg
  intro i _
  split_ifs
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

private theorem indicatorWeight_sum {n : ℕ} (p : Fin n → ℝ) :
    (∑ a : Fin n → Bool, indicatorWeight p a) = 1 := by
  unfold indicatorWeight
  rw [← Fintype.prod_sum (f := fun i (b : Bool) => if b then p i else 1 - p i)]
  simp

private theorem indicatorProb_le_one {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (P : ℝ → Prop) : indicatorProb p P ≤ 1 := by
  classical
  unfold indicatorProb
  rw [← indicatorWeight_sum p]
  refine sum_le_sum fun a _ => ?_
  split_ifs
  · rfl
  · exact indicatorWeight_nonneg hp a

private theorem indicator_mgf {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (∑ a : Fin n → Bool, indicatorWeight p a * Real.exp (t * indicatorCount a)) ≤
       Real.exp ((∑ i, p i) * (Real.exp t - 1)) := by
  have hmgf (a : Fin n → Bool) : indicatorWeight p a * Real.exp (t * indicatorCount a) =
      ∏ i, (if a i then p i * Real.exp t else 1 - p i) := by
    unfold indicatorWeight indicatorCount
    rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    cases a i <;> simp
  simp_rw [hmgf]
  rw [← Fintype.prod_sum (f := fun i (b : Bool) => if b then p i * Real.exp t else 1 - p i)]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  rw [sum_mul, Real.exp_sum]
  apply prod_le_prod₀
  · intro i _
    exact add_nonneg (mul_nonneg (hp i).1 (Real.exp_pos _).le) (sub_nonneg.mpr (hp i).2)
  · intro i _
    calc
      _ = p i * (Real.exp t - 1) + 1 := by ring
      _ ≤ _ := Real.add_one_le_exp _

private theorem indicator_markov {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (P : ℝ → Prop) {t b : ℝ}
    (h : ∀ y, P y → t * b ≤ t * y) :
    indicatorProb p P ≤ Real.exp ((∑ i, p i) * (Real.exp t - 1) - t * b) := by
  classical
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), indicatorProb, sum_mul]
  apply le_trans ?_ (indicator_mgf hp t)
  apply sum_le_sum
  intro a _
  by_cases ha : P (indicatorCount a)
  · rw [ite_eq_left ha]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h _ ha)) (indicatorWeight_nonneg hp a)
  · simp only [ite_eq_right ha, zero_mul]
    exact mul_nonneg (indicatorWeight_nonneg hp a) (Real.exp_pos _).le

/-- Additive Chernoff bounds for sums of independent indicators in paper 2.1. -/
theorem independent_indicator_chernoff {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {y : ℝ} (hy : 0 ≤ y) :
    let μ := ∑ i, p i
    indicatorProb p (fun v => μ + y ≤ v) ≤ Real.exp (-(y ^ 2 / (2 * μ + 2 * y / 3))) ∧
    indicatorProb p (fun v => v ≤ μ - y) ≤ Real.exp (-(y ^ 2 / (2 * μ))) := by
  classical
  let μ := ∑ i, p i
  have hμ : 0 ≤ μ := sum_nonneg fun i _ => (hp i).1
  change indicatorProb p (fun v => μ + y ≤ v) ≤ _ ∧ indicatorProb p (fun v => v ≤ μ - y) ≤ _
  by_cases hμ' : μ = 0
  · by_cases hy0 : y = 0
    · subst y
      constructor
      · simpa using indicatorProb_le_one hp (fun v => μ + 0 ≤ v)
      · simpa using indicatorProb_le_one hp (fun v => v ≤ μ - 0)
    have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    have hp0 (i : Fin n) : p i = 0 := by
      have hle := single_le_sum (fun j (_ : j ∈ univ) => (hp j).1) (mem_univ i)
      exact le_antisymm (show p i ≤ 0 from hμ' ▸ hle) (hp i).1
    have hprob0 : indicatorProb p (fun v => μ + y ≤ v) = 0 := by
      unfold indicatorProb
      apply sum_eq_zero
      intro a _
      by_cases ha : μ + y ≤ indicatorCount a
      · have htrue : ∃ i, a i = true := by
          by_contra! h
          have hf (i : Fin n) : a i = false := Bool.eq_false_iff.mpr (h i)
          have hz : indicatorCount a = 0 := by simp [indicatorCount,hf]
          rw [hμ',zero_add,hz] at ha
          exact hy'.not_ge ha
        obtain ⟨i,hi⟩ := htrue
        rw [ite_eq_left ha, indicatorWeight]
        exact prod_eq_zero (mem_univ i) (by simp [hi,hp0 i])
      · exact ite_eq_right ha
    constructor
    · rw [hprob0]
      positivity
    · change indicatorProb p (fun v => v ≤ μ - y) ≤ Real.exp (-(y ^ 2 / (2 * μ)))
      simp only [hμ', mul_zero, div_zero, neg_zero, Real.exp_zero]
      exact indicatorProb_le_one hp _
  have hpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ')
  obtain ⟨t, ht, ht'⟩ := chernoff_parameter_upper hpos hy
  obtain ⟨s, hs, hs'⟩ := chernoff_parameter_lower hpos hy
  exact ⟨(indicator_markov hp _ (fun _ h => mul_le_mul_of_nonneg_left h ht)).trans
      (Real.exp_le_exp.mpr ht'),
    (indicator_markov hp _ (fun _ h => mul_le_mul_of_nonpos_left h hs)).trans
      (Real.exp_le_exp.mpr hs')⟩

private theorem indicatorProb_mono {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) {P Q : ℝ → Prop}
    (h : ∀ v, 0 ≤ v → P v → Q v) : indicatorProb p P ≤ indicatorProb p Q := by
  classical
  unfold indicatorProb
  apply sum_le_sum
  intro a _
  have hv : 0 ≤ indicatorCount a := sum_nonneg fun j _ => by split_ifs <;> norm_num
  by_cases ha : P (indicatorCount a)
  · rw [ite_eq_left ha, ite_eq_left (h _ hv ha)]
  · rw [ite_eq_right ha]
    split_ifs
    · exact indicatorWeight_nonneg hp a
    · rfl

private theorem indicatorProb_or_le {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (P Q : ℝ → Prop) :
    indicatorProb p (fun v => P v ∨ Q v) ≤ indicatorProb p P + indicatorProb p Q := by
  classical
  unfold indicatorProb
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have ha := indicatorWeight_nonneg hp a
  by_cases hP : P (indicatorCount a) <;> by_cases hQ : Q (indicatorCount a) <;> simp [hP,hQ,ha]

/-- Square-root Chernoff tail for sums of independent indicators in §2.1. -/
theorem independent_indicator_sqrt_tail {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (hx : 0 ≤ x) :
    indicatorProb p (fun v => x ≤ |Real.sqrt v - Real.sqrt (∑ j, p j)|) ≤
      2 * Real.exp (-(x ^ 2 / 2)) := by
  classical
  let μ := ∑ j, p j
  have hμ : 0 ≤ μ := sum_nonneg fun j _ => (hp j).1
  have hs := Real.sqrt_nonneg μ
  have hs2 := Real.sq_sqrt hμ
  let yu := 2 * x * Real.sqrt μ + x ^ 2
  have hu : indicatorProb p (fun v => x ≤ Real.sqrt v - Real.sqrt μ) ≤
      Real.exp (-(x ^ 2 / 2)) := by
    apply (indicatorProb_mono hp (Q := fun v => μ + yu ≤ v) ?_).trans
    · exact (independent_indicator_chernoff hp (y := yu) (by unfold yu; positivity)).1.trans
        (Real.exp_le_exp.mpr (neg_le_neg (sqrt_upper_rate hμ hx)))
    · intro v hv h
      have hh := pow_le_pow_left₀ (add_nonneg hs hx)
        (show Real.sqrt μ + x ≤ Real.sqrt v by linarith) 2
      rw [Real.sq_sqrt hv] at hh
      dsimp only [yu]
      nlinarith
  have hl : indicatorProb p (fun v => x ≤ Real.sqrt μ - Real.sqrt v) ≤
      Real.exp (-(x ^ 2 / 2)) := by
    by_cases hxμ : x ≤ Real.sqrt μ
    · let yl := 2 * x * Real.sqrt μ - x ^ 2
      have hyl : 0 ≤ yl := by unfold yl; nlinarith [mul_nonneg hx (sub_nonneg.mpr hxμ)]
      apply (indicatorProb_mono hp (Q := fun v => v ≤ μ - yl) ?_).trans
      · exact (independent_indicator_chernoff hp hyl).2.trans
          (Real.exp_le_exp.mpr (neg_le_neg (sqrt_lower_rate hx hxμ)))
      · intro v hv h
        have hh := pow_le_pow_left₀ (Real.sqrt_nonneg v)
          (show Real.sqrt v ≤ Real.sqrt μ - x by linarith) 2
        rw [Real.sq_sqrt hv] at hh
        dsimp only [yl]
        nlinarith
    · have hfalse (v : ℝ) : ¬x ≤ Real.sqrt μ - Real.sqrt v :=
        fun h => hxμ (h.trans (sub_le_self _ (Real.sqrt_nonneg _)))
      simp [indicatorProb, hfalse, (Real.exp_pos _).le]
  have hsub := indicatorProb_mono hp
    (P := fun v => x ≤ |Real.sqrt v - Real.sqrt μ|)
    (Q := fun v => x ≤ Real.sqrt v - Real.sqrt μ ∨ x ≤ Real.sqrt μ - Real.sqrt v)
    (fun _ _ h => by simpa only [le_abs, neg_sub] using h)
  exact hsub.trans ((indicatorProb_or_le hp _ _).trans (by linarith))

end WindowSlices
