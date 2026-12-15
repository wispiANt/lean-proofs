module

public import BollobasScott.RankFourFull.Slice

@[expose] public section

namespace BollobasScott.RankFour.Full.Mix
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {ι E : Type} [Fintype ι] [DecidableEq ι]
variable {μ u : State ι → ℝ} {S : Finset E} {A : E → Finset ι} {w b : E → ℝ}

def Allowed (μ u : State ι → ℝ) (a : Finset ι) (p : ℝ) :=
  a.card = 1 ∧ p = 0 ∨ Top μ u a p 3

lemma Allowed.nn {a : Finset ι} {p : ℝ} (t : Allowed μ u a p) : 0 ≤ p :=
  t.elim (fun h => h.2.ge) (fun h => zero_le_one.trans h.2.1)

/-- The norm argument needs the signs of the individual correlations, so
that every smaller support inherits the sign needed for the constant term. -/
theorem mixed_norm (h : Fixed u μ) (mono : ∀ i s, 0 ≤ deriv i u s)
    (hw : 0 ≤ w) (d : Distinct S A)
    (typ : ∀ e ∈ S, Allowed μ u (A e) (b e))
    (sign : ∀ e ∈ S, 0 ≤ dot μ u (chi (A e))) :
    moment μ (poly S A w) ≤ (N S w + 8/5*(√(moment μ u)*mass S b w))^2 := by
  have ne (e) (he : e ∈ S) : (A e).Nonempty := by
    apply card_pos.mp
    rcases typ e he with t|t <;> rw [t.1] <;> decide
  have hf (e) (he : e ∈ S) : 0 ≤ fee (8/5) (moment μ u) b e :=
    mul_nonneg (by positivity) (typ e he).nn
  rw [← fee_sum]
  apply engine h ne hf hw
  intro T sub y hy hn j _ ih
  have sub' : touch T A j ⊆ S := (filter_subset _ _).trans sub
  have mem (e) (he : e ∈ touch T A j) : j ∈ A e := (mem_filter.mp he).2
  have t' (e) (he : e ∈ touch T A j) :
      cut A j e = ∅ ∧ b e = 0 ∨ Top μ u (cut A j e) (b e) 2 := by
    rcases typ e (sub' he) with t|t
    · exact Or.inl ⟨card_eq_zero.mp (by rw [cut,card_erase_of_mem (mem e he),t.1]),t.2⟩
    · exact Or.inr (t.cut_top (mem e he))
  have cap (e) (he : e ∈ touch T A j) (nz : cut A j e ≠ ∅) :
      biases (score μ u) j ≤ b e := by
    rcases typ e (sub' he) with t|t
    · exact False.elim (nz (card_eq_zero.mp (by rw [cut,card_erase_of_mem (mem e he),t.1])))
    · exact t.2.2 _ (mem e he)
  have hg : 0 ≤ dot μ u (poly (rest T A j) A y) := by
    rw [dot_poly]
    exact sum_nonneg fun e he => mul_nonneg (hy e) (sign e (sub (mem_filter.mp he).1))
  have est := slice h mono hy (cut_distinct d sub' mem) t' (Bpos μ u j) cap hg
    (add_nonneg (N_nn _ _) (mass_nn (fun e _ => hy e)
        (fun e he => hf e (sub (mem_filter.mp he).1)))) ih
  exact local_step j (Or.inr ⟨rfl,rfl⟩) hy (fun e he => (typ e (sub he)).nn) hn est.1 est.2

/-- Dimension-independent mixed moment for arbitrary nonnegative coefficients.
No sign assumption is imposed on the singleton or triple correlations. -/
theorem mixed (h : Fixed u μ) (mono : ∀ i s, 0 ≤ deriv i u s)
    (hw : 0 ≤ w) (d : Distinct S A) (typ : ∀ e ∈ S, Allowed μ u (A e) (b e)) :
    dot μ u (poly S A w) ≤
      √(moment μ u)*N S w + 8/5 * moment μ u * mass S b w := by
  classical
  let T := S.filter fun e => 0 ≤ dot μ u (chi (A e))
  have sub : T ⊆ S := filter_subset _ _
  have small := mixed_norm (S := T) h mono hw
    (fun e he f hf => d e (sub he) f (sub hf))
    (fun e he => typ e (sub he)) (fun e he => (mem_filter.mp he).2)
  have gain : dot μ u (poly S A w) ≤ dot μ u (poly T A w) := by
    rw [dot_poly,dot_poly,show T = _ from rfl, sum_filter]
    refine sum_le_sum fun e _ => ?_
    split
    · exact le_rfl
    next neg => exact mul_nonpos_of_nonneg_of_nonpos (hw e) (not_le.mp neg).le
  have n : N T w ≤ N S w :=
    Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _)
  have m : mass T b w ≤ mass S b w :=
    sum_le_sum_of_subset_of_nonneg sub fun e he _ => mul_nonneg (hw e) (typ e he).nn
  have p : 0 ≤ mass T b w :=
    mass_nn (fun e _ => hw e) fun e he => (typ e (sub he)).nn
  calc
    _ ≤ dot μ u (poly T A w) := gain
    _ ≤ √(moment μ u)*(N T w + 8/5*(√(moment μ u)*mass T b w)) := by
      have := N_nn T w
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt h.pos.le]
      exact (dot_cs h.nn _ _).trans (mul_le_mul_of_nonneg_left small h.pos.le)
    _ = √(moment μ u)*N T w + 8/5 * moment μ u * mass T b w := by
      linarith only [congrArg (fun t => t * mass T b w) (Real.sq_sqrt h.pos.le)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left n (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left m (mul_nonneg (by norm_num) h.pos.le))

end
end BollobasScott.RankFour.Full.Mix
