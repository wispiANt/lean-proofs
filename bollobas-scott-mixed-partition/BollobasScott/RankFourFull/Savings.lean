module

public import BollobasScott.RankFourFull.Columns

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {μ u : State ι → ℝ}

def spinSum (a : Finset ι) (s : State ι) := ∑ i ∈ a, spin i s
def pairSum (a : Finset ι) (s : State ι) := (spinSum a s ^ 2 - a.card) / 2

/-- Signed witnessCorrection from the witness inequalities. -/
def witnessCorrection (a : Finset ι) (u : State ι → ℝ) (s : State ι) :=
  (if a.card = 2 then (26:ℝ)/100 else 0) * (pairSum a s - u s^2) -
  (if a.card = 2 then (186:ℝ)/100 else if a.card = 1 then 27/10 else 0) *
    (spinSum a s * u s + a.card * u s^2)

theorem Fixed.witnessCorrection_nonpos (h : Fixed u μ) (mono : ∀ i s, 0 ≤ deriv i u s)
    {a : Finset ι} (hc : a.card ≤ 2) : mean μ (witnessCorrection a u) ≤ 0 := by
  rcases (show a.card = 0 ∨ a.card = 1 ∨ a.card = 2 from by omega) with e|e|e
  · norm_num [mean,witnessCorrection,e]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    have id : mean μ (witnessCorrection {i} u) = -(27/10)*(cov μ u i + moment μ u) := by
      simp only [mean,witnessCorrection,cov,moment,spinSum,card_singleton,Nat.cast_one,
        sum_singleton,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by norm_num; ring
    rw [id]
    linarith only [h.floor mono i]
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp e
  have q (s : State ι) : pairSum {i,j} s = spin i s * spin j s := by
    simp [pairSum,spinSum,ij]
    linarith only [spin_sq i s,spin_sq j s]
  have id : mean μ (witnessCorrection {i,j} u) =
      26/100*(pair μ i j - moment μ u) - 186/100*(cov μ u i + cov μ u j + 2*moment μ u) := by
    simp only [mean,witnessCorrection,cov,moment,pair,e,q,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp [spinSum,ij]; ring
  rw [id]
  linarith only [(h.double mono ij).1,h.floor mono i,h.floor mono j]

def saving (v b : ℝ) := max (295/1000)
  (max (313/1000-2/5*(b-16/5*v)) (16/25+8*(2*v/(16/25)-b)))

lemma mean_mono (h : Fixed u μ) {f g : State ι → ℝ} (le : ∀ s, f s ≤ g s) :
    mean μ f ≤ mean μ g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (le s) (h.nn s)

lemma mean_affine (h : Fixed u μ) (b : State ι → ℝ) (c d t : ℝ) :
    mean μ (fun s => c + d*b s + t*u s^2) = c + d*mean μ b + t*moment μ u := by
  conv_rhs => lhs; lhs; rw [← one_mul c,← h.mass,sum_mul]
  simp only [mean,moment,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem Fixed.saving_le (h : Fixed u μ) (b : State ι → ℝ) :
    saving (moment μ u) (mean μ b) ≤ mean μ (fun s => saving (u s^2) (b s)) := by
  apply max_le
  · have id := mean_affine h b (295/1000) 0 0
    simp only [zero_mul,add_zero] at id
    rw [← id]
    exact mean_mono h fun s => le_max_left _ _
  apply max_le
  · have id := mean_affine h b (313/1000) (-(2/5)) (2/5*(16/5))
    refine le_trans (le_of_eq (by rw [id]; ring)) (mean_mono h ?_)
    intro s
    exact le_trans (le_of_eq (by ring)) (le_trans (le_max_left _ _) (le_max_right _ _))
  · have id := mean_affine h b (16/25) (-8) (8*2/(16/25))
    refine le_trans (le_of_eq (by rw [id]; ring)) (mean_mono h ?_)
    intro s
    exact le_trans (le_of_eq (by ring)) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- From the pointwise oriented inequalities to the expected credit of a
single witness. No independence or detailed balance is used. -/
theorem Fixed.witness_credit (h : Fixed u μ) (sym : ∀ s, μ (reverse s) = μ s)
    (mono : ∀ i s, 0 ≤ deriv i u s) {a : Finset ι} (hc : a.card ≤ 2)
    {b cost : State ι → ℝ}
    (pt : ∀ s, saving (u s^2) (b s) ≤
      1+b s - (cost s + cost (reverse s))/2 + witnessCorrection a u s) :
    saving (moment μ u) (mean μ b) ≤ 1 + mean μ b - mean μ cost := by
  have p := (h.saving_le b).trans (mean_mono h pt)
  have c := h.witnessCorrection_nonpos mono hc
  rw [mean_orient sym cost]
  calc
    _ ≤ _ := p
    _ = 1 + mean μ b - mean μ (fun s => (cost s + cost (reverse s))/2) +
        mean μ (witnessCorrection a u) := by
      conv_rhs => lhs; lhs; lhs; rw [← h.mass]
      simp only [mean,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := add_le_of_nonpos_right c

/-- Joint finite payment for the slow leaves L and witnesses M.
The only price inputs are pointwise. The cost of a witness is the
priced red charge per unit of its target weight. -/
theorem Fixed.pay_leaves_and_witnesses (h : Fixed u μ)
    (sym : ∀ s, μ (reverse s) = μ s) (odd : ∀ s, u (reverse s) = -u s)
    (mono : ∀ i s, 0 ≤ deriv i u s)
    {L M : Hypergraph ι} {A U : Finset ι}
    (leaf : ∀ e ∈ L, (e ∩ A).card = 1 ∧ e ∩ A ⊆ A \ U)
    (count : (A \ U).card ≤ 2*M.card)
    (rank : ∀ e ∈ M, e.card ≤ 4) (rl : ∀ e ∈ L, e.card ≤ 4)
    (two : ∀ e ∈ M, (e \ A).card ≤ 2)
    {b : State ι → ℝ} {cost : Finset ι → State ι → ℝ}
    (low : ∀ s, 16/5*u s^2 ≤ b s)
    (pt : ∀ e ∈ M, ∀ s, saving (u s^2) (b s) ≤
      1+b s - (cost e s + cost e (reverse s))/2 + witnessCorrection (e \ A) u s) :
    (∑ e ∈ L, (1:ℝ)/(2:ℕ)^e.card * leafExcess μ u (mean μ b) (e \ A)) +
      (∑ e ∈ M, (1:ℝ)/(2:ℕ)^e.card * (mean μ (cost e) - (1+mean μ b))) ≤ 0 := by
  have hb : 16/5*moment μ u ≤ mean μ b := by
    simp only [moment,mean,mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (low s) (h.nn s)
  let t := saving (moment μ u) (mean μ b)
  have nn : 0 ≤ target 2 M := sum_nonneg fun _ _ => by positivity
  have pay := h.pay_slow_leaves sym odd mono leaf count rank rl hb
    (W := t * target 2 M) (mul_le_mul_of_nonneg_right (le_max_left _ _) nn)
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) nn)
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) nn)
  refine le_trans (add_le_add_left pay _) ?_
  rw [target,mul_sum,← sum_add_distrib]
  refine sum_nonpos fun e he => ?_
  have credit : t ≤ 1+mean μ b - mean μ (cost e) :=
    h.witness_credit sym mono (two e he) (pt e he)
  rw [mul_comm t,← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [credit])

end
end BollobasScott.RankFour.Full
