module

public import BollobasScott.RankFourFull.Witness

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset FiniteSchedule
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l B : ι → ℝ} {u μ : State ι → ℝ} {i j k : ι}

theorem Fixed.cap (h : Fixed u μ) : moment μ u ≤ 225/1000 := by
  have step : moment μ u ≤ (225/1000)*∑ s, μ s := by
    simp only [moment,mean,mul_sum]
    refine sum_le_sum fun s _ => ?_
    have a : u s^2 ≤ 225/1000 := by
      nlinarith [h.bound s,abs_nonneg (u s),sq_abs (u s)]
    rw [mul_comm (225/1000 : ℝ)]
    exact mul_le_mul_of_nonneg_left a (h.nn s)
  simpa only [h.mass,mul_one] using step

def cubicCov (μ u : State ι → ℝ) (i j k : ι) :=
  mean μ fun s => spin i s * spin j s * spin k s * u s

def active (μ u : State ι → ℝ) (b : ℝ) : Finset ι :=
  univ.filter fun i => b < cov μ u i

variable {E : Type} (T : Finset E) (i₁ i₂ i₃ : E → ι) (w : E → ℝ)

/-- Interface to the mixed lemma for the particular coefficients needed
by payment. The application uses one weight per unordered triple. -/
def MixedBound (μ u : State ι → ℝ) (H b : ℝ) : Prop :=
  ∃ r : ℝ,
    r^2 ≤ moment μ u * ((∑ _i ∈ active μ u b, (8*H)^2) + ∑ e ∈ T, (w e)^2) ∧
    (∑ i ∈ active μ u b, 8*H*cov μ u i) +
      (∑ e ∈ T, w e * cubicCov μ u (i₁ e) (i₂ e) (i₃ e)) ≤
    r + 8/5 * moment μ u * ∑ e ∈ T, w e * tripleBias μ u (i₁ e) (i₂ e) (i₃ e)

/-- Combined priced excess of the one- and three-hub slow leaves. -/
def leafBill (μ u : State ι → ℝ) (a : ι → ℝ) (b : ℝ) :=
  (∑ i, a i * (cov μ u i - b)) +
  ∑ e ∈ T, w e * (linearCost μ u (i₁ e) (i₂ e) (i₃ e) +
    cubicCov μ u (i₁ e) (i₂ e) (i₃ e) - b)

theorem Fixed.pay_leaves (h : Fixed u μ) {H b W : ℝ}
    (dist : ∀ e ∈ T, i₁ e ≠ i₂ e ∧ i₁ e ≠ i₃ e ∧ i₂ e ≠ i₃ e)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 8*H)
    (hw : ∀ e ∈ T, 0 ≤ w e ∧ w e ≤ 2*H)
    (hh : 0 ≤ H) (hb : 16/5*moment μ u ≤ b)
    (mix : MixedBound T i₁ i₂ i₃ w μ u H b)
    (save₁ : 295/1000*H ≤ W)
    (save₂ : (313/1000-2/5*(b-16/5*moment μ u))*H ≤ W)
    (save₃ : (16/25+8*(2*moment μ u/(16/25)-b))*H ≤ W) :
    leafBill T i₁ i₂ i₃ w μ u a b ≤ W := by
  obtain ⟨r,sq,bound⟩ := mix
  let A := active μ u b
  have capT : ∑ e ∈ T, w e ^ 2 ≤ 2*H*(∑ e ∈ T, w e) := by
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hw e he).2 (hw e he).1
  have rcap : r^2 ≤ moment μ u * (64*(A.card:ℝ)*H^2 + 2*H*(∑ e ∈ T, w e)) := by
    apply le_trans sq
    apply mul_le_mul_of_nonneg_left _ h.pos.le
    apply add_le_add _ capT
    rw [sum_const,nsmul_eq_mul]
    unfold A
    exact le_of_eq (by ring)
  have pay := witness_budget A.card h.pos h.cap hb hh
    (sum_nonneg fun e he => (hw e he).1) rcap save₁ save₂ save₃
  have stars : (∑ i, a i*(cov μ u i-b)) ≤
      (∑ i ∈ A, 8*H*cov μ u i) - 8*(A.card:ℝ)*H*b := by
    have eq : 8*(A.card:ℝ)*H*b = ∑ _i ∈ A, 8*H*b := by
      rw [sum_const,nsmul_eq_mul]; ring
    rw [eq,← sum_sub_distrib]
    unfold A active
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    split
    · rename_i pos
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_right (ha i).2 (sub_nonneg.mpr pos.le)
    · rename_i nonpos
      exact mul_nonpos_of_nonneg_of_nonpos (ha i).1 (sub_nonpos.mpr (le_of_not_gt nonpos))
  let L := fun e => linearCost μ u (i₁ e) (i₂ e) (i₃ e)
  let C := fun e => cubicCov μ u (i₁ e) (i₂ e) (i₃ e)
  let B := fun e => tripleBias μ u (i₁ e) (i₂ e) (i₃ e)
  have tri : (∑ e ∈ T, w e * (L e+C e-b)) ≤
      (∑ e ∈ T, w e*C e) - (∑ e ∈ T, w e)*(b-8/5*moment μ u) -
      8/5*moment μ u*(∑ e ∈ T, w e*B e) := by
    simp only [mul_sum,sum_mul,← sum_sub_distrib]
    refine sum_le_sum fun e he => ?_
    obtain ⟨ij,ik,jk⟩ := dist e he
    unfold L B
    linarith only [mul_le_mul_of_nonneg_left (h.cubic ij ik jk) (hw e he).1]
  change (∑ i ∈ A, 8*H*cov μ u i) + (∑ e ∈ T, w e * C e) ≤
    r + 8/5 * moment μ u * ∑ e ∈ T, w e * B e at bound
  change (∑ i, a i*(cov μ u i-b)) + (∑ e ∈ T, w e * (L e+C e-b)) ≤ W
  linarith only [tri,stars,pay,bound]

end
end BollobasScott.RankFour.Full
