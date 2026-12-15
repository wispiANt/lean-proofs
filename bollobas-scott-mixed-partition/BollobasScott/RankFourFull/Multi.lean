module

public import BollobasScott.RankFourFull.ScalarRows

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V]

variable [Fintype V] {u μ x : State V → ℝ} {a : Finset V}

def offset (a : Finset V) (j k : ℕ) (u : State V → ℝ) (s : State V) :=
  pairSum a s - slope j k * spinSum a s * u s - penalty a.card j k (spinSum a s) * u s^2

lemma slope_nn {j k : ℕ} (hj : 2 ≤ j) : 0 ≤ slope j k := by
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  unfold slope; linarith [Nat.cast_nonneg (α := ℝ) k]

omit [Fintype V] in
lemma q_pair {i l : V} (il : i ≠ l) (s : State V) :
    pairSum {i,l} s = spin i s * spin l s := by
  simp [pairSum,spinSum,il]
  linarith only [spin_sq i s,spin_sq l s]

theorem Fixed.offset_nonpos (h : Fixed u μ) (mono : ∀ i s, 0 ≤ deriv i u s)
    {j k : ℕ} (hj : 2 ≤ j) (size : a.card ≤ 2) :
    mean μ (offset a j k u) ≤ 0 := by
  have hz := slope_nn (k := k) hj
  rcases (show a.card = 0 ∨ a.card = 1 ∨ a.card = 2 from by omega) with c|c|c
  · rw [card_eq_zero.mp c]
    norm_num [mean,offset,penalty,spinSum,pairSum]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp c
    have eq : mean μ (offset {i} j k u) = -slope j k * (cov μ u i + moment μ u) := by
      simp only [mean,offset,penalty,cov,moment,pairSum,spinSum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      norm_num [spin_sq]
      ring
    rw [eq]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (by linarith only [h.floor mono i])
  obtain ⟨i,l,il,rfl⟩ := card_eq_two.mp c
  have id : mean μ (offset {i,l} j k u) = pair μ i l - slope j k*(cov μ u i + cov μ u l) -
      mean μ (fun s => penalty 2 j k (spinSum {i,l} s)*u s^2) := by
    simp only [mean,offset,q_pair il,c,pair,cov,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun _ _ => ?_
    simp [spinSum,il]; ring
  rw [id,sub_nonpos]
  by_cases ex : j = 2 ∧ k = 1
  · obtain ⟨rfl,rfl⟩ := ex
    have eq (s : State V) : penalty 2 2 1 (spinSum {i,l} s) = energyCharge i l s := by
      rcases spin_sign i s with a|a <;> rcases spin_sign l s with b|b <;>
        norm_num [penalty,energyCharge,spinSum,il,a,b]
    simp only [eq,show slope 2 1 = 72/53 by norm_num [slope]]
    exact h.exceptional mono il
  have eq : mean μ (fun s => penalty 2 j k (spinSum {i,l} s)*u s^2) =
      (1+2*slope j k) * moment μ u := by
    simp only [mean,moment,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    norm_num [penalty,ex]
    ring
  rw [eq]
  linarith only [(h.double mono il).1,mul_le_mul_of_nonneg_left (h.floor mono i) hz,
    mul_le_mul_of_nonneg_left (h.floor mono l) hz]

theorem Fixed.pay_multi (h : Fixed (fun s => tilt (x s)) μ)
    (sym : ∀ s, μ (reverse s) = μ s) (odd : ∀ s, x (reverse s) = -x s)
    (mono : ∀ i s, 0 ≤ deriv i (fun t => tilt (x t)) s)
    (ct : ∀ s, |x s| < 1) (cert : ScalarChecks)
    {j k : ℕ} (hj : 2 ≤ j) (sz : j+a.card ≤ 4) (hk : k ≤ 1) :
    mean μ (priced x a (ordinaryCost j k)) ≤ 1 + mean μ (fun s => premium (x s)) := by
  have size : a.card ≤ 2 := by omega
  let u := fun s => tilt (x s)
  rw [mean_orient sym]
  have le (s) := cert.multi _ j k _ (x s) (small_core size s).1 hj sz hk (ct s)
  simp_rw [priced_row odd size]
  refine le_trans (mean_mono h le) ?_
  have eq : mean μ (fun s => 1 + premium (x s) + offset a j k u s) =
      1 + mean μ (fun s => premium (x s)) + mean μ (offset a j k u) := by
    simp only [mean,mul_add,mul_one,sum_add_distrib,h.mass]
  exact eq.le.trans (add_le_of_nonpos_right (h.offset_nonpos mono hj size))

end
end BollobasScott.RankFour.Full
