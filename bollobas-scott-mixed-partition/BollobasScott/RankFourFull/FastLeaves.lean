module

public import BollobasScott.RankFourFull.Multi

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V]

variable [Fintype V] {u μ x : State V → ℝ} {a : Finset V}

theorem Fixed.bare (h : Fixed u μ) (sym : ∀ s, μ (reverse s) = μ s)
    (mono : ∀ i s, 0 ≤ deriv i u s) (size : a.card ≤ 3) :
    mean μ (hubFactor a) ≤ 1 + 3 * moment μ u := by
  have one : mean μ (fun _ => 1) = 1 := by simp [mean,h.mass]
  rw [mean_orient sym]
  rcases (show a.card ≤ 1 ∨ a.card = 2 ∨ a.card = 3 by omega) with z|z|z
  · have eq (s : State V) : (hubFactor a s + hubFactor a (reverse s))/2 = 1 := by
      rcases (show a.card = 0 ∨ a.card = 1 by omega) with c|c
      · rw [card_eq_zero.mp c]
        norm_num [hubFactor]
      obtain ⟨i,rfl⟩ := card_eq_one.mp c
      simp only [hubFactor,prod_singleton,reverse_spin]
      ring
    simp_rw [eq,one]
    linarith only [h.pos]
  · obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp z
    refine le_trans (b := mean μ (fun _ => 1) + pair μ i j) (le_of_eq ?_) ?_
    · simp only [mean,pair,← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      simp [hubFactor,ij,reverse_spin]; ring
    linarith only [one,(h.double mono ij).1,h.pos]
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp z
  refine le_trans (b := mean μ (fun _ => 1) + pair μ i j + pair μ i k + pair μ j k)
    (le_of_eq ?_) ?_
  · simp only [mean,pair,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    simp [hubFactor,ij,ik,jk,reverse_spin]; ring
  linarith only [one,(h.double mono ij).1,(h.double mono ik).1,(h.double mono jk).1]

theorem Fixed.pay_fast (h : Fixed (fun s => tilt (x s)) μ)
    (sym : ∀ s, μ (reverse s) = μ s)
    (mono : ∀ i s, 0 ≤ deriv i (fun t => tilt (x t)) s)
    (ct : ∀ s, |x s| < 1) (cert : ScalarChecks) (size : a.card ≤ 3) :
    mean μ (priced x a (ordinaryCost 1 1)) ≤ 1 + mean μ (fun s => premium (x s)) := by
  have low : 16/5 * moment μ (fun s => tilt (x s)) ≤ mean μ (fun s => premium (x s)) := by
    simp only [moment,mean,mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (cert.low _ (ct s)) (h.nn s)
  refine le_trans (b := mean μ (hubFactor a)) (mean_mono h ?_) ?_
  · intro s
    simp only [priced,ordinaryCost,Nat.sub_self,pow_zero,one_mul,pow_one]
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (hub_nonneg _ _) (cert.fast _ (ct s))
  linarith only [h.bare sym mono size,low,h.pos]

end
end BollobasScott.RankFour.Full
