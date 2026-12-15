module

public import BollobasScott.RankFourFull.Partition

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V]

variable [Fintype V] {u μ x : State V → ℝ} {a : Finset V}

variable {F M : Hypergraph V} {A U : Finset V}

lemma price_pos {t : ℝ} (ht : |t| < 1) : 0 < price t := by
  have n : 0 < 1+tilt t := by linarith [(abs_le.mp (tilt_bound ht.le)).1]
  have d : 0 < 1-slow t := by
    have p : 0 < 1 + tilt t * (1+t) := by
      linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (tilt_bound ht.le)).1
        (show 0 ≤ 1+t by linarith [(abs_lt.mp ht).1]),(abs_lt.mp ht).2]
    unfold slow
    linarith only [mul_pos (show 0 < 1-t by linarith [(abs_lt.mp ht).2]) p]
  exact div_pos n d

lemma Fixed.price_mean (h : Fixed u μ) (sym : ∀ s, μ (reverse s) = μ s)
    (odd : ∀ s, x (reverse s) = -x s) :
    mean μ (fun s => price (x s)) = 1 + mean μ (fun s => premium (x s)) := by
  rw [mean_orient sym]
  simp only [odd,premium,mean,mul_sub,mul_one,sum_sub_distrib,h.mass]
  ring

lemma bill_id (F M : Hypergraph V) (A U : Finset V) (x μ : State V → ℝ) :
    (∑ e ∈ F, edgeBill M A U x μ e) =
      mean μ (fun s => price (x s) * red F M A U s (x s)) -
      (1+mean μ (fun s => premium (x s))) * target 2 F := by
  simp only [edgeBill,target,priced,mean,red,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => by ring

theorem Failure.contradiction (d : Failure F M A U x) (cert : ScalarChecks)
    (h : Fixed (fun s => tilt (x s)) μ) (sym : ∀ s, μ (reverse s) = μ s) : False := by
  have pay := d.payment cert h sym
  rw [bill_id,← h.price_mean sym d.odd,sub_nonpos,mean,mean,sum_mul] at pay
  have pos : ∃ s, 0 < μ s := by
    by_contra! hn
    have z := sum_nonpos (s := univ) fun s _ => hn s
    linarith only [h.mass,z]
  obtain ⟨s,hs⟩ := pos
  have lt (t) (ht : 0 < μ t) :
      μ t * price (x t) * target 2 F < μ t * (price (x t) * red F M A U t (x t)) := by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_left (d.strict t) (mul_pos ht (price_pos (d.interior t)))
  apply pay.not_gt
  refine sum_lt_sum ?_ ⟨s,mem_univ _,lt s hs⟩
  intro t _
  rcases (h.nn t).eq_or_lt with z|p
  · simp [← z]
  exact (lt t p).le

def FamilyProperty (V : Type) [Fintype V] [DecidableEq V] :=
  ∀ u : State V → ℝ, (∀ s, |u s| ≤ 237/500) → (∀ s, u (reverse s) = -u s) →
    ∃ law : (V → ℝ) → State V → ℝ, Continuous law ∧
      (∀ d, Stationary (rates d) (biases d) u (law d)) ∧
      (∀ d s, 0 < law d s) ∧ (∀ d s, law d (reverse s) = law d s)

/-- The three remaining inputs are independent of the hypergraph.
No size, degree or codegree restriction enters the reduction. -/
theorem finite_of_checks (box : ∀ (X : Type) [Fintype X] [DecidableEq X], BoxProperty X)
    (family : ∀ (X : Type) [Fintype X] [DecidableEq X], FamilyProperty X)
    (cert : ScalarChecks) : FiniteProblem := by
  intro X _ _ H D hr out
  by_contra bad
  obtain ⟨M,U,y,d⟩ := failure_of_no_law (fun e he => (hr e he).2) out bad
  let u := fun s => tilt (y s)
  have small (s) : |u s| ≤ 237/500 := tilt_bound (d.interior s).le
  obtain ⟨law,ct,st,supp,sym⟩ := family X u small d.odd_feedback
  obtain ⟨μ,h,rev⟩ := fixed_of_family (box X) small d.nz law ct st supp sym
  exact d.contradiction cert h rev

theorem interval_of_finite (hp : FiniteProblem) {s r : ℕ} (lo : 1 ≤ s) (hi : r ≤ 4) :
    Good 2 s r := by
  intro ε hε
  obtain ⟨n,hn⟩ := good_of_finite hp ε hε
  refine ⟨n,fun X _ _ H c hr => hn X H c ?_⟩
  intro e he
  exact ⟨lo.trans (hr e he).1,(hr e he).2.trans hi⟩

theorem uniform_of_finite (hp : FiniteProblem) : Good 2 4 4 :=
  interval_of_finite hp (by decide) le_rfl

end
end BollobasScott.RankFour.Full
