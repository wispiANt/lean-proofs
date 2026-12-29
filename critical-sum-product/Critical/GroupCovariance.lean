module
public import Critical.ProjectionBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Critical.Cert
namespace Critical.TwoRow
variable {r n : ℕ} {p : Fin r → ℝ} {i : Fin r} {S : Finset (Fin r)} {s : ℝ}

private theorem center {a P J b : ℝ} (hp : P ∈ Set.Icc (0:ℝ) 1) (_hb : 0 ≤ b)
    (h : ∀ u v : ℝ, u*a+v*J ≤ √(quadratic u v P)*b) :
    (J-a*P)^2 ≤ P*(1-P)*(b^2-a^2) := by
  let u := P*(a-J)
  let v := J-a*P
  let K := u*a+v*J
  have q : quadratic u v P = P*(1-P)*K := by unfold quadratic K u v; ring
  have y : 0 ≤ P*(1-P) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have d : K ≤ P*(1-P)*b^2 := by
    rcases le_or_gt K 0 with l|g
    · exact l.trans (mul_nonneg y (sq_nonneg b))
    have w := pow_le_pow_left₀ g.le (show K ≤ _ from h u v) 2
    rw [mul_pow,sq_sqrt (quadratic_pos u v hp),q] at w
    apply le_of_mul_le_mul_left _ g
    linarith only [w]
  unfold K u v at d
  linarith only [d]

theorem complement_joint (_hi : i ∉ S) (p : Fin r → ℝ) {D E : Fin r → Family n}
    (d : E i = (D i)ᶜ) (e : ∀ j ∈ S, E j = D j) :
    success p (insert i S) D + success p (insert i S) E = success p S D := by
  induction n with
  | zero =>
    have w : (∀ j ∈ S, ∅ ∈ E j) ↔ ∀ j ∈ S, ∅ ∈ D j := by
      constructor <;> intro a j hj <;> simpa [e j hj] using a j hj
    simp only [success,forall_mem_insert,d,mem_compl,w]
    split_ifs <;> grind
  | succ n ih =>
    rw [success,success,success,← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [← mul_add]
    exact congrArg ((1-p m)*·) (ih (by unfold slice; rw [d]; ext; by_cases h : i=m <;> simp [h])
      (fun j hj => by simp [slice,e j hj]))

def minor (a : ℝ) := min a (1-a)
def covariance (p : Fin r → ℝ) (S : Finset (Fin r)) (D : Fin r → Family n) (i) :=
  success p (insert i S) D-μ (1-p i) (D i)*success p S D

theorem group_covariance (hp : Parameters p) (hi : i ∉ S) (l : share p S < 1)
    (hs : 1 < s) (w : Control (1-p i) (share p S) (fun x => x^(1/s)))
    (D : Fin r → Family n) :
    (covariance p S D i)^2 ≤ success p S D*(1-success p S D)*
      (((minor (μ (1-p i) (D i)))^(1/s))^2-(minor (μ (1-p i) (D i)))^2) := by
  have y : 0 < 1/s := one_div_pos.mpr (by linarith)
  have z (V : Fin r → Family n) := center (success_mem hp S V)
    (rpow_nonneg (mass_mem (hp.omit i) (V i)).1 (1/s))
    (fun u v => projection_bound hp hi l w (zero_rpow y.ne') (one_rpow _)
      (fun _ hx => rpow_nonneg hx.1 _) u v V)
  unfold minor covariance
  rcases le_total (μ (1-p i) (D i)) (1-μ (1-p i) (D i)) with m|m
  · rw [min_eq_left m]; exact z D
  let E := Function.update D i (D i)ᶜ
  have e : E i = (D i)ᶜ := Function.update_self _ _ _
  have f (j) (hj : j ∈ S) : E j = D j :=
    Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _
  have j := complement_joint hi p e f
  have a : μ (1-p i) (E i) = 1-μ (1-p i) (D i) := by
    rw [e,eq_sub_iff_add_eq,add_comm,μ,μ,sum_add_sum_compl]
    exact mass_univ _ _
  have b := z E
  rw [a,congr_success p f,show success p (insert i S) E = success p S D-success p (insert i S) D
    by linarith] at b
  rw [min_eq_right m]
  linarith only [b]
end Critical.TwoRow
