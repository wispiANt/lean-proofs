module

public import Probability
public import Late

@[expose] public section

/-! Sections 4–5. Sum one conditioned trace over accepted sets. -/
open Finset
noncomputable section
namespace TwoColours
variable {V : Type} [DecidableEq V]

def early (D : Finset V) (u : V → ℝ) (y z R : ℝ) (i : V) :=
  ((u i^D.card-y^D.card) + R*max 0 (u i^D.card-z^D.card)) / D.card

omit [DecidableEq V] in
/-- g is the blue load without the price, m the overlap fraction,
a the probability of the accepted clock constraints, and y and z
the survival probabilities at the root and the cutoff. -/
theorem split_event {P g a R m : ℝ} (D : Finset V) (u : V → ℝ) (y z : ℝ)
    (ha : 0 ≤ a) (hg : 0 ≤ g) (hr : 0 ≤ R) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ i ∈ D, 0 ≤ u i) (hp : P ≤ a * ∏ i ∈ D, u i) :
    P * (g * (1+R*m)) ≤
      g*a*y^D.card + g*a*(R*m*z^D.card) + ∑ i ∈ D, g*a*early D u y z R i := by
  have h := mul_le_mul_of_nonneg_right hp (mul_nonneg hg
    (add_nonneg zero_le_one (mul_nonneg hr hm.1)))
  rw [← mul_sum]
  unfold early
  linarith only [h,mul_le_mul_of_nonneg_left (cutoff_bound D u hu hm hr y z) (mul_nonneg hg ha)]

/-- Combine the ordinary late payment with the refusal contribution.
The additional late payment stays separate for the adjacent run. -/
theorem trace_cost (T : Finset V) (P g a R m y z W η : Finset V → ℝ)
    (u : Finset V → V → ℝ)
    (ha : ∀ J ⊆ T, 0 ≤ a J) (hg : ∀ J ⊆ T, 0 ≤ g J) (hr : ∀ J ⊆ T, 0 ≤ R J)
    (hm : ∀ J ⊆ T, m J ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ J ⊆ T, ∀ i ∈ T \ J, 0 ≤ u J i)
    (hp : ∀ J ⊆ T, P J ≤ a J * ∏ i ∈ T \ J, u J i)
    (hl : ∀ J ⊆ T, g J*a J*y J^(T \ J).card =
      W J * (η J^J.card * (1-η J)^(T.card-J.card))) :
    ∑ J ∈ T.powerset, P J * (g J * (1+R J*m J)) ≤
      W ∅ + (∑ J ∈ T.powerset, g J*a J*(R J*m J*z J^(T \ J).card)) +
      ∑ J ∈ T.powerset, ∑ i ∈ T \ J,
        (W (insert i J) * primitive T.card J.card (η (insert i J)) -
          W J * primitive T.card J.card (η J) +
          g J*a J*early (T \ J) (u J) (y J) (z J) (R J) i) := by
  have h := sum_le_sum (s := T.powerset) fun J hj =>
    split_event (T \ J) (u J) (y J) (z J) (ha J (mem_powerset.mp hj))
      (hg J (mem_powerset.mp hj)) (hr J (mem_powerset.mp hj))
      (hm J (mem_powerset.mp hj)) (hu J (mem_powerset.mp hj)) (hp J (mem_powerset.mp hj))
  rw [sum_add_distrib,sum_add_distrib,sum_congr rfl (fun J hj => hl J (mem_powerset.mp hj)),
    late_formula] at h
  refine h.trans (le_of_eq ?_)
  simp only [sum_add_distrib]
  ring

/-- Clock identities h x = p and h − p = (1 − p)η eliminate
the acceptance factors in a padded trace. -/
theorem late_scale {j n r : ℕ} (hj : j ≤ n) (hn : r = n+1)
    {p h η : ℝ} (hh : 0 < h) (he : h = p+(1-p)*η) :
    (2:ℝ)^r * ((1-p/h)^j * (1-p)) * h^j * (1-h)^(n-j) =
    2^r * (1-p)^r * (η^j * (1-η)^(n-j)) := by
  have h1 : (1-p/h)^j*h^j = ((1-p)*η)^j := by
    rw [← mul_pow,sub_mul,one_mul,div_mul_cancel₀ _ hh.ne',show h-p=(1-p)*η by linarith]
  have h2 : 1-h = (1-p)*(1-η) := by linarith
  rw [h2,mul_pow]
  calc
    _ = 2^r * ((1-p/h)^j*h^j) * (1-p) * ((1-p)^(n-j)*(1-η)^(n-j)) := by ring
    _ = _ := by
      rw [h1,mul_pow,hn,pow_succ (1-p) n,show (1-p)^n = (1-p)^j*(1-p)^(n-j) by
        rw [← pow_add,Nat.add_sub_of_le hj]]
      ring

end TwoColours
