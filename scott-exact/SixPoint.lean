module

public import TailMoments
public import FiniteMany

@[expose] public section

/-! Rank-six pointwise criterion with no transfer at positive indices.
The term at index zero is exempt from the extra early price. -/
open Set
noncomputable section
namespace TwoColours.Six

def z (C : Clock 6) : Prices := fun j p => if j = 0 then 1-C.h 0 else 1-C.h p

def charge (j : ℕ) (b y d q S : ℝ) :=
  b * ((1-y)*Binomial.prob 4 j y + 6/5*Binomial.tail 5 j y +
    d*(Nat.choose 4 j : ℝ)*(1-y)^(4-j)*S/q^(j+1))

def delay (j : ℕ) (a h R y : ℝ) := a/h*(R*y)*Binomial.prob 4 j y

variable {C : Clock 6} {R dh dy m : ℝ → ℝ}

lemma shape (anti : AntitoneOn (eta C) (Ico 0 1)) (nn : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ R p) :
    Shape C R (z C) := by
  refine ⟨anti,nn,?_⟩
  intro j _ p hp
  unfold z
  split
  · exact sub_le_sub_left (C.hm (by simp) (Ioo_subset_Icc_self hp) hp.1.le) _
  exact le_rfl

lemma charge_eq (C : Clock 6) (dh m : ℝ → ℝ) (j : ℕ) (v p K : ℝ) :
    charge j (scaleB C m 1 v) (eta C v) (dh v) (1-v)
      (K*(1-p)^(j+1)*(eta C p)^j) =
    singleM C m j v + K * singleW C j p * singleT C dh m j v := by
  unfold charge singleM singleW singleT
  rw [show 6-1-j-1 = 4-j by omega,mul_pow (↑(6-1:ℕ):ℝ)]
  norm_num
  have hh : (5:ℝ)^j ≠ 0 := by positivity
  field_simp

lemma charge_bound (s : SmoothClock C dh dy m) (h : Shape C R (z C))
    {j : ℕ} (hj : j < 5) {v p : ℝ} (hv : v ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) 1) (hle : v ≤ p) :
    (Nat.choose 4 j : ℝ) * (scaleB C m 1 v * kernel C R (z C) dh dy j p v) ≤
      charge j (scaleB C m 1 v) (eta C v) (dh v) (1-v)
        (if j = 0 then 0 else R p*(1-p)^(j+1)*(eta C p)^j) := by
  have hpay : (if z C j p ^ (6-1-j) < (1-C.h v) ^ (6-1-j) then R p else 0) ≤
      if j = 0 then 0 else R p := by
    by_cases he : j = 0
    · have hu : 1-C.h v ≤ z C j p := by
        rw [z,ite_eq_left he]
        exact sub_le_sub_left (C.hm (by simp) (Ioo_subset_Icc_self hv) hv.1.le) _
      rw [ite_eq_right (not_lt.mpr (pow_le_pow_left₀
        (survival_nn C (Ioo_subset_Icc_self hv)) hu _)),ite_eq_left he]
    rw [ite_eq_right he]
    split
    · exact le_rfl
    exact h.nn p hp
  have hw : 0 ≤ singleW C j p := by
    have := sub_pos.mpr hp.2
    have := eta_nn C hp
    unfold singleW
    positivity
  change (↑((6-1-1).choose j):ℝ) * _ ≤ _
  rw [s.single_eq hj hv,show (if j = 0 then 0 else R p*(1-p)^(j+1)*(eta C p)^j) =
    (if j = 0 then 0 else R p)*(1-p)^(j+1)*(eta C p)^j by split <;> simp,charge_eq]
  linarith only [h.ordinary (j := j) s hv hp hle,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpay hw) (s.t_nn j hv)]

theorem point (s : SmoothClock C dh dy m)
    (anti : AntitoneOn (eta C) (Ico 0 1)) (nn : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ R p)
    (budget : ∀ p ∈ Ioo (0:ℝ) 1, (4*p*(1-p))^6 ≤ C.τ p)
    (price : ∀ p ∈ Ioo (0:ℝ) 1, p < C.h p →
      Ceiling 5 (p/(1-p)) (1-C.τ p) (R p/C.τ p))
    {δ X Y : ℝ} (many : ManyTest C R (z C) dh m δ X Y)
    (A B : ℕ → ℝ) (nnA : ∀ j < 5, 0 ≤ A j)
    (early : ∀ j < 5, ∀ v ∈ Ioo (0:ℝ) 1, ∀ p ∈ Ioo (0:ℝ) 1, v ≤ p →
      charge j (scaleB C m 1 v) (eta C v) (dh v) (1-v)
        (if j=0 then 0 else R p*(1-p)^(j+1)*(eta C p)^j) ≤ A j)
    (late : ∀ j < 5, ∀ p ∈ Ioo (0:ℝ) 1,
      delay j (ratio C p) (C.h p) (R p) (eta C p) ≤ B j)
    (total : (∑ j ∈ Finset.range 5, (A j+B j)) ≤ 127/128) : Weighted 6 := by
  have h := shape anti nn
  apply weighted_of_tests (by decide) h s budget price many (D := fun j => A j + B j)
  refine ⟨?_,total⟩
  intro j hj l p q hl hlp hp hlq hq
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hlp,hp⟩
  have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hlq,hq⟩
  rw [mul_add]
  refine add_le_add (h.pointwise s hj (by omega) hl hlp hp (nnA j hj) ?_) ?_
  · intro v hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hl.trans hv.1,hv.2.trans hp⟩
    exact (charge_bound s h hj hv' hp' hv.2.le).trans (early j hj v hv' p hp' hv.2.le)
  · change singleLate C R (z C) j q ≤ _
    rw [singleLate_prob C R hq' (by simp [z])]
    exact late j hj q hq'

end TwoColours.Six
