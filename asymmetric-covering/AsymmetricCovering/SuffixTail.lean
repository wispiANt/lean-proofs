module
public import AsymmetricCovering.SuffixRandom
public import AsymmetricCovering.Variance
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A uniform tail estimate for the repair cost. -/
@[expose] public section
namespace AsymmetricCovering

theorem miss_bound (p : ℝ) (_hp : 0 ≤ p) (hu : p ≤ 1) (r : ℕ) :
    (1-p)^r * (1+r*p) ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hu) _)
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sq_nonneg p)]

def budget (R : ℕ) := 24^R * R.factorial * 2^(R+2)

theorem typical_bound {n m R j : ℕ} (hn : n ≤ 3*m) (hm : 8*R ≤ m)
    (hj : 4*j ≤ 3*m) :
    n^R * 2^(R+2) ≤ budget R * (m-j).choose R := by
  have h : n ≤ 24 * ((m-j)+1-R) := by omega
  have hh := Nat.pow_le_pow_left h R
  rw [mul_pow] at hh
  have hh' := (Nat.pow_sub_le_descFactorial (m-j) R)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hh'
  apply (Nat.mul_le_mul_right _ (hh.trans (Nat.mul_le_mul_left _ hh'))).trans
  unfold budget
  exact le_of_eq (by ring)

theorem small_miss {n m R : ℕ} (hn : n ≤ 3*m) (hm : 8*R ≤ m)
    (hs : 4 * 2^(R+2) ≤ m) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hp' : (n:ℝ)^R * p = budget R) (hn' : 0 < n) :
    (∑ x : Word m, (1-p)^((m - x.card).choose R)) * 2^(R+1) ≤ (2:ℝ)^m := by
  let M := (2:ℝ)^(R+2)
  have hM : 0 < M := by unfold M; positivity
  have hm' : 4*M ≤ m := by unfold M; exact_mod_cast hs
  have hm0 : (0:ℝ) < m := by linarith
  have h (x : Word m) :
      (1-p)^((m - x.card).choose R) * M * m^2 ≤
      (m:ℝ)^2 + 4 * M * (2 * (x.card:ℝ) - m)^2 := by
    by_cases hx : 4*x.card ≤ 3*m
    · let r := (m-x.card).choose R
      have hr : M ≤ p*r := by
        apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^R by positivity)
        rw [← mul_assoc,hp']
        unfold M r
        exact_mod_cast typical_bound hn hm hx
      have hh := (mul_le_mul_of_nonneg_left
        (show M ≤ 1+(r:ℝ)*p by linarith) (pow_nonneg (sub_nonneg.mpr hu) r)).trans
        (miss_bound p hp hu r)
      apply le_trans (mul_le_mul_of_nonneg_right hh (sq_nonneg (m:ℝ)))
      rw [one_mul]
      exact le_add_of_nonneg_right (by positivity)
    · have ht : 3*(m:ℝ) < 4*x.card := by exact_mod_cast lt_of_not_ge hx
      have hs' := pow_le_pow_left₀ hm0.le (show (m:ℝ) ≤ 2*(2*x.card-(m:ℝ)) by linarith) 2
      have he : (1-p)^((m-x.card).choose R) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self 1 hp)
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hM.le)
        (sq_nonneg (m:ℝ)))
      linarith [mul_le_mul_of_nonneg_left hs' hM.le,sq_nonneg (m:ℝ)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  have hv := weight_variance (Finset.univ : Finset (Fin m))
  rw [Finset.powerset_univ,Finset.card_univ,Fintype.card_fin] at hv
  rw [← Finset.sum_mul,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.mul_sum,hv,Finset.card_univ] at hh
  have hc : Fintype.card (Word m) = 2^m := by simp [Word]
  rw [hc] at hh
  push_cast at hh
  have h2 := mul_le_mul_of_nonneg_right hm' (show 0 ≤ (m:ℝ)*2^m by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (m:ℝ)^2 by positivity)
  rw [show M = (2:ℝ)^(R+1)*2 by exact pow_succ _ _] at hh h2
  linarith

end AsymmetricCovering
