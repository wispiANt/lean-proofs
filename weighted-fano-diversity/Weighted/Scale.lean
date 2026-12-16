module

public import Weighted.Trace

@[expose] public section
open Finset
namespace Weighted

def B (n k : ℕ) := extCount n k 4

structure Scale (n k : ℕ) (C : ℝ) : Prop where
  rank : 4 ≤ k
  lo : 3/2 ≤ C
  hi : C < 7/3
  threshold : (10:ℝ)^18 * k ≤ (7-3*C) * n

variable {n k : ℕ} {C : ℝ}

lemma choose_loss {M N r : ℕ} (h : M ≤ N) (hr : 0 < r) :
    N.choose r ≤ M.choose r + (N-M) * N.choose (r-1) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    have b := Nat.choose_le_succ N (r-1)
    have l := Nat.mul_le_mul_left (N-M) b
    rw [show N+1-M = N-M+1 by omega,add_mul,one_mul]
    have e : (N+1).choose r = N.choose (r-1) + N.choose r := by
      cases r with
      | zero => omega
      | succ r => exact Nat.choose_succ_succ _ _
    simp only [Nat.succ_eq_add_one] at b l
    omega

lemma Scale.huge (p : Scale n k C) : 10^17 * k ≤ n := by
  have a := p.threshold
  have b := p.lo
  exact_mod_cast (show (10:ℝ)^17 * k ≤ n by
    nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) k])

lemma Scale.room (p : Scale n k C) : 100*k + 100 ≤ n := by
  have := p.huge
  have := p.rank
  omega

lemma Scale.posB (p : Scale n k C) : 0 < B n k := by
  have := p.room
  rw [B,extCount,ite_eq_left p.rank]
  exact Nat.choose_pos (by omega)

lemma Scale.DB (p : Scale n k C) : D n k ≤ B n k := by
  rw [D,B,extCount,ite_eq_left p.rank,ite_eq_left p.rank]
  exact Nat.choose_le_choose _ (by omega)

lemma Scale.triples (p : Scale n k C) : extCount n k 3 ≤ A n k + 4*B n k := by
  have := p.rank
  have := p.room
  unfold A B extCount
  rw [ite_eq_left p.rank,ite_eq_left (by omega : 3 ≤ k)]
  have e : (n-3).choose (k-3) = (n-4).choose (k-4) + (n-4).choose (k-3) := by
    simpa only [Nat.succ_eq_add_one,show n-4+1=n-3 by omega,show k-4+1=k-3 by omega] using
      Nat.choose_succ_succ (n-4) (k-4)
  have b := choose_loss (by omega : n-7 ≤ n-4) (by omega : 0 < k-3)
  rw [show n-4-(n-7) = 3 by omega,show k-3-1 = k-4 by omega] at b
  omega

lemma Scale.rate (p : Scale n k C) : B n k * n ≤ 2 * k * A n k := by
  have := p.room
  have := p.rank
  have e : B n k * (n-3) = extCount n k 3 * (k-3) :=
    ext_step (by omega : k ≤ n) (by omega : 3 < k)
  have u := Nat.mul_le_mul p.triples (Nat.sub_le k 3)
  have l := Nat.mul_le_mul_left (B n k) (show 6 + 8*k ≤ n by omega)
  have z := congrArg (B n k * ·) (show n-3+3=n by omega)
  nlinarith

lemma Scale.tiny (p : Scale n k C) : 10^16 * B n k ≤ A n k := by
  have l := p.rate
  have u := Nat.mul_le_mul_left (B n k) p.huge
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k by have := p.rank; omega)
  nlinarith

lemma Scale.error (p : Scale n k C) :
    (10:ℝ)^17 * B n k ≤ (7-3*C)*A n k := by
  have r : (B n k : ℝ) * n ≤ 2 * k * A n k := by exact_mod_cast p.rate
  have a := mul_le_mul_of_nonneg_right p.threshold (Nat.cast_nonneg (α := ℝ) (B n k))
  have b := mul_le_mul_of_nonneg_left r (by linarith [p.hi] : 0 ≤ 7-3*C)
  have k0 : 0 < (k : ℝ) := by exact_mod_cast (by have := p.rank; omega : 0 < k)
  apply le_of_mul_le_mul_right _ k0
  nlinarith [mul_nonneg k0.le (Nat.cast_nonneg (α := ℝ) (B n k))]

lemma Scale.decay (p : Scale n k C) (t : ℕ) :
    10^16 * extCount n k (t+1) ≤ extCount n k t := by
  by_cases ht : t < k
  · have := p.huge
    have e := ext_step (by omega : k ≤ n) ht
    have u := Nat.mul_le_mul_left (extCount n k (t+1)) (show 10^16*k ≤ n-t by omega)
    have v := Nat.mul_le_mul_left (extCount n k t) (Nat.sub_le k t)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
    nlinarith
  simp [extCount,show ¬t+1 ≤ k by omega]

lemma Scale.BD (p : Scale n k C) : B n k ≤ 2 * D n k := by
  have := p.room
  have := p.rank
  by_cases e : k = 4
  · simp [e,B,D,extCount]
  have u := choose_loss (by omega : n-7 ≤ n-5) (by omega : 0 < k-4)
  have a := Nat.choose_succ_succ (n-5) (k-5)
  simp only [Nat.succ_eq_add_one] at a
  rw [show n-5+1=n-4 by omega,show k-5+1=k-4 by omega] at a
  rw [show n-5-(n-7)=2 by omega,show k-4-1=k-5 by omega] at u
  have l := p.decay 4
  unfold B D extCount at *
  simp only [ite_eq_left p.rank,ite_eq_left (show 4+1 ≤ k by omega)] at *
  norm_num at l
  omega
end Weighted
