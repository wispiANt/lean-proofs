module
public import Clique.Pilot
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section
noncomputable section
open Finset
namespace Clique
set_option exponentiation.threshold 4096 in

private lemma exp200 {t : ℕ} (ht : 4096 ≤ t) : t^200 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base =>
    change ((2:ℕ)^12)^200 ≤ _
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  | succ n h ih =>
    have hn : (4096:ℝ) ≤ n := by exact_mod_cast h
    have hp : 0 < (n:ℝ)+1 := by positivity
    have ha : (-2:ℝ) ≤ -(1 / ((n:ℝ)+1)) := by
      rw [le_neg, div_le_iff₀ hp]
      linarith
    have hb := one_add_mul_le_pow ha 200
    rw [show (1:ℝ) + -(1 / ((n:ℝ)+1)) = n / ((n:ℝ)+1) by field_simp; ring,
      div_pow, le_div_iff₀ (by positivity)] at hb
    have hc : (1:ℝ)/2 ≤ 1 + (↑(200:ℕ):ℝ) * -(1 / ((n:ℝ)+1)) := by
      norm_num
      field_simp
      linarith
    have hd := (mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le 200)).trans hb
    have he : (n+1)^200 ≤ n^200 * 2 := by
      have hf : ((n:ℝ)+1)^200 ≤ (n:ℝ)^200 * 2 := by linarith only [hd]
      exact_mod_cast hf
    rw [pow_succ 2]
    exact he.trans (Nat.mul_le_mul_right _ ih)

private lemma choose_lower {n j r : ℕ} (hj : r ≤ j) (hn : j + r ≤ n) :
    n.choose r ≤ n.choose j := by
  have aux (i : ℕ) (hi : r ≤ i) (hi' : i ≤ n/2) : n.choose r ≤ n.choose i := by
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : j ≤ n/2
  · exact aux _ hj h
  · rw [← Nat.choose_symm (show j ≤ n by omega)]
    exact aux _ (by omega) (by omega)

theorem endpoint {t k : ℕ} (ht : 4096 ≤ t) (hk : 3 ≤ k) (hkt : k ≤ t - 2) :
    t < t.choose k ∧ 4 * ((t.choose k ^ 8).choose t)^3 * (t.choose k)^5 ≤ 2^((t-1).choose (k-1)) := by
  have hL : t < t.choose k := by
    apply lt_of_lt_of_le _ (choose_lower (r := 2) (by omega) (by omega))
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul_left t (show 4 ≤ t-1 by omega)
    omega
  refine ⟨hL, ?_⟩
  let L := t.choose k
  let d := (t-1).choose (k-1)
  have h : ∃ r : ℕ, L ≤ t^r ∧ r*t^2 ≤ 8*d := by
    by_cases h : k = 3 ∨ k = t-2
    · refine ⟨3, ?_, ?_⟩
      · unfold L
        rcases h with h|h
        · subst k; exact Nat.choose_le_pow _ _
        · rw [h, Nat.choose_symm (by omega)]
          exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by omega) (by decide))
      · have ha := choose_lower (n := t-1) (j := k-1) (r := 2) (by omega) (by omega)
        rw [Nat.choose_two_right] at ha
        have hb : 3*t^2 + 8 ≤ 4*((t-1)*(t-1-1)) := by
          obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le ht
          rw [hu, show 4096+u-1 = 4095+u by omega, show 4095+u-1 = 4094+u by omega]
          nlinarith
        unfold d
        omega
    · refine ⟨k, Nat.choose_le_pow _ _, ?_⟩
      have ha := choose_lower (n := t) (j := k) (r := 3) (by omega) (by omega)
      have hb := Nat.pow_le_choose (α := ℝ) 3 t
      have hc : (t+1-3)^3 ≤ 6 * t.choose 3 := by
        norm_num [Nat.factorial] at hb
        rw [div_le_iff₀ (by norm_num), mul_comm] at hb
        exact_mod_cast hb
      have hd : 6*t^3 ≤ 8*(t+1-3)^3 := by
        obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le ht
        rw [hu, show 4096+u+1-3 = 4094+u by omega]
        nlinarith [Nat.zero_le (u^3)]
      have he := Nat.add_one_mul_choose_eq (t-1) (k-1)
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at he
      apply Nat.le_of_mul_le_mul_left _ (show 0 < t by omega)
      unfold d
      rw [mul_left_comm t 8, he]
      nlinarith only [Nat.mul_le_mul_right k (show t^3 ≤ 8*t.choose k by omega)]
  obtain ⟨r, hr, hd⟩ := h
  have hp : 0 < L := by unfold L; omega
  calc
    _ ≤ L^1 * ((L^8)^t)^3 * L^5 := by
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul (by rw [pow_one]; unfold L; omega) (Nat.pow_le_pow_left (Nat.choose_le_pow _ _) _)
    _ = L^(1+8*t*3+5) := by rw [pow_add, pow_add, pow_mul, pow_mul]
    _ ≤ L^(25*t) := Nat.pow_le_pow_right hp (by omega)
    _ ≤ (t^r)^(25*t) := Nat.pow_le_pow_left hr _
    _ ≤ 2^d := by
      apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (Nat.zero_le _)
      calc
        _ = (t^200)^(r*t) := by simp only [← pow_mul]; ring_nf
        _ ≤ (2^t)^(r*t) := Nat.pow_le_pow_left (exp200 ht) _
        _ ≤ (2^d)^8 := by
          rw [← pow_mul, ← pow_mul]
          apply Nat.pow_le_pow_right (by decide)
          nlinarith only [hd]
end Clique
