module

public import ChanPak.Base
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Polynomial
noncomputable section
namespace ChanPak

def slope (m : ℕ) (a b p q : ℝ) : ℝ :=
  a * (m*p + ((m-1 : ℕ) : ℝ)*q) + b * (((m-1 : ℕ) : ℝ)*p + m*q)

/-- Read the quadratic coefficient using one derivative after cancelling X.
This works even when the repeated body has zero ambient volume. -/
theorem quadratic (m n : ℕ) (hn : 2 ≤ n) (a b p q d : ℝ) (v : ℕ → ℝ)
    (h : ∀ x : ℝ, 0 < x →
      volForm m a b (x*p+1) (x*q+1) (x*d) =
        ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * x^k * v k) :
    (n.choose 2 : ℝ) * v 2 = d * slope m a b p q := by
  let F : ℝ[X] := X * C p + 1
  let G : ℝ[X] := X * C q + 1
  let H : ℝ[X] := C d * (C a * F^m * G^(m-1) + C b * F^(m-1) * G^m)
  have he : X * H = ∑ k ∈ Finset.range (n+1), C ((n.choose k : ℝ) * v k) * X^k := by
    apply eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (0 : ℝ)).mono ?_
    intro x hx
    change eval x _ = eval x _
    simp only [F, G, H, eval_mul, eval_add, eval_pow, eval_one, eval_X, eval_C, eval_finsetSum]
    have hx' := h x hx
    unfold volForm at hx'
    rw [← mul_assoc, hx']
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc := congrArg (fun f : ℝ[X] => f.coeff 2) he
  simp only [coeff_X_mul, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, show 2 < n + 1 by omega, ite_true] at hc
  have h1 : H.coeff 1 = eval 0 (derivative H) := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
  rw [← hc, h1]
  simp [H, F, G, slope, derivative_mul, derivative_pow]; ring_nf; simp

theorem counts_iff (P Q : Marked) (m : ℕ) :
    aa P Q m = bb P Q m ↔ CRLE P Q := by
  have h : (m.factorial : ℝ) * (m-1).factorial ≠ 0 := by positivity
  rw [aa, bb, div_left_inj₀ h, CRLE]
  norm_cast

theorem slopes_finish {m : ℕ} (hm : 2 ≤ m) {a b D k h l : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < D)
    (hk : D * k = 1 * slope m a b 2 1)
    (hl : D * l = 1 * slope m a b 1 2)
    (hs : D * (k + h + (h + l)) = 2 * slope m a b 3 3) :
    0 < k ∧ 0 < h ∧ 0 < l ∧ (h^2 = k*l ↔ a = b) := by
  have hm' : 0 < m := by omega
  have hm1 : 0 < m-1 := by omega
  have pk : 0 < k := pos_of_mul_pos_right (hk.symm ▸
    (show 0 < 1 * slope m a b 2 1 by unfold slope; positivity)) hd.le
  have pl : 0 < l := pos_of_mul_pos_right (hl.symm ▸
    (show 0 < 1 * slope m a b 1 2 by unfold slope; positivity)) hd.le
  have mid : 2*h = k+l := by
    apply mul_left_cancel₀ hd.ne'
    unfold slope at hk hl hs
    linarith
  have gap : D * (k-l) = a-b := by
    unfold slope at hk hl
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hk hl
    linarith
  refine ⟨pk, by linarith, pl, ?_⟩
  have sq : 4*(h^2-k*l) = (k-l)^2 := by
    linear_combination (2*h+k+l) * mid
  rw [← sub_eq_zero (a := a), ← gap, mul_eq_zero, or_iff_right hd.ne', ← sq_eq_zero_iff, ← sq,
    mul_eq_zero, or_iff_right (by norm_num : (4:ℝ) ≠ 0), sub_eq_zero]

theorem pos_counts (P Q : Marked) (m : ℕ) : 0 < aa P Q m ∧ 0 < bb P Q m := by
  have h₁ := Order.linearExtensionCount_pos P.carrier
  have h₂ := Order.linearExtensionCount_pos Q.carrier
  have h₃ := Order.linearExtensionCount_pos (Rest P)
  have h₄ := Order.linearExtensionCount_pos (Rest Q)
  unfold aa bb count deleted
  constructor <;> positivity
end ChanPak
