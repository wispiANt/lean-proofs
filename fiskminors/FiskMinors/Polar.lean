module
public import FiskMinors.Defs
@[expose] public noncomputable section
open Polynomial Complex
namespace Fisk

private def tangent (a : ℝ) (q s : ℂ) : ℝ :=
  2*a*(s.re*q.re + s.im*q.im) - s.re

private theorem tangent_le (a : ℝ) (ha : 0 < a) (q s : ℂ)
    (h : a * normSq s ≤ s.re) : tangent a q s ≤ a * normSq q := by
  unfold tangent
  rw [normSq_apply] at h ⊢
  linarith [mul_nonneg ha.le (sq_nonneg (s.re - q.re)),
    mul_nonneg ha.le (sq_nonneg (s.im - q.im))]

private theorem tangent_sum (a : ℝ) (ha : 0 < a) (q : ℂ) (s : Multiset ℂ)
    (h : ∀ z ∈ s, a * normSq z ≤ z.re) :
    tangent a q s.sum ≤ s.card * (a * normSq q) := by
  induction s using Multiset.induction_on with
  | empty => simp [tangent]
  | cons z s ih =>
    have hz := tangent_le a ha q z (h z (by simp))
    specialize ih (fun x hx => h x (by simp [hx]))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.cast_add, Nat.cast_one]
    unfold tangent at *
    rw [add_re, add_im]
    linarith

theorem polar_split (p : ℂ[X]) (m : ℕ) (hm : 0 < m) (hd : p.natDegree ≤ m)
    (hp : ∀ z : ℂ, 0 < z.re → p.eval z ≠ 0)
    (y v : ℂ) (hy : 0 < y.re) (hv : 0 < v.re) :
    (m:ℂ) * p.eval y + (v-y) * p.derivative.eval y ≠ 0 := by
  have he := hp y hy
  have hn : p ≠ 0 := by intro h; simp [h] at he
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hm'' : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let s := p.roots.map fun z => 1 / (y-z)
  have hs : ∀ z ∈ s, y.re * normSq z ≤ z.re := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hz
    have hr' : r.re ≤ 0 := le_of_not_gt fun h => hp r h ((mem_roots hn).mp hr)
    rw [one_div, normSq_inv, inv_re, div_eq_mul_inv, sub_re]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (normSq_nonneg _))
  intro h
  rw [(IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum he] at h
  have hd' : (y-v) * s.sum = m := by
    apply mul_right_cancel₀ he
    change (m:ℂ) * p.eval y + (v-y) * (p.eval y * s.sum) = 0 at h
    linear_combination -h
  have hvy : y-v ≠ 0 := by intro h'; rw [h', zero_mul] at hd'; exact hm'' hd'.symm
  let q := (y-v)⁻¹
  have hsum : s.sum = (m:ℂ)*q := by
    rw [← hd']
    unfold q
    field_simp
  have hcard : s.card ≤ m := by simpa [s] using (card_roots' p).trans hd
  have hle := (tangent_sum _ hy q s hs).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hy.le (normSq_nonneg q)))
  rw [hsum, tangent, mul_re, mul_im, natCast_re, natCast_im, normSq_apply] at hle
  have hq : y.re * normSq q ≤ q.re := by
    apply le_of_mul_le_mul_left _ hm'
    rw [normSq_apply]
    linarith
  unfold q at hq
  rw [normSq_inv, inv_re, div_eq_mul_inv, sub_re] at hq
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (sub_lt_self _ hv)
    (inv_pos.mpr (normSq_pos.mpr hvy)))) hq

/-- Apply the functional in the inner variable to P(X)(X+y)^n. -/
def diagonal (ℓ : ℂ[X] →ₗ[ℂ] ℂ) : ℕ → ℂ[X] → ℂ[X]
  | 0, P => C (ℓ P)
  | n+1, P => X * diagonal ℓ n P + diagonal ℓ n (X * P)

variable (ℓ : ℂ[X] →ₗ[ℂ] ℂ)

theorem diagonal_degree (n : ℕ) (P : ℂ[X]) : (diagonal ℓ n P).natDegree ≤ n := by
  induction n generalizing P with
  | zero => simp [diagonal]
  | succ n ih =>
    rw [diagonal]
    apply natDegree_add_le_of_degree_le _ ((ih _).trans n.le_succ)
    apply natDegree_mul_le.trans
    rw [natDegree_X, add_comm]
    exact Nat.add_le_add_right (ih _) _

theorem diagonal_eval (n : ℕ) (P : ℂ[X]) (y : ℂ) :
    (diagonal ℓ n P).eval y = ℓ ((X + C y)^n * P) := by
  induction n generalizing P with
  | zero => simp [diagonal]
  | succ n ih =>
    rw [diagonal, eval_add, eval_mul, eval_X, ih, ih,
      show (X + C y)^(n+1) * P = C y * ((X + C y)^n * P) + (X + C y)^n * (X * P) by ring,
      map_add, C_mul', map_smul, smul_eq_mul]

theorem diagonal_derivative (n : ℕ) (P : ℂ[X]) :
    derivative (diagonal ℓ (n+1) P) = (n+1 : ℂ[X]) * diagonal ℓ n P := by
  induction n generalizing P with
  | zero => simp [diagonal, derivative_mul]
  | succ n ih =>
    rw [diagonal, derivative_add, derivative_mul, derivative_X, ih, ih, Nat.cast_succ]
    have he : diagonal ℓ (n+1) P = X * diagonal ℓ n P + diagonal ℓ n (X * P) := by rw [diagonal]
    rw [he]
    ring

private theorem split_diagonal (m : ℕ) (P : ℂ[X])
    (h : ∀ y : ℂ, 0 < y.re → ℓ ((X + C y)^(m+1) * P) ≠ 0)
    (v : ℂ) (hv : 0 < v.re) :
    ∀ y : ℂ, 0 < y.re → ℓ ((X + C y)^m * ((X + C v) * P)) ≠ 0 := by
  intro y hy
  have hs := polar_split _ (m+1) (Nat.succ_pos m) (diagonal_degree ℓ _ P)
    (by intro z hz; rw [diagonal_eval]; exact h z hz) y v hy hv
  rw [diagonal_derivative, eval_mul, eval_add, eval_natCast, eval_one, diagonal_eval,
    diagonal_eval, Nat.cast_succ] at hs
  have hid : (X + C y)^m * ((X + C v) * P) =
      (X + C y)^(m+1) * P + C (v-y) * ((X + C y)^m * P) := by
    rw [map_sub]; ring
  rw [hid, map_add, C_mul', map_smul, smul_eq_mul]
  intro hzero
  apply hs
  linear_combination ((m:ℂ)+1)*hzero

theorem polar (n : ℕ) (h : ∀ y : ℂ, 0 < y.re → ℓ ((X + C y)^n) ≠ 0)
    (s : Multiset ℂ) (hs : s.card = n) (hp : ∀ y ∈ s, 0 < y.re) :
    ℓ ((s.map fun y => X + C y).prod) ≠ 0 := by
  have aux (t : Multiset ℂ) (ht : ∀ y ∈ t, 0 < y.re) (m : ℕ) (hm : t.card + m = n) :
      ∀ y : ℂ, 0 < y.re → ℓ ((X + C y)^m * (t.map fun v => X + C v).prod) ≠ 0 := by
    induction t using Multiset.induction_on generalizing m with
    | empty =>
      simp only [Multiset.card_zero, zero_add] at hm
      simpa [hm] using h
    | cons v t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      simp only [Multiset.card_cons] at hm
      exact split_diagonal ℓ m _ (ih (fun z hz => ht z (by simp [hz])) (m+1)
        (by omega)) v (ht v (by simp))
  simpa using aux s hp 0 (by simp [hs]) 1 (by simp)

section Catalan
variable (hℓ : ∀ P : ℂ[X], 3 * ℓ (X * P) = ℓ ((4 - X^2) * derivative P))

include hℓ in
theorem catalan_step (n : ℕ) (y : ℂ) :
    ((n:ℂ)+1+3) * ℓ ((X+C y)^(n+2)) =
    (2*((n:ℂ)+1)+3) * y * ℓ ((X+C y)^(n+1)) +
    (4-y^2) * ((n:ℂ)+1) * ℓ ((X+C y)^n) := by
  have h := hℓ ((X+C y)^(n+1))
  rw [derivative_pow_succ, derivative_add, derivative_X, derivative_C, add_zero, mul_one,
    show X * (X+C y)^(n+1) = (X+C y)^(n+2) - C y * (X+C y)^(n+1) by ring,
    show (4-X^2) * (C ((n:ℂ)+1) * (X+C y)^n) =
      C ((n:ℂ)+1) * (C (4-y^2) * (X+C y)^n +
        C (2*y) * (X+C y)^(n+1) - (X+C y)^(n+2)) by
          simp only [map_sub, map_pow, map_ofNat, map_mul]
          ring] at h
  simp only [C_mul'] at h
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at h
  linear_combination h

include hℓ in
theorem catalan_one (y : ℂ) : ℓ ((X+C y)^1) = y * ℓ 1 := by
  have h := hℓ 1
  simp at h
  rw [pow_one, map_add, h, zero_add, ← mul_one (C y), C_mul', map_smul, smul_eq_mul]

include hℓ in
theorem catalan_deriv (n : ℕ) (y : ℂ) :
    ((n:ℂ)+3) * ℓ ((X+C y)^(n+1)) =
    (2*(n:ℂ)+3) * y * (diagonal ℓ n 1).eval y +
    (4-y^2) * (diagonal ℓ n 1).derivative.eval y := by
  rw [diagonal_eval, mul_one]
  cases n with
  | zero =>
    rw [diagonal, derivative_C, eval_zero, catalan_one ℓ hℓ]
    simp [mul_assoc]
  | succ n =>
    rw [diagonal_derivative, eval_mul, eval_add, eval_natCast, eval_one,
      diagonal_eval, mul_one, Nat.cast_succ, ← mul_assoc (4-y^2)]
    exact catalan_step ℓ hℓ n y

include hℓ in
theorem catalan_parity (n : ℕ) (y : ℂ) :
    ℓ ((X+C (-y))^n) = (-1:ℂ)^n * ℓ ((X+C y)^n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [catalan_one ℓ hℓ, catalan_one ℓ hℓ]; ring
  | more n ih ih' =>
    have hn : ((n:ℂ)+1+3) ≠ 0 := by
      intro hx
      have he := congrArg re hx
      simp at he
      linarith [(Nat.cast_nonneg (α := ℝ) n)]
    apply mul_left_cancel₀ hn
    rw [catalan_step ℓ hℓ, ih, ih', mul_left_comm ((n:ℂ)+1+3), catalan_step ℓ hℓ]
    ring

private theorem root_bound (y r : ℂ) (hy : 0 < y.re) (hr : r.re = 0) :
    -y.re ≤ ((4-y^2) * (1/(y-r))).re := by
  have h : 0 < (y-r).re := by simpa [hr] using hy
  have hn : y-r ≠ 0 := by intro he; simp [he] at h
  have he : (4-y^2) * (1/(y-r)) = -y-r + (4-r^2)*(y-r)⁻¹ := by
    field_simp
    ring
  rw [he, add_re, sub_re, neg_re, hr, sub_zero]
  apply le_add_of_nonneg_right
  rw [mul_re, sub_re, sub_im, sq, mul_re, mul_im, hr, inv_re]
  norm_num
  exact mul_nonneg (by nlinarith [sq_nonneg r.im]) (div_nonneg h.le (normSq_nonneg _))

private theorem roots_bound (y : ℂ) (hy : 0 < y.re) (s : Multiset ℂ)
    (hr : ∀ r ∈ s, r.re = 0) :
    -(s.card:ℝ) * y.re ≤ ((4-y^2) * (s.map fun r => 1/(y-r)).sum).re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons,
      Multiset.sum_cons, mul_add, add_re]
    linarith [root_bound y r hy (hr r (by simp)), ih (fun z hz => hr z (by simp [hz]))]

include hℓ in
theorem catalan_diag (h1 : ℓ 1 = 1) (n : ℕ) (y : ℂ) (hy : 0 < y.re) :
    ℓ ((X+C y)^n) ≠ 0 := by
  induction n generalizing y with
  | zero => simp [h1]
  | succ n ih =>
    let p := diagonal ℓ n 1
    have hp (z : ℂ) : p.eval z = ℓ ((X+C z)^n) := by simp [p, diagonal_eval]
    have he : p.eval y ≠ 0 := by rw [hp]; exact ih y hy
    have hn : p ≠ 0 := by intro h; simp [h] at he
    have hr : ∀ r ∈ p.roots, r.re = 0 := by
      intro r hr
      have h : p.eval r = 0 := (mem_roots hn).mp hr
      rw [hp] at h
      rcases lt_trichotomy r.re 0 with hl|hl|hl
      · exact (ih (-r) (by simpa) (by rw [catalan_parity ℓ hℓ, h, mul_zero])).elim
      · exact hl
      · exact (ih r hl h).elim
    have hb := roots_bound y hy _ hr
    have hc : (p.roots.card:ℝ) ≤ n := by
      exact_mod_cast (card_roots' p).trans (diagonal_degree ℓ n 1)
    intro hzero
    have hh := catalan_deriv ℓ hℓ n y
    rw [hzero, mul_zero, (IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum he] at hh
    have hz : (2*(n:ℂ)+3) * y + (4-y^2) * (p.roots.map fun r => 1/(y-r)).sum = 0 := by
      apply mul_right_cancel₀ he
      linear_combination -hh
    have hreal := congrArg re hz
    rw [add_re, mul_re, add_re, mul_re, add_im, mul_im, natCast_re, natCast_im] at hreal
    norm_num at hreal hb
    nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
end Catalan

end Fisk
