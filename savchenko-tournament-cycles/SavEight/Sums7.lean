module

public import SavEight.Incl7
public import SavEight.Sums8

@[expose] public section

/-!
# Closed walks of length 7 with repeated vertices, as matrix sums
Portions Copyright 2026 Ali Romman. Apache-2.0 (LICENSE-SavchenkoSix).
Changed via the length-eight version to handle seven positions.
-/

namespace SavchenkoEight
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem sum_seven (g : V → V → V → V → V → V → V → ℚ) :
    ∑ x : Fin 7 → V, g (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, ∑ r, g a b c d p q r := by
  simp only [sum_cons, Fintype.sum_unique]
  rfl

def w7 (B : Matrix V V ℚ) (a b c d p q r : V) : ℚ :=
  B a b * B b c * B c d * B d p * B p q * B q r * B r a

omit [Fintype V] [DecidableEq V] in
theorem walk7_eq (B : Matrix V V ℚ) (x : Fin 7 → V) :
    walk7 B x = w7 B (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  unfold walk7 w7
  rw [Fin.prod_univ_seven]; rfl

variable {B P Q R U : Matrix V V ℚ}

omit [DecidableEq V] in
theorem sum7_t (h : Powers B P Q R U) :
    ∑ x, walk7 B x = ∑ a, ∑ p, R a p * Q p a := by
  simp only [walk7_eq]
  rw [sum_seven (fun a b c d p q r => w7 B a b c d p q r)]
  simp only [h.three, h.four]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  conv_rhs => rw [move3]
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro r _
  unfold w7
  ring

theorem sum7_a (h : Powers B P Q R U) :
    ∑ x, t7_a B x = ∑ a, Q a a * R a a := by
  simp only [t7_a, walk7_eq]
  rw [sum_seven (fun a b c d p q r => if a = d then w7 B a b c d p q r else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.three, h.four]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro r _
  unfold w7
  ring

theorem sum7_c (h : Powers B P Q R U) :
    ∑ x, t7_c B x = ∑ a, ∑ b, P b a * (Q b a * B a b) := by
  simp only [t7_c, walk7_eq, ite_and]
  rw [sum_seven (fun a b c d p q r => if a = d then if b = p then w7 B a b c d p q r else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.two, h.three]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro r _
  unfold w7
  linear_combination (B b c * B c a * B b q * B q r * B r a) * h.sq a b

theorem sum7_d (h : Powers B P Q R U) :
    ∑ x, t7_d B x = ∑ a, ∑ b, P b a * (P a b * (P b a * B a b)) := by
  simp only [t7_d, walk7_eq, ite_and]
  rw [sum_seven (fun a b c d p q r => if a = d then if q = b then w7 B a b c d p q r else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  simp only [h.two]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro r _
  unfold w7
  ring

theorem sum7_i (h : Powers B P Q R U) :
    ∑ x, t7_i B x = ∑ a, ∑ c, P a c * (P c a * B c a) := by
  simp only [t7_i, walk7_eq, ite_and]
  rw [sum_seven (fun a b c d p q r => if a = d then if b = p then if c = q then w7 B a b c d p q r else 0 else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.two]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  conv_rhs => rw [move1]
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro r _
  unfold w7
  linear_combination (B b c * B c a * B b c * B c r * B r a) * h.sq a b + (B c a * B c r * B r a * B a b) * h.sq b c

end SavchenkoEight
