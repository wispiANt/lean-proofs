module

public import SavEight.Incl8

@[expose] public section

/-!
# Closed walks of length 8 with repeated vertices, as matrix sums

The tuple sums follow `conjectures/SavchenkoSix/TupleSums.lean` in `aliromman/math`
(Apache-2.0), commit `ef01461`.

Portions Copyright 2026 Ali Romman, licensed under the Apache License 2.0 (see
`LICENSE-SavchenkoSix`). Changed: extended from length 6 to length 8 and to rational entries.
-/

namespace SavchenkoEight
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem sum_cons (n : ℕ) (f : (Fin (n + 1) → V) → ℚ) :
    ∑ x, f x = ∑ a, ∑ p : Fin n → V, f (Fin.cons a p) := by
  simpa [Fin.consEquiv, Fintype.sum_prod_type] using
    ((Fin.consEquiv (fun _ ↦ V)).sum_comp f).symm

omit [DecidableEq V] in
theorem sum_eight (g : V → V → V → V → V → V → V → V → ℚ) :
    ∑ x : Fin 8 → V, g (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, ∑ r, ∑ s, g a b c d p q r s := by
  simp only [sum_cons, Fintype.sum_unique]
  rfl

/-- Closed walks as a function of the eight vertices. -/
def w8 (B : Matrix V V ℚ) (a b c d p q r s : V) : ℚ :=
  B a b * B b c * B c d * B d p * B p q * B q r * B r s * B s a

omit [Fintype V] [DecidableEq V] in
theorem walk_eq (B : Matrix V V ℚ) (x : Fin 8 → V) :
    walk B x = w8 B (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) := by
  unfold walk w8
  rw [Fin.prod_univ_eight]; rfl

omit [DecidableEq V] in
theorem move1 (f : V → V → ℚ) : ∑ a, ∑ b, f a b = ∑ b, ∑ a, f a b := sum_comm

omit [DecidableEq V] in
theorem move3 (f : V → V → V → V → ℚ) :
    ∑ p, ∑ b, ∑ c, ∑ d, f p b c d = ∑ b, ∑ c, ∑ d, ∑ p, f p b c d := by
  rw [sum_comm]; apply sum_congr rfl; intro b _
  rw [sum_comm]; apply sum_congr rfl; intro c _
  exact sum_comm

/-- `P, Q, R, U` are the second to fifth powers of the 0/1 matrix `B`, written as path sums. -/
structure Powers (B P Q R U : Matrix V V ℚ) : Prop where
  sq : ∀ a b, B a b * B a b = B a b
  two : ∀ a b, P a b = ∑ x, B a x * B x b
  three : ∀ a b, Q a b = ∑ x, ∑ y, B a x * B x y * B y b
  four : ∀ a b, R a b = ∑ x, ∑ y, ∑ z, B a x * B x y * B y z * B z b
  five : ∀ a b, U a b = ∑ x, ∑ y, ∑ z, ∑ t, B a x * B x y * B y z * B z t * B t b

omit [DecidableEq V] in
theorem Powers.mk' {B : Matrix V V ℚ} (sq : ∀ a b, B a b * B a b = B a b) :
    Powers B (B * B) (B * B * B) (B * B * (B * B)) (B * B * (B * B) * B) := by
  have p3 : ∀ a b, (B * B * B) a b = ∑ x, ∑ y, B a x * B x y * B y b := by
    intro a b; simp only [Matrix.mul_apply, sum_mul]; exact sum_comm
  have p4 : ∀ a b, (B * B * (B * B)) a b = ∑ x, ∑ y, ∑ z, B a x * B x y * B y z * B z b := by
    intro a b
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    simp only [p3, sum_mul]
    rw [sum_comm]; apply sum_congr rfl; intro x _
    exact sum_comm
  refine ⟨sq, fun a b => Matrix.mul_apply, p3, p4, ?_⟩
  intro a b
  rw [Matrix.mul_apply]
  simp only [p4, sum_mul]
  rw [sum_comm]; apply sum_congr rfl; intro x _
  rw [sum_comm]; apply sum_congr rfl; intro y _
  exact sum_comm

variable {B P Q R U : Matrix V V ℚ}

omit [DecidableEq V] in
theorem sum_t8 (h : Powers B P Q R U) :
    ∑ x, walk B x = ∑ a, ∑ p, R a p * R p a := by
  simp only [walk_eq]
  rw [sum_eight (fun a b c d p q r s => w8 B a b c d p q r s)]
  simp only [h.four]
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
  apply sum_congr rfl; intro s _
  unfold w8
  ring

theorem sum_a (h : Powers B P Q R U) :
    ∑ x, t_a B x = ∑ a, Q a a * U a a := by
  simp only [t_a, walk_eq]
  rw [sum_eight (fun a b c d p q r s => if a = d then w8 B a b c d p q r s else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.three, h.five]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro s _
  unfold w8
  ring

theorem sum_b (h : Powers B P Q R U) :
    ∑ x, t_b B x = ∑ a, R a a * R a a := by
  simp only [t_b, walk_eq]
  rw [sum_eight (fun a b c d p q r s => if a = p then w8 B a b c d p q r s else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.four]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro s _
  unfold w8
  ring

theorem sum_c (h : Powers B P Q R U) :
    ∑ x, t_c B x = ∑ a, ∑ b, P b a * (R b a * B a b) := by
  simp only [t_c, walk_eq, ite_and]
  rw [sum_eight (fun a b c d p q r s => if a = d then if b = p then w8 B a b c d p q r s else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.two, h.four]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro s _
  unfold w8
  linear_combination (B b c * B c a * B b q * B q r * B r s * B s a) * h.sq a b

theorem sum_d (h : Powers B P Q R U) :
    ∑ x, t_d B x = ∑ a, ∑ b, P b a * (P a b * (Q b a * B a b)) := by
  simp only [t_d, walk_eq, ite_and]
  rw [sum_eight (fun a b c d p q r s => if a = d then if b = q then w8 B a b c d p q r s else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.two, h.three]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro s _
  unfold w8
  ring

theorem sum_e (h : Powers B P Q R U) :
    ∑ x, t_e B x = ∑ a, ∑ b, P b a * (Q a b * (P b a * B a b)) := by
  simp only [t_e, walk_eq, ite_and]
  rw [sum_eight (fun a b c d p q r s => if a = d then if r = b then w8 B a b c d p q r s else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  simp only [h.two, h.three]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro s _
  unfold w8
  ring

theorem sum_f (h : Powers B P Q R U) :
    ∑ x, t_f B x = ∑ a, ∑ c, P a c * (Q a c * (P c a * B c a)) := by
  simp only [t_f, walk_eq, ite_and]
  rw [sum_eight (fun a b c d p q r s => if a = d then if c = r then w8 B a b c d p q r s else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.two, h.three]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  conv_rhs => rw [move1]
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro s _
  unfold w8
  ring

theorem sum_g (h : Powers B P Q R U) :
    ∑ x, t_g B x = ∑ a, ∑ b, Q b a * (Q b a * B a b) := by
  simp only [t_g, walk_eq, ite_and]
  rw [sum_eight (fun a b c d p q r s => if a = p then if b = q then w8 B a b c d p q r s else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.three]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro s _
  unfold w8
  linear_combination (B b c * B c d * B d a * B b r * B r s * B s a) * h.sq a b

theorem sum_h (h : Powers B P Q R U) :
    ∑ x, t_h B x = ∑ a, ∑ c, P a c * (P c a * (P a c * P c a)) := by
  simp only [t_h, walk_eq, ite_and]
  rw [sum_eight (fun a b c d p q r s => if a = p then if c = r then w8 B a b c d p q r s else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.two]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  conv_rhs => rw [move1]
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro s _
  unfold w8
  ring

theorem sum_i (h : Powers B P Q R U) :
    ∑ x, t_i B x = ∑ a, ∑ c, P a c * (Q c a * B c a) := by
  simp only [t_i, walk_eq, ite_and]
  rw [sum_eight (fun a b c d p q r s => if a = d then if b = p then if c = q then w8 B a b c d p q r s else 0 else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.two, h.three]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  conv_rhs => rw [move1]
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro s _
  unfold w8
  linear_combination (B b c * B c a * B b c * B c r * B r s * B s a) * h.sq a b + (B c a * B c r * B r s * B s a * B a b) * h.sq b c

theorem sum_j (h : Powers B P Q R U) :
    ∑ x, t_j B x = ∑ a, ∑ b, ∑ c, P b c * (P c a * (B a b * B b c * B c a)) := by
  simp only [t_j, walk_eq, ite_and]
  rw [sum_eight (fun a b c d p q r s => if a = d then if b = p then if c = r then w8 B a b c d p q r s else 0 else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.two]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro s _
  unfold w8
  linear_combination (B b c * B c a * B b q * B q c * B c s * B s a) * h.sq a b

theorem sum_k (h : Powers B P Q R U) :
    ∑ x, t_k B x = ∑ a, ∑ b, ∑ c, P a b * (P c a * (B a b * B b c * B c a)) := by
  simp only [t_k, walk_eq, ite_and]
  rw [sum_eight (fun a b c d p q r s => if a = d then if b = q then if c = r then w8 B a b c d p q r s else 0 else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.two]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro s _
  unfold w8
  linear_combination (B a b * B c a * B a p * B p b * B c s * B s a) * h.sq b c

theorem sum_l (h : Powers B P Q R U) :
    ∑ x, t_l B x = ∑ a, ∑ c, P a c * (P c a * P c a) := by
  simp only [t_l, walk_eq, ite_and]
  rw [sum_eight (fun a b c d p q r s => if a = p then if b = q then if c = r then w8 B a b c d p q r s else 0 else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.two]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  conv_rhs => rw [move1]
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  apply sum_congr rfl; intro s _
  unfold w8
  linear_combination (B b c * B c d * B d a * B b c * B c s * B s a) * h.sq a b + (B c d * B d a * B c s * B s a * B a b) * h.sq b c

theorem sum_m (h : Powers B P Q R U) :
    ∑ x, t_m B x = ∑ a, ∑ c, P a c * P c a := by
  simp only [t_m, walk_eq, ite_and]
  rw [sum_eight (fun a b c d p q r s => if a = p then if b = q then if c = r then if d = s then w8 B a b c d p q r s else 0 else 0 else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [h.two]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  conv_rhs => rw [move1]
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  unfold w8
  linear_combination (B b c * B c d * B d a * B b c * B c d * B d a) * h.sq a b + (B c d * B d a * B c d * B d a * B a b) * h.sq b c + (B d a * B d a * B a b * B b c) * h.sq c d + (B a b * B b c * B c d) * h.sq d a

end SavchenkoEight
