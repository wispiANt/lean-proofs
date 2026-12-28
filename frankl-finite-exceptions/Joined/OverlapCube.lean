module

public import Mathlib.Algebra.BigOperators.Fin
public import Joined.OverlapBit
public import Joined.OverlapTensor

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- Independent Bernoulli bits on the finite cube. -/
def bitCubeWeight {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, bernoulliWeight p (x i)

/-- Refresh each coordinate of the finite cube independently. -/
def bitCubeRefresh {n : ℕ} (p η : ℝ) (x y : Fin n → Bool) : ℝ :=
  ∏ i, bitRefresh p η (x i) (y i)

private theorem sum_cube_succ {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    (∑ x, f x) = ∑ x : Bool, ∑ y : Fin n → Bool, f (Fin.cons x y) := by
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => Bool).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem bitCubeWeight_cons {n : ℕ} (p : ℝ) (x : Bool) (y : Fin n → Bool) :
    bitCubeWeight p (Fin.cons x y) = bernoulliWeight p x * bitCubeWeight p y := by
  simp [bitCubeWeight, Fin.prod_univ_succ]

private theorem bitCubeRefresh_cons {n : ℕ} (p η : ℝ) (x x' : Bool) (y y' : Fin n → Bool) :
    bitCubeRefresh p η (Fin.cons x y) (Fin.cons x' y') =
      bitRefresh p η x x' * bitCubeRefresh p η y y' := by
  simp [bitCubeRefresh, Fin.prod_univ_succ]

/-- A fixed small refresh multiplier gives the fourth-moment estimate in
every dimension. This uses the two-point estimate and finite tensorization. -/
theorem bit_cube_refresh_fourth (p : ℝ) (hp0 : 1/16 ≤ p) (hp1 : p ≤ 15/16)
    (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    (∑ x, bitCubeWeight p x * (∑ y, bitCubeRefresh p (1/20) x y * f y)^4) ≤
      (∑ x, bitCubeWeight p x * (f x)^2)^2 := by
  induction n with
  | zero =>
    simp [bitCubeWeight, bitCubeRefresh, Fintype.sum_unique, ← pow_mul]
  | succ n ih =>
    have hμ (x : Bool) : 0 ≤ bernoulliWeight p x := by
      cases x <;> simp [bernoulliWeight] <;> linarith
    have hw (x : Fin n → Bool) : 0 ≤ bitCubeWeight p x :=
      prod_nonneg fun i _ => hμ (x i)
    have hop (x : Bool) (y : Fin n → Bool) :
        (∑ z, bitCubeRefresh p (1/20) (Fin.cons x y) z * f z) =
          ∑ u, bitRefresh p (1/20) x u * ∑ v, bitCubeRefresh p (1/20) y v * f (Fin.cons u v) := by
      rw [sum_cube_succ]
      simp_rw [bitCubeRefresh_cons, mul_sum, mul_assoc]
    calc
      _ = ∑ y : Fin n → Bool, bitCubeWeight p y * ∑ x : Bool, bernoulliWeight p x *
          (∑ u, bitRefresh p (1/20) x u * ∑ v, bitCubeRefresh p (1/20) y v * f (Fin.cons u v))^4 := by
        rw [sum_cube_succ, sum_comm]
        simp_rw [hop, bitCubeWeight_cons, mul_sum]
        exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
      _ ≤ (∑ u : Bool, bernoulliWeight p u *
          ∑ v : Fin n → Bool, bitCubeWeight p v * (f (Fin.cons u v))^2)^2 :=
        tensor_fourth_moment _ _ _ _ hw hμ hw _ _ (bit_refresh_fourth p hp0 hp1) ih
          (fun u v => f (Fin.cons u v))
      _ = _ := by
        rw [sum_cube_succ]
        simp_rw [bitCubeWeight_cons, mul_sum, mul_assoc]

end WindowSlices
