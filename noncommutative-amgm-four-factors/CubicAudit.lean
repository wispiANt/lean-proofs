module

import Cubic

open Matrix Cubic Recht
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

#print axioms Cubic.triples_eq
#print axioms Cubic.bounds
#print axioms Cubic.sandwich
#print axioms Cubic.Invariant.of_sandwich
#print axioms Cubic.Invariant.op_le
#print axioms Cubic.mixed
#print axioms Cubic.normalized
#print axioms Cubic.zhang
#print axioms Cubic.sharp
#print axioms Cubic.operator_norm
#print axioms Cubic.scale_obstruction

-- Check the public statements at both fields, including the order and norm instances.
variable {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ}

example (A : Fin n → Matrix d d ℝ) (hn : 3 ≤ n) (ha : ∀ i, (A i).PosSemidef) :
    -((coeff n * ‖S A‖^2) • S A) ≤ triples A ∧
    triples A ≤ (coeff n * ‖S A‖^2) • S A :=
  Cubic.sandwich hn fun i => (ha i).nonneg

example (A : Fin n → Matrix d d ℂ) (hn : 3 ≤ n) (ha : ∀ i, (A i).PosSemidef) :
    -((coeff n * ‖S A‖^2) • S A) ≤ triples A ∧
    triples A ≤ (coeff n * ‖S A‖^2) • S A :=
  Cubic.sandwich hn fun i => (ha i).nonneg

example (X Y Z : Matrix d d ℝ) (hx : X.PosSemidef) (hy : Y.PosSemidef) (hz : Z.PosSemidef)
    (N : Matrix d d ℝ → ℝ) (g : Invariant N) (h : Normalized N) :
    9 * N (X*Y*Z + X*Z*Y + Y*X*Z + Y*Z*X + Z*X*Y + Z*Y*X) ≤ 2 * N (X+Y+Z)^3 :=
  zhang hx.nonneg hy.nonneg hz.nonneg g h

example (X Y Z : Matrix d d ℂ) (hx : X.PosSemidef) (hy : Y.PosSemidef) (hz : Z.PosSemidef)
    (N : Matrix d d ℂ → ℝ) (g : Invariant N) (h : Normalized N) :
    9 * N (X*Y*Z + X*Z*Y + Y*X*Z + Y*Z*X + Z*X*Y + Z*Y*X) ≤ 2 * N (X+Y+Z)^3 :=
  zhang hx.nonneg hy.nonneg hz.nonneg g h
