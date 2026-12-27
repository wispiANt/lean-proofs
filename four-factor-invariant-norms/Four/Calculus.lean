module

public import Four.CyclicTrace
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace UI4
noncomputable section
variable {n : ℕ} [NeZero n] {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 260000
set_option linter.unusedSectionVars false
local notation "M" => Mat (Fin n × d) ℂ
local notation "E" => coord d ℂ (n := n)

def traceMap : Mat d ℂ →L[ℝ] ℝ :=
  RCLike.reCLM.comp (Matrix.traceLinearMap d ℝ ℂ).toContinuousLinearMap

lemma deriv_scale {f : ℝ → M} {a : M} {s : ℝ} {r : ℝ} (h : HasDerivAt f a s) :
    HasDerivAt (fun t => r • f t) (r • a) s := h.const_smul r

lemma cycle_deriv {A B C D : ℝ → M} {a b c e : M} {s : ℝ}
    (ha : HasDerivAt A a s) (hb : HasDerivAt B b s) (hc : HasDerivAt C c s)
    (hd : HasDerivAt D e s) :
    HasDerivAt (fun t => cycle (A t) (B t) (C t) (D t))
      (cycle a (B s) (C s) (D s) + cycle (A s) b (C s) (D s) +
        cycle (A s) (B s) c (D s) + cycle (A s) (B s) (C s) e) s := by
  have h : HasDerivAt (fun t => multiplier E (B t) (C t) (D t))
      (multiplier E b (C s) (D s) + multiplier E (B s) c (D s) +
        multiplier E (B s) (C s) e) s := by
    simp only [multiplier,← smul_add,← sum_add_distrib]
    apply deriv_scale
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ =>
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun l _ => ?_
    split_ifs
    · have g := ((((((hasDerivAt_const s (E i)).fun_mul hb).fun_mul
        (hasDerivAt_const s (E j))).fun_mul hc).fun_mul
        (hasDerivAt_const s (E k))).fun_mul hd).fun_mul (hasDerivAt_const s (E l))
      simpa only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Matrix.add_mul] using g
    · simpa using hasDerivAt_const s (0 : M)
  have g := traceMap.hasFDerivAt.comp_hasDerivAt s (ha.fun_mul h)
  simp only [Matrix.mul_add,map_add,add_assoc] at g
  unfold cycle
  simp only [add_assoc]
  exact g

end
end UI4
