module

public import Four.CyclicTrace

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace UI4.Deriv
noncomputable section
variable {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
local notation "M" => Mat (Fin n × d) ℂ
local notation "E" => coord d ℂ (n := n)

lemma multiplier_cont {B C D : ℝ → M} (hb : Continuous B) (hc : Continuous C)
    (hd : Continuous D) :
    Continuous (fun t => multiplier E (B t) (C t) (D t)) := by
  unfold multiplier
  have scale (r : ℝ) (f : ℝ → M) (hf : Continuous f) : Continuous (fun t => r • f t) :=
    hf.const_smul r
  apply scale
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ => ?_
  split_ifs
  · fun_prop
  · exact continuous_const

lemma cycle_cont {A B C D : ℝ → M} (ha : Continuous A) (hb : Continuous B)
    (hc : Continuous C) (hd : Continuous D) :
    Continuous (fun t => cycle (A t) (B t) (C t) (D t)) := by
  have h := ha.mul (multiplier_cont hb hc hd)
  let g : M →L[ℝ] ℝ := RCLike.reCLM.comp
    (Matrix.traceLinearMap (Fin n × d) ℝ ℂ).toContinuousLinearMap
  exact g.continuous.comp h

lemma path_cont {B X : ℝ → M} (hb : Continuous B) (hx : Continuous X) :
    Continuous (fun t => cycle (B t) (X t) (X t) (X t)) := cycle_cont hb hx hx hx
