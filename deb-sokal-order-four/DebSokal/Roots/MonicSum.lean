module

public import DebSokal.Roots.RightDerivative

/-!
# Monicity from a finite coefficient sum

A coefficient sum with leading coefficient one satisfies the recursive monicity predicate.
This permits synthetic division directly on the row polynomial.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Translate.Root
open Triangles Finset

lemma monic_sum (n : ℕ) (f : ℕ → ℝ) (h : f n=1) :
    Monic n (fun x => ∑ j ∈ range (n+1), f j * x^j) := by
  induction n generalizing f with
  | zero => simp [h]; exact .one
  | succ n ih =>
    convert Monic.step (f 0) (ih (fun j => f (j+1)) h) using 1
    funext x
    rw [sum_range_succ',mul_sum,add_comm]
    simp only [pow_zero,mul_one]
    congr 1
    exact sum_congr rfl fun j _ => by rw [pow_succ]; ring

end DebSokal.Translate.Root
