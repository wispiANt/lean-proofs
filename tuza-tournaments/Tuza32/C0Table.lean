module

public import Tuza32.C0Weights
public import Tuza32.C0WW

@[expose] public section

/-!
# Tuza 32, `n ≡ 0 (mod 12)`: the type table evaluates to the compact weights

`table0_eval`: summing the tripole mixture `Gk` over lean11's type table for class `0`
(DesignSpec.lean `table 0`, the w11 type counts) gives `Qd · ∑ᵢ WWc i φ(i)`, with the compact
weights `WWc` of C0WW.lean (generated from symb.py, residue 0).
-/

open Finset

noncomputable section

namespace Tuza32.Margin.C0

open Tuza32.Margin Tuza32.Spec

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem table0_eval (t : ℕ) (κ : ℚ) (uO : Bool) (φ : ℕ → ℚ) (hk : κ < 9 * (t : ℚ) + 17) :
    ((table 0).map fun e => ((val (t : ℤ) e : ℤ) : ℚ) * Gk e.1 uO (3 * (t : ℚ) + 4) κ φ).sum =
      Qd (3 * (t : ℚ) + 4) κ * ∑ i ∈ range 4, WWc (t : ℚ) κ uO i * φ i := by
  have ht : (0 : ℚ) ≤ t := Nat.cast_nonneg t
  have hW := (WD_pos (t : ℚ) κ ht hk).ne'
  have hd : (3 * (t : ℚ) + 4) ≠ 0 := by positivity
  have hd2 : D2 (3 * (t : ℚ) + 4) ≠ 0 := by
    unfold D2
    exact mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))
  have hd3 : D3 (3 * (t : ℚ) + 4) ≠ 0 := by
    unfold D3
    exact mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith)))
      (ne_of_gt (by linarith))
  have eD2 : D2 (3 * (t : ℚ) + 4) = (3 * t + 4) * (3 * t + 3) := by unfold D2; ring
  have eD3 : D3 (3 * (t : ℚ) + 4) = (3 * t + 4) * (3 * t + 3) * (3 * t + 2) := by unfold D3; ring
  have h3 : (3 * (t : ℚ) + 3) ≠ 0 := ne_of_gt (by linarith)
  have h2 : (3 * (t : ℚ) + 2) ≠ 0 := ne_of_gt (by linarith)
  cases uO <;>
  · simp only [table, K, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val, Gk, innerS,
      fixO, Sa, Sb, Sc, S3, Multiset.sum_coe, Multiset.coe_card, Multiset.filter_coe, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil, List.filter_cons, List.filter_nil,
      Finset.mem_insert, Finset.mem_singleton, sum_range_succ, sum_range_zero, wPat, Bool.and_true,
      Bool.and_false, Bool.true_and, WWc, WN, Qd]
    norm_num [wP0, wP1, wP2, wP11, wG, wD, F2, F3, eD2, eD3]
    field_simp
    simp only [WD]
    ring

end Tuza32.Margin.C0

end
