module

public import SavEight.PowersOfB

@[expose] public section

/-!
# The sums over pairs of vertices, length 7

Each count of walks with a prescribed repetition is a double sum of products of entries of powers
of `B`. The coefficients below were produced by a computer algebra script and are checked here.
-/

namespace SavchenkoEight
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsSign
variable {A : Matrix V V ℚ} (h : IsSign A)
include h

theorem eval_t7 : ∑ a, ∑ b, (bOf A * bOf A * (bOf A * bOf A)) a b * (bOf A * bOf A * bOf A) b a =
    -35*S4 A/128 + 7*S6 A/128 + ord V^7/128 - 7*ord V^6/128 + 21*ord V^5/128 - 35*ord V^4/128 + 35*ord V^3/128 - 15*ord V/128 := by
  have key := h.pair_sum (fun a b => (bOf A * bOf A * (bOf A * bOf A)) a b * (bOf A * bOf A * bOf A) b a)
    (ord V*(ord V^4 - 7*ord V^3 + 21*ord V^2 - 34*ord V + 30)/64) (3*(ord V^3 - 6*ord V^2 + 12*ord V - 10)/64) (-9/32) (0) (0) ((ord V^2 - 3*ord V + 3)/64) (3/64) (0) (1/16) (-1/4) (0) (0) (-(ord V^3 - 5*ord V^2 + 15)/64) (-1/64) (0) (by
      intro a b
      by_cases e : a = b
      · subst e
        simp only [h.Q_entry, h.R_entry, ite_true, h.M_diag, h.N_diag, h.diag]
        ring
      · simp only [h.Q_entry, h.R_entry, ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.N_skew a b,
          h.L_symm a b, h.skew a b]
        linear_combination (3/16) * h.sq a b e)
  linear_combination key / 2

theorem eval_c7 : ∑ a, ∑ b, (bOf A * bOf A) b a * ((bOf A * bOf A * bOf A) b a * bOf A a b) =
    S4 A*ord V/64 - 3*S4 A/64 - Th A/64 + ord V^5/64 - 3*ord V^4/64 - ord V^3/64 + 3*ord V/64 := by
  have key := h.pair_sum (fun a b => (bOf A * bOf A) b a * ((bOf A * bOf A * bOf A) b a * bOf A a b))
    (ord V^2*(ord V - 3)/32) (-ord V*(ord V - 6)/32) (-3/32) (0) (0) (0) (0) (0) (0) (ord V/32) (-1/32) (0) (-(ord V^2 - 3)/32) (0) (0) (by
      intro a b
      by_cases e : a = b
      · subst e
        simp only [h.B_entry, h.P_entry, h.Q_entry, ite_true, h.M_diag, h.N_diag, h.diag]
        ring
      · simp only [h.B_entry, h.P_entry, h.Q_entry, ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.N_skew a b,
          h.L_symm a b, h.skew a b]
        linear_combination ((9*mM A a b + 2*ord V^2 - 9*ord V + 6)/32) * h.sq a b e)
  linear_combination key / 2

theorem eval_d7 : ∑ a, ∑ b, (bOf A * bOf A) b a * ((bOf A * bOf A) a b * ((bOf A * bOf A) b a * bOf A a b)) =
    -K3 A/128 + 3*S4 A*ord V/128 - S4 A/32 + ord V^5/128 - ord V^4/32 + 3*ord V/128 := by
  have key := h.pair_sum (fun a b => (bOf A * bOf A) b a * ((bOf A * bOf A) a b * ((bOf A * bOf A) b a * bOf A a b)))
    (ord V^2*(ord V - 4)/64) (-ord V*(3*ord V - 8)/64) ((3*ord V - 4)/64) (-1/64) (0) (0) (0) (0) (0) (0) (0) (0) (3/64) (0) (0) (by
      intro a b
      by_cases e : a = b
      · subst e
        simp only [h.B_entry, h.P_entry, ite_true, h.M_diag, h.N_diag, h.diag]
        ring
      · simp only [h.B_entry, h.P_entry, ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.N_skew a b,
          h.L_symm a b, h.skew a b]
        linear_combination (-(-mM A a b^2 + 2*mM A a b*ord V - 6*mM A a b - ord V^2 + 6*ord V + 4*A a b^2 - 4)/32) * h.sq a b e)
  linear_combination key / 2

theorem eval_i7 : ∑ a, ∑ b, (bOf A * bOf A) a b * ((bOf A * bOf A) b a * bOf A b a) =
    S4 A/32 + ord V^4/32 - ord V^3/8 + 3*ord V/32 := by
  have key := h.pair_sum (fun a b => (bOf A * bOf A) a b * ((bOf A * bOf A) b a * bOf A b a))
    (ord V*(ord V - 4)/16) (-(ord V - 2)/8) (1/16) (0) (0) (0) (0) (0) (0) (0) (0) (0) (3/16) (0) (0) (by
      intro a b
      by_cases e : a = b
      · subst e
        simp only [h.B_entry, h.P_entry, ite_true, h.M_diag, h.N_diag, h.diag]
        ring
      · simp only [h.B_entry, h.P_entry, ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.N_skew a b,
          h.L_symm a b, h.skew a b]
        linear_combination (-1/4) * h.sq a b e)
  linear_combination key / 2

end IsSign
end SavchenkoEight
