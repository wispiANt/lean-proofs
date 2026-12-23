module

public import SavEight.PowersOfB

@[expose] public section

/-!
# The sums over pairs of vertices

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

theorem eval_t8 : ∑ a, ∑ b, (bOf A * bOf A * (bOf A * bOf A)) a b * (bOf A * bOf A * (bOf A * bOf A)) b a =
    35*S4 A/128 - 7*S6 A/64 + S8 A/256 + ord V^8/256 - ord V^7/32 + 7*ord V^6/64 - 7*ord V^5/32 + 35*ord V^4/128 - 7*ord V^3/32 + 21*ord V/256 := by
  have key := h.pair_sum (fun a b => (bOf A * bOf A * (bOf A * bOf A)) a b * (bOf A * bOf A * (bOf A * bOf A)) b a)
    (ord V*(ord V^2 - 4*ord V + 6)*(ord V^3 - 4*ord V^2 + 6*ord V - 8)/128) (-3*(ord V - 2)*(ord V^2 - 2*ord V + 2)/32) (9/32) (0) (0) ((ord V - 2)*(ord V^2 - 2*ord V + 2)/64) (-3/32) (1/128) (-1/8) (1/4) (0) (0) ((2*ord V^3 - 8*ord V^2 + 21)/128) (1/64) (0) (by
      intro a b
      by_cases e : a = b
      · subst e
        simp only [h.R_entry, ite_true, h.M_diag, h.N_diag, h.diag]
        ring
      · simp only [h.R_entry, ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.N_skew a b,
          h.L_symm a b, h.skew a b]
        linear_combination (-1/8) * h.sq a b e)
  linear_combination key / 2

theorem eval_c : ∑ a, ∑ b, (bOf A * bOf A) b a * ((bOf A * bOf A * (bOf A * bOf A)) b a * bOf A a b) =
    -S4 A*ord V/32 + 5*S4 A/128 - S6 A/128 + Th A/32 + ord V^6/128 - ord V^5/32 + 5*ord V^4/128 + ord V^3/32 - 3*ord V/64 := by
  have key := h.pair_sum (fun a b => (bOf A * bOf A) b a * ((bOf A * bOf A * (bOf A * bOf A)) b a * bOf A a b))
    (ord V^2*(ord V^2 - 4*ord V + 6)/64) (-ord V*(ord V^2 - 4*ord V + 12)/64) (3/32) (0) (0) (ord V/64) (-1/64) (0) (0) (-ord V/16) (1/16) (0) (-(ord V^3 - 4*ord V^2 + 6)/64) (-1/64) (0) (by
      intro a b
      by_cases e : a = b
      · subst e
        simp only [h.B_entry, h.P_entry, h.R_entry, ite_true, h.M_diag, h.N_diag, h.diag]
        ring
      · simp only [h.B_entry, h.P_entry, h.R_entry, ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.N_skew a b,
          h.L_symm a b, h.skew a b]
        linear_combination ((mL A a b - 8*mM A a b + ord V^3 - 4*ord V^2 + 8*ord V - 4)/32) * h.sq a b e)
  linear_combination key / 2

theorem eval_d : ∑ a, ∑ b, (bOf A * bOf A) b a * ((bOf A * bOf A) a b * ((bOf A * bOf A * bOf A) b a * bOf A a b)) =
    3*K3 A/256 + S4 A*ord V^2/128 - 13*S4 A*ord V/256 + 3*S4 A/64 - Th A*ord V/128 + Th A/64 + X A/256 + ord V^6/256 - 7*ord V^5/256 + 3*ord V^4/64 + 3*ord V^3/256 - 9*ord V/256 := by
  have key := h.pair_sum (fun a b => (bOf A * bOf A) b a * ((bOf A * bOf A) a b * ((bOf A * bOf A * bOf A) b a * bOf A a b)))
    (ord V^2*(ord V - 4)*(ord V - 3)/128) (-ord V*(2*ord V^2 - 13*ord V + 24)/128) ((ord V^2 - 9*ord V + 12)/128) (3/128) (0) (0) (0) (0) (0) (ord V*(ord V - 4)/128) (-(ord V - 2)/64) (1/128) (3*(ord V^2 - 3)/128) (0) (0) (by
      intro a b
      by_cases e : a = b
      · subst e
        simp only [h.B_entry, h.P_entry, h.Q_entry, ite_true, h.M_diag, h.N_diag, h.diag]
        ring
      · simp only [h.B_entry, h.P_entry, h.Q_entry, ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.N_skew a b,
          h.L_symm a b, h.skew a b]
        linear_combination ((-3*mM A a b^2 + 6*mM A a b*ord V - 24*mM A a b - 7*ord V^2 + 24*ord V - 4*mN A a b*A a b + 12*A a b^2 - 12)/128) * h.sq a b e)
  linear_combination key / 2

theorem eval_e : ∑ a, ∑ b, (bOf A * bOf A) b a * ((bOf A * bOf A * bOf A) a b * ((bOf A * bOf A) b a * bOf A a b)) =
    3*K3 A/256 - 9*S4 A*ord V/256 + 3*S4 A/128 + Th A*ord V/128 - X A/256 + ord V^6/256 - 3*ord V^5/256 + 3*ord V^4/128 - ord V^3/256 - 3*ord V/256 := by
  have key := h.pair_sum (fun a b => (bOf A * bOf A) b a * ((bOf A * bOf A * bOf A) a b * ((bOf A * bOf A) b a * bOf A a b)))
    (ord V^2*(ord V^2 - 3*ord V + 6)/128) (-ord V*(2*ord V^2 - 9*ord V + 12)/128) ((ord V^2 - 9*ord V + 6)/128) (3/128) (0) (0) (0) (0) (0) (-ord V^2/128) (ord V/64) (-1/128) (-(ord V^2 + 3)/128) (0) (0) (by
      intro a b
      by_cases e : a = b
      · subst e
        simp only [h.B_entry, h.P_entry, h.Q_entry, ite_true, h.M_diag, h.N_diag, h.diag]
        ring
      · simp only [h.B_entry, h.P_entry, h.Q_entry, ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.N_skew a b,
          h.L_symm a b, h.skew a b]
        linear_combination ((-9*mM A a b^2 - 4*mM A a b*ord V^2 + 18*mM A a b*ord V - 24*mM A a b + 4*ord V^3 - 13*ord V^2 + 24*ord V - 4*mN A a b*A a b + 12*A a b^2 - 12)/128) * h.sq a b e)
  linear_combination key / 2

theorem eval_f : ∑ a, ∑ b, (bOf A * bOf A) a b * ((bOf A * bOf A * bOf A) a b * ((bOf A * bOf A) b a * bOf A b a)) =
    3*K3 A/256 + S4 A*ord V^2/128 - 13*S4 A*ord V/256 + 3*S4 A/64 - Th A*ord V/128 + Th A/64 + X A/256 + ord V^6/256 - 7*ord V^5/256 + 3*ord V^4/64 + 3*ord V^3/256 - 9*ord V/256 := by
  have key := h.pair_sum (fun a b => (bOf A * bOf A) a b * ((bOf A * bOf A * bOf A) a b * ((bOf A * bOf A) b a * bOf A b a)))
    (ord V^2*(ord V - 4)*(ord V - 3)/128) (-ord V*(2*ord V^2 - 13*ord V + 24)/128) ((ord V^2 - 9*ord V + 12)/128) (3/128) (0) (0) (0) (0) (0) (ord V*(ord V - 4)/128) (-(ord V - 2)/64) (1/128) (3*(ord V^2 - 3)/128) (0) (0) (by
      intro a b
      by_cases e : a = b
      · subst e
        simp only [h.B_entry, h.P_entry, h.Q_entry, ite_true, h.M_diag, h.N_diag, h.diag]
        ring
      · simp only [h.B_entry, h.P_entry, h.Q_entry, ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.N_skew a b,
          h.L_symm a b, h.skew a b]
        linear_combination ((-3*mM A a b^2 + 6*mM A a b*ord V - 24*mM A a b - 7*ord V^2 + 24*ord V - 4*mN A a b*A a b + 12*A a b^2 - 12)/128) * h.sq a b e)
  linear_combination key / 2

theorem eval_g : ∑ a, ∑ b, (bOf A * bOf A * bOf A) b a * ((bOf A * bOf A * bOf A) b a * bOf A a b) =
    S4 A*ord V^2/64 - 3*S4 A*ord V/64 + 9*S4 A/128 + S6 A/128 + 3*Th A/64 + ord V^6/128 - 7*ord V^5/128 + 9*ord V^4/128 + 3*ord V^3/64 - 9*ord V/128 := by
  have key := h.pair_sum (fun a b => (bOf A * bOf A * bOf A) b a * ((bOf A * bOf A * bOf A) b a * bOf A a b))
    (ord V^2*(ord V - 3)^2/64) (3*ord V*(ord V - 3)/32) (9/64) (0) (0) (0) (0) (0) (1/64) (ord V*(ord V - 3)/32) (3/32) (0) (-(ord V^2 - 3)^2/64) (0) (0) (by
      intro a b
      by_cases e : a = b
      · subst e
        simp only [h.B_entry, h.Q_entry, ite_true, h.M_diag, h.N_diag, h.diag]
        ring
      · simp only [h.B_entry, h.Q_entry, ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.N_skew a b,
          h.L_symm a b, h.skew a b]
        linear_combination (-3*(6*mM A a b + 2*ord V^2 - 6*ord V + 3)/64) * h.sq a b e)
  linear_combination key / 2

theorem eval_h : ∑ a, ∑ b, (bOf A * bOf A) a b * ((bOf A * bOf A) b a * ((bOf A * bOf A) a b * (bOf A * bOf A) b a)) =
    -K3 A*ord V/64 + K3 A/32 + K4 A/256 + 3*S4 A*ord V^2/128 - 3*S4 A*ord V/32 + S4 A/16 + ord V^6/256 - ord V^5/32 + ord V^4/16 - 9*ord V/256 := by
  have key := h.pair_sum (fun a b => (bOf A * bOf A) a b * ((bOf A * bOf A) b a * ((bOf A * bOf A) a b * (bOf A * bOf A) b a)))
    (ord V^2*(ord V - 4)^2/128) (-ord V*(ord V - 4)*(ord V - 2)/32) ((3*ord V^2 - 12*ord V + 8)/64) (-(ord V - 2)/32) (1/128) (0) (0) (0) (0) (0) (0) (0) (-9/128) (0) (0) (by
      intro a b
      by_cases e : a = b
      · subst e
        simp only [h.P_entry, ite_true, h.M_diag, h.N_diag, h.diag]
        ring
      · simp only [h.P_entry, ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.N_skew a b,
          h.L_symm a b, h.skew a b]
        linear_combination ((-mM A a b^2 + 2*mM A a b*ord V - 4*mM A a b - ord V^2 + 4*ord V + 2*A a b^2 - 2)/16) * h.sq a b e)
  linear_combination key / 2

theorem eval_i : ∑ a, ∑ b, (bOf A * bOf A) a b * ((bOf A * bOf A * bOf A) b a * bOf A b a) =
    -S4 A*ord V/64 - 3*S4 A/64 + Th A/64 + ord V^5/64 - 3*ord V^4/64 + 5*ord V^3/64 - 3*ord V/64 := by
  have key := h.pair_sum (fun a b => (bOf A * bOf A) a b * ((bOf A * bOf A * bOf A) b a * bOf A b a))
    (ord V*(ord V^2 - 3*ord V + 6)/32) (-(ord V^2 - 6*ord V + 6)/32) (-3/32) (0) (0) (0) (0) (0) (0) (-ord V/32) (1/32) (0) (-(ord V^2 + 3)/32) (0) (0) (by
      intro a b
      by_cases e : a = b
      · subst e
        simp only [h.B_entry, h.P_entry, h.Q_entry, ite_true, h.M_diag, h.N_diag, h.diag]
        ring
      · simp only [h.B_entry, h.P_entry, h.Q_entry, ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.N_skew a b,
          h.L_symm a b, h.skew a b]
        linear_combination ((3*mM A a b + 2*ord V^2 - 3*ord V + 6)/32) * h.sq a b e)
  linear_combination key / 2

theorem eval_l : ∑ a, ∑ b, (bOf A * bOf A) a b * ((bOf A * bOf A) b a * (bOf A * bOf A) b a) =
    -K3 A/64 + 3*S4 A*ord V/64 - 3*S4 A/32 + ord V^5/64 - 3*ord V^4/32 + ord V^3/8 - 3*ord V/64 := by
  have key := h.pair_sum (fun a b => (bOf A * bOf A) a b * ((bOf A * bOf A) b a * (bOf A * bOf A) b a))
    (ord V*(ord V - 4)*(ord V - 2)/32) (-(3*ord V^2 - 12*ord V + 8)/32) (3*(ord V - 2)/32) (-1/32) (0) (0) (0) (0) (0) (0) (0) (0) (-3/32) (0) (0) (by
      intro a b
      by_cases e : a = b
      · subst e
        simp only [h.P_entry, ite_true, h.M_diag, h.N_diag, h.diag]
        ring
      · simp only [h.P_entry, ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.N_skew a b,
          h.L_symm a b, h.skew a b]
        linear_combination ((mM A a b - ord V + 2)/8) * h.sq a b e)
  linear_combination key / 2

theorem eval_m : ∑ a, ∑ b, (bOf A * bOf A) a b * (bOf A * bOf A) b a =
    S4 A/16 + ord V^4/16 - ord V^3/4 + 3*ord V/16 := by
  have key := h.pair_sum (fun a b => (bOf A * bOf A) a b * (bOf A * bOf A) b a)
    (ord V*(ord V - 4)/8) (-(ord V - 2)/4) (1/8) (0) (0) (0) (0) (0) (0) (0) (0) (0) (3/8) (0) (0) (by
      intro a b
      by_cases e : a = b
      · subst e
        simp only [h.P_entry, ite_true, h.M_diag, h.N_diag, h.diag]
        ring
      · simp only [h.P_entry, ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.N_skew a b,
          h.L_symm a b, h.skew a b]
        linear_combination (-1/2) * h.sq a b e)
  linear_combination key / 2

end IsSign
end SavchenkoEight
