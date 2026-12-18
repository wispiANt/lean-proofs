module
public import Krivine.CertInverse
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Krivine
open PowerSeries

theorem neg_subst (g : PowerSeries ℝ) :
    subst (-(X : PowerSeries ℝ)) g = rescale (-1) g := by
  rw [rescale_eq_subst, neg_one_smul]

theorem forward_odd (x y : ℝ) :
    subst (-(X : PowerSeries ℝ)) (f x y) = -f x y := by
  rw [neg_subst]
  ext n
  rw [coeff_rescale, map_neg, f, coeff_mk]
  split
  · next h =>
    have ho : Odd n := Nat.odd_iff.mpr h
    rw [ho.neg_one_pow, neg_one_mul]
  · simp

theorem even_zero {x y : ℝ} {c : PowerSeries ℝ} (hc : Inverts x y c) (i : ℕ) :
    coeff (2*i) c = 0 := by
  have hc' := HasSubst.of_constantCoeff_zero' hc.1
  have hf := HasSubst.of_constantCoeff_zero' (forward x y).1
  have hn : HasSubst (-(X : PowerSeries ℝ)) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have he : subst (f x y) (subst (-(X : PowerSeries ℝ)) c) =
      subst (f x y) (-c) := by
    rw [subst_comp_subst_apply hn hf, ← coe_substAlgHom hf, map_neg, coe_substAlgHom,
      subst_X hf, ← forward_odd, ← subst_comp_subst_apply hf hn, hc.2.2, subst_X hn]
    rw [← coe_substAlgHom hf, map_neg, coe_substAlgHom, hc.2.2]
  have h := congrArg (subst c) he
  rw [subst_comp_subst_apply hf hc', subst_comp_subst_apply hf hc', hc.2.1,
    X_subst, X_subst, neg_subst] at h
  have h' := congrArg (coeff (2*i)) h
  rw [coeff_rescale, map_neg, pow_mul, neg_sq, one_pow, one_pow, one_mul] at h'
  linarith

end Krivine
