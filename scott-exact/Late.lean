module

public import Pairing
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

noncomputable section
open Finset intervalIntegral
namespace TwoColours

def primitive (n j : ℕ) (y : ℝ) := ∫ u in (0:ℝ)..y, u^j*(1-u)^(n-j-1)

theorem late_identity {n j : ℕ} (hj : j ≤ n) (y : ℝ) :
    y^j*(1-y)^(n-j) = (if j = 0 then 1 else 0) +
      j*primitive n (j-1) y - ((n:ℝ)-j)*primitive n j y := by
  let f := fun u : ℝ => u^j*(1-u)^(n-j)
  let a := fun u : ℝ => j*(u^(j-1)*(1-u)^(n-(j-1)-1))
  let b := fun u : ℝ => ((n:ℝ)-j)*(u^j*(1-u)^(n-j-1))
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have h (u : ℝ) : HasDerivAt f (a u-b u) u := by
    have h' := ((hasDerivAt_id' u).pow j).mul (((hasDerivAt_id' u).const_sub 1).pow (n-j))
    convert h' using 1
    unfold a b
    rw [Nat.cast_sub hj]
    by_cases he : j = 0
    · subst j; simp
    · rw [show n-(j-1)-1=n-j by omega]
      simp only [Pi.pow_apply]
      ring
  have e := integral_eq_sub_of_hasDerivAt (f := f) (f' := fun u => a u-b u)
    (fun u _ => h u) ((ha.sub hb).intervalIntegrable 0 y)
  rw [integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)] at e
  unfold a b f at e
  rw [integral_const_mul,integral_const_mul] at e
  have he : (0:ℝ)^j*(1-0)^(n-j) = if j = 0 then 1 else 0 := by
    by_cases h : j = 0 <;> simp [h,zero_pow]
  rw [he] at e
  unfold primitive
  linarith only [e]

theorem late_formula {V : Type} [DecidableEq V] (T : Finset V) (W y : Finset V → ℝ) :
    ∑ J ∈ T.powerset, W J * (y J ^ J.card * (1-y J)^(T.card-J.card)) =
      W ∅ + ∑ J ∈ T.powerset, ∑ i ∈ T \ J,
        (W (insert i J) * primitive T.card J.card (y (insert i J)) -
          W J * primitive T.card J.card (y J)) := by
  apply late_pairing T (fun j J => W J * primitive T.card j (y J))
  intro J hJ
  simp only [late_identity (card_le_card hJ),card_eq_zero]
  split <;> ring

end TwoColours
