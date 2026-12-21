module

public import TreeSwitchZero.Residue
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section


/-! Logarithmic derivatives on the rational function field. The quotient
rule is independent of the chosen denominator. -/
namespace TreeSwitchZero.Residue
open MvPolynomial
noncomputable section
variable {V : Type} [DecidableEq V]
abbrev RatFun (V : Type) := FractionRing (Pol V)
abbrev inc {V : Type} := algebraMap (Pol V) (RatFun V)

omit [DecidableEq V] in
lemma inc_ne {q : Pol V} (h : q ≠ 0) : inc q ≠ 0 :=
  mt IsFractionRing.to_map_eq_zero_iff.mp h

omit [DecidableEq V] in
theorem present (z : RatFun V) : ∃ p q : Pol V, q ≠ 0 ∧ inc p = z * inc q := by
  obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective (Pol V) z
  have hn := nonZeroDivisors.ne_zero hq
  exact ⟨p,q,hn,(div_eq_iff (inc_ne hn)).mp he⟩

theorem exists_logDeriv (i : V) (z : RatFun V) :
    ∃ d : RatFun V, ∀ p q : Pol V, inc p = z * inc q →
      d * inc q = inc (D i p) - z * inc (D i q) := by
  obtain ⟨a,b,hb,ha⟩ := present z
  refine ⟨(inc (D i a) - z * inc (D i b)) / inc b, ?_⟩
  intro p q hp
  have eq : a*q = p*b := by
    apply IsFractionRing.injective (Pol V) (RatFun V)
    change inc _ = inc _
    rw [map_mul, map_mul, ha, hp]
    ring
  have d := congrArg (fun x => inc (D i x)) eq
  rw [D_mul, D_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul, ha, hp] at d
  rw [div_mul_eq_mul_div, div_eq_iff (inc_ne hb)]
  linear_combination d

def logDeriv (i : V) (z : RatFun V) := (exists_logDeriv i z).choose

lemma rule (i : V) (z : RatFun V) (p q : Pol V) (hp : inc p = z * inc q) :
    logDeriv i z * inc q = inc (D i p) - z * inc (D i q) :=
  (exists_logDeriv i z).choose_spec p q hp

lemma log_product (i : V) (z u : RatFun V) :
    logDeriv i (z*u) = logDeriv i z * u + z * logDeriv i u := by
  obtain ⟨a,b,hb,ha⟩ := present z
  obtain ⟨p,q,hq,hp⟩ := present u
  have r := rule i (z*u) (a*p) (b*q) (by rw [map_mul, map_mul, ha, hp]; ring)
  rw [D_mul, D_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul,
    ha, hp] at r
  apply mul_right_cancel₀ (mul_ne_zero (inc_ne hb) (inc_ne hq))
  rw [r]
  linear_combination -u * inc q * (rule i z a b ha) - z * inc b * (rule i u p q hp)

lemma clear_term (i : V) (c : Exp V) (u : RatFun V) (r Q : Pol V)
    (hr : inc r = u * inc Q) :
    inc (num i c (monomial c 1 * r) Q) =
      inc (monomial c 1) * logDeriv i u * inc Q ^ 2 := by
  have hd : D i (monomial c 1) = C (c i : ℝ) * monomial c 1 := by
    rw [D_mono, C_mul_monomial]
  unfold num
  rw [D_mul, hd]
  simp only [map_sub, map_mul, map_add, hr]
  linear_combination -inc (monomial c 1) * inc Q * (rule i u r Q hr)

end
end TreeSwitchZero.Residue
