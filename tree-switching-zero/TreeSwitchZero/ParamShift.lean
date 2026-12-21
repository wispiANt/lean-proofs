module

public import TreeSwitchZero.ParamExact
public import TreeSwitchZero.ExchangeFlat

@[expose] public section


/-! Transport of a translated twist back to the original chart.
Multiplication by g absorbs the shift when d log g has the prescribed
constant coordinates in the logarithmic forms. -/
namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Primitive Primitive.Poly
noncomputable section
variable {J ι V : Type}

variable [Fintype J] [Fintype ι] [DecidableEq V] (e : J → V) (w : ι → Vector V)
    {g : RatFun V} {k : ι → ℝ}

lemma div_transport (hg : g ≠ 0)
    (hk : ∀ j, logarithm g j = ∑ a, scalar (k a) * w a j) (u : Vec J V) :
    div e (g • u) = g * (div e u + ∑ a, scalar (k a) * dot (w a ∘ e) u) := by
  have term (i) : logDeriv (e i) (g * u i) =
      g * (logDeriv (e i) (u i) + (∑ a, scalar (k a) * w a (e i)) * u i) := by
    rw [← hk, log_product, logarithm]
    field_simp
    ring
  simp only [div, dot, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    term, Function.comp_apply, ← mul_sum]
  congr 1
  rw [sum_add_distrib]
  congr 1
  simp only [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

omit [DecidableEq V] [Fintype ι] in
lemma dot_transport (v : Vec J V) (u : Vec J V) :
    dot v (g • u) = g * dot v u := by
  simp only [dot, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma rep_D_single (d : ι →₀ ℕ) (u : Vec J V) :
    rep ((upper e univ w).D (Finsupp.single d u)) =
      monomial d (div e u) + ∑ a, monomial (d + Finsupp.single a 1) (dot (w a ∘ e) u) := by
  change rep (lift (div e) (Finsupp.single d u) +
    wedge univ (fun a => dot (w a ∘ e)) (Finsupp.single d u)) = _
  rw [map_add,lift_single,wedge_single,map_sum]
  rfl

lemma transport_shift (hg : g ≠ 0)
    (hk : ∀ j, logarithm g j = ∑ a, scalar (k a) * w a j)
    (x : Poly ι (Vec J V)) :
    ExactTop e w (C g * (rep ((upper e univ w).D x) +
      ∑ a, C (scalar (k a)) * rep (lift (dot (w a ∘ e)) x))) := by
  induction x using Finsupp.induction with
  | zero => simpa using (exact_zero (e := e) (w := w))
  | single_add d u x _ _ ih =>
    simp only [map_add, mul_add, sum_add_distrib]
    rw [add_add_add_comm]
    rw [mul_add] at ih
    apply ExactTop.add _ ih
    refine ⟨Finsupp.single d (g • u), ?_⟩
    simp only [rep_D_single, lift_single, rep_single, div_transport e w hg hk,
      dot_transport, mul_add, mul_sum, C_mul_monomial, map_add, map_sum]
    ac_rfl

end
end TreeSwitchZero.Residue.Forms
