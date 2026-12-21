module

public import TreeSwitchZero.FormsPaired

@[expose] public section


/-! Uniqueness in §4.1, after clearing both the parameter denominator
and the common rational multiplier of the numerator space. -/
namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Primitive Primitive.Poly Substitution
noncomputable section
variable {J ι V : Type} [Fintype J] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {e : J → V} {a : ι → Pol V} {b : Pol V}

theorem unique_numerator (ha : ∀ i, a i ∈ Lin V ℝ) (hb : Generic (Lin V ℝ) univ a b)
    (g : Chart e univ (twist a b)) {q : MvPolynomial ι ℝ} (hq : q ≠ 0)
    (y : Poly ι (RatFun V)) (x : Poly ι (Vec J V))
    (h : rep ((upper e univ (twist a b)).D x) = extend q * rep y)
    (d : RatFun V) (hd : d ≠ 0)
    (H : Poly ι (Pol V)) (hm : ∀ k, H k ∈ numerators univ a)
    (he : ∀ k, inc (H k) = d * y k) : y = 0 := by
  apply g.compare hq y x h
  intro n hn
  have member (k) : (rep (part n H)).coeff k ∈ numerators univ a := by
    change part n H k ∈ _
    rw [part_apply]
    split
    · exact hm k
    · exact zero_mem _
  have eq : MvPolynomial.map inc (rep (part n H)) = C d * rep (part n y) := by
    ext k
    rw [coeff_map, coeff_C_mul]
    change inc (part n H k) = d * part n y k
    rw [part_apply, part_apply]
    split <;> simp [he]
  have hz := numerator_zero ha hb g.coord _ member (by rw [eq, map_mul, hn, mul_zero])
  rw [hz, map_zero] at eq
  have nd : (C d : MvPolynomial ι (RatFun V)) ≠ 0 := by simpa using hd
  exact rep.injective (by rw [map_zero]; exact (mul_eq_zero.mp eq.symm).resolve_left nd)

end
end TreeSwitchZero.Residue.Forms
