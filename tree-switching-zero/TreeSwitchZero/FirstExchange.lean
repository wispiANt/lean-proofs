module

public import TreeSwitchZero.PairedPeriod

@[expose] public section


/-! The first pair in any ordering introduces no parameter denominator.
The remaining labels are kept distinct even when row forms coincide. -/
namespace TreeSwitchZero.Residue
open Finset MvPolynomial
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (A : Paired I) (ha : ∀ i b, A i (i,b) ≠ 0)

include ha in
theorem ratio_ne (j : Col I) : ratio A j ≠ 0 :=
  div_ne_zero (inc_ne (row_ne A j.1 j (ha j.1 j.2))) (inc_ne (X_ne_zero _))

theorem first_span (j : Col I) : InSpan A (ratio A j)⁻¹ := by
  have ht : inc (∏ k ∈ univ.erase j, (X k : Pol (Col I))) ≠ 0 :=
    inc_ne (prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _)
  have e : basisRatio A {j.1} (univ.erase j) = (ratio A j)⁻¹ := by
    rw [basisRatio, coord, ← mul_prod_erase _ _ (mem_univ j), prod_singleton,
      map_mul, map_mul, mul_div_mul_right _ _ ht, ratio, inv_div]
  exact e ▸ InSpan.basic _ _

include ha in
theorem start_chain (j : Col I) (w : Vector (Col I)) (ss : List (Step (Col I)))
    (z : RatFun (Col I)) (tail : Chain (w + logarithm (ratio A j)) (ratio A j)⁻¹ ss z) :
    Chain w 1 (⟨ratio A j,(ratio A j)⁻¹,0⟩ :: ss) z := by
  exact ⟨ratio_ne A ha j, by simp [mul_inv_cancel₀ (ratio_ne A ha j)], tail⟩

/- Ordering independence of the multiplier, before uniqueness of the residue. -/
omit [DecidableEq I] in
theorem product_order (l : List (Col I)) (hl : l.Perm (univ : Finset (Col I)).toList) :
    (l.map (ratio A)).prod = ∏ j, ratio A j := by
  rw [(hl.map _).prod_eq, prod_map_toList]

end
end TreeSwitchZero.Residue
