module

public import TreeSwitchZero.LinearRows

@[expose] public section


/-! Wu and Yang (3) in the chart omitting r. Add all other columns to
the reference column, factor out each row form, then subtract the first
logarithmic row from the rest. Both shears have determinant one. -/
namespace TreeSwitchZero.Residue.Forms
open Matrix Finset MvPolynomial Substitution
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

theorem shear_apply (r : V) (p : Slot r → Pol V) (hp : ∀ i, p i ∈ Lin V ℝ)
    (i : Slot r) (j : Slot r) :
    (weighted r p * shear (Other r) (RatFun V)) i j =
      Sum.elim (fun _ => inc (p i)) (fun k : Other r => logDeriv k.val (inc (p i))) j := by
  have row (k : Slot r) : weighted r p i k =
      scalar (unitCoeff (p i) (column r k)) * inc (X (column r k)) := by
    rw [weighted, mul_diagonal]
    rfl
  rw [Matrix.mul_apply]
  cases j with
  | inl j =>
    have one (k : Slot r) : shear (Other r) (RatFun V) k (.inl j) = 1 := by
      cases k <;> simp [shear]
    simp only [one,mul_one,row,Sum.elim_inl]
    exact (Fintype.sum_equiv (columnEquiv r) _ (fun k =>
      scalar (unitCoeff (p i) k) * inc (X k)) (fun _ => rfl)).trans (linear_rows (hp i)).1
  | inr j =>
    rw [sum_eq_single_of_mem (.inr j) (mem_univ _) (fun k _ h => by
      cases k with
      | inl => simp [shear]
      | inr k => simp [shear,show k ≠ j from fun e => h (by rw [e])])]
    simp only [shear,fromBlocks_apply₂₂,one_apply_eq,mul_one,row,Sum.elim_inr]
    exact (linear_rows (hp i)).2 _

theorem top_formula (r : V) (q : Pol V) (p : Other r → Pol V) (hq : q ∈ Lin V ℝ)
    (hn : q ≠ 0) (hp : ∀ i, p i ∈ Lin V ℝ) (hne : ∀ i, p i ≠ 0) :
    inc q * (∏ i, inc (p i)) *
        (Matrix.of fun i j : Other r =>
          logarithm (inc (p i)) j.val - logarithm (inc q) j.val).det =
      scalar (linDet r (Sum.elim (fun _ => q) p)) * inc (∏ j : V, X j) := by
  let f : Slot r → Pol V := Sum.elim (fun _ => q) p
  let D := Matrix.of fun i j : Other r =>
    logarithm (inc (p i)) j.val - logarithm (inc q) j.val
  let E := Matrix.of fun (_ : Unit) (j : Other r) => logarithm (inc q) j.val
  let U := shear (Other r) (RatFun V)
  have lin (i : Slot r) : f i ∈ Lin V ℝ := by cases i; exact hq; exact hp _
  have eq : weighted r f * U = diagonal (fun i => inc (f i)) *
      (U * fromBlocks 1 E 0 D) := by
    ext i j
    rw [diagonal_mul,show U = shear (Other r) (RatFun V) from rfl,shear_apply r f lin]
    simp only [shear,fromBlocks_multiply,one_mul,mul_one]
    cases i <;> cases j <;> simp [f,E,D,Matrix.mul_apply]
    all_goals rw [logarithm,mul_div_cancel₀ _ (inc_ne (by first | exact hn | exact hne _))]
  have ee := congrArg Matrix.det eq
  simp only [det_mul,U,shear_det,mul_one,one_mul,det_fromBlocks_zero₂₁,det_one,
    det_diagonal, Fintype.prod_sum_type, Fintype.prod_unique,weighted_det] at ee
  exact ee.symm

end
end TreeSwitchZero.Residue.Forms
