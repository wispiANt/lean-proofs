module

public import TreeSwitchZero.Logarithmic
public import TreeSwitchZero.Divergence

@[expose] public section


/-! Wu and Yang §3 in logarithmic coordinates. A closed twist gives
commuting coordinate operators. Thus the twisted divergence kills the
twisted boundary of any skew table. -/
namespace TreeSwitchZero.Residue
open Finset
noncomputable section
variable {V : Type} [DecidableEq V]

abbrev Vector (V : Type) := V → RatFun V

def Closed (w : Vector V) := ∀ i j, logDeriv i (w j) = logDeriv j (w i)

def op (w : Vector V) (i : V) : RatFun V →+ RatFun V where
  toFun z := logDeriv i z + w i * z
  map_zero' := by simp
  map_add' := by intros; rw [log_add, mul_add]; ring

lemma op_comm {w : Vector V} (hw : Closed w) (i j : V) (z : RatFun V) :
    op w i (op w j z) = op w j (op w i z) := by
  change logDeriv i (logDeriv j z + w j * z) + w i * (logDeriv j z + w j * z) =
    logDeriv j (logDeriv i z + w i * z) + w j * (logDeriv i z + w i * z)
  rw [log_add, log_add, log_product, log_product, hw i j, log_comm i j]
  ring

lemma op_shift (w : Vector V) (i : V) (g z : RatFun V) (hg : g ≠ 0) :
    op w i (g * z) = g * op (w + logarithm g) i z := by
  change logDeriv i (g*z) + w i * (g*z) =
    g * (logDeriv i z + (w i + logarithm g i)*z)
  rw [log_product]
  have e : logarithm g i * g = logDeriv i g := div_mul_cancel₀ _ hg
  linear_combination -z * e

lemma log_ratio (h b : RatFun V) (hh : h ≠ 0) (hb : b ≠ 0) :
    logarithm (h/b) = logarithm h - logarithm b := by
  ext i
  have he := log_product i (h/b) b
  rw [div_mul_cancel₀ h hb] at he
  apply mul_right_cancel₀ (div_ne_zero hh hb)
  rw [Pi.sub_apply, logarithm, div_mul_cancel₀ _ (div_ne_zero hh hb)]
  unfold logarithm
  field_simp
  field_simp at he
  linear_combination -he

variable [Fintype V]
def divergence (w : Vector V) : Vector V →+ RatFun V where
  toFun x := ∑ i, op w i (x i)
  map_zero' := by simp
  map_add' := by intros; simp [sum_add_distrib]

theorem div_shift (w : Vector V) (g : RatFun V) (hg : g ≠ 0) (x : Vector V) :
    divergence w (g • x) = g * divergence (w + logarithm g) x := by
  change ∑ i, op w i (g * x i) = g * ∑ i, op (w + logarithm g) i (x i)
  simp only [op_shift _ _ _ _ hg, mul_sum]

theorem div_boundary {w : Vector V} (hw : Closed w) (B : V → Vector V)
    (skew : ∀ i j, B i j = - B j i) :
    divergence w (fun i => divergence w (B i)) = 0 := by
  let s := ∑ i, ∑ j, op w i (op w j (B i j))
  have neg : s = -s := by
    unfold s
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [op_comm hw, skew i j, map_neg, map_neg]
  change ∑ i, op w i (∑ j, op w j (B i j)) = 0
  simp only [map_sum]
  change s = 0
  exact (mul_eq_zero.mp (show (2 : RatFun V) * s = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp neg)).resolve_left (by
      have hn := inc_ne (V := V) (show (2 : Pol V) ≠ 0 by
        intro h
        rw [one_add_one_eq_two.symm] at h
        have e := congrArg (MvPolynomial.eval (fun _ : V => (0 : ℝ))) h
        rw [map_add, map_one, map_zero] at e
        norm_num at e)
      rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two] at hn
      exact hn)

end
end TreeSwitchZero.Residue
