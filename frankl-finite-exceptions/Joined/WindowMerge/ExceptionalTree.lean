module

public import Joined.WindowMerge.UnevenTree

@[expose] public section

namespace WindowMerge

/-- The largest number of exceptional factors met on a root-to-leaf path. -/
noncomputable def MergeShape.exceptionalDepth (exc : MergeShape → Bool) (tree : MergeShape) : ℕ :=
  MergeShape.rec (motive := fun _ => ℕ) (fun _ => 0)
    (fun left right hleft hright => max hleft hright +
      (if exc (.split left right) then 1 else 0)) tree

/-- A bounded number of exceptional factors changes the balanced-tree bound
by a bounded multiplicative factor, including after the unit cap losses. -/
theorem balanced_tree_exceptional_power (A : ℕ) (hA : 2 ≤ A) (tree : MergeShape)
    (hbal : tree.IsBalanced A) (base R : ℝ) (hb : 0 ≤ base) (hR : 1 ≤ R)
    (moment loss : MergeShape → ℝ) (exc : MergeShape → Bool)
    (hU : ∀ t, 0 ≤ moment t) (hloss : ∀ t, 0 ≤ loss t ∧ loss t ≤ 1)
    (hleaf : ∀ extra, moment (.leaf extra) ≤ base * (.leaf extra : MergeShape).rows)
    (hstep : ∀ x y, moment (.split x y) ≤
      (3/2)*R^(if exc (.split x y) then 1 else 0 : ℕ)*(moment x+moment y)+loss (.split x y)) :
    moment tree ≤ R^(tree.exceptionalDepth exc) *
      ((base+1) * tree.rows * ((tree.rows : ℝ)/(A-1))^(3/5 : ℝ)) := by
  let V (t : MergeShape) := moment t / R^(t.exceptionalDepth exc)
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hVleaf (extra : ℕ) : V (.leaf extra) ≤ base * (.leaf extra : MergeShape).rows := by
    simpa [V, MergeShape.exceptionalDepth] using hleaf extra
  have hVstep (x y : MergeShape) : V (.split x y) ≤ (3/2)*(V x+V y)+loss (.split x y) := by
    let j := max (x.exceptionalDepth exc) (y.exceptionalDepth exc)
    let k : ℕ := if exc (.split x y) then 1 else 0
    have hden : 0 < R^(j+k) := pow_pos hRp _
    have hx : R^(x.exceptionalDepth exc) ≤ R^j := pow_le_pow_right₀ hR (le_max_left _ _)
    have hy : R^(y.exceptionalDepth exc) ≤ R^j := pow_le_pow_right₀ hR (le_max_right _ _)
    have hl : loss (.split x y) / R^(j+k) ≤ loss (.split x y) := by
      exact div_le_self (hloss _).1 (one_le_pow₀ hR)
    have hx' := div_le_div_of_nonneg_left (hU x) (pow_pos hRp _) hx
    have hy' := div_le_div_of_nonneg_left (hU y) (pow_pos hRp _) hy
    change moment (.split x y) / R^(j+k) ≤ _
    calc
      _ ≤ ((3/2)*R^k*(moment x+moment y)+loss (.split x y))/R^(j+k) :=
        div_le_div_of_nonneg_right (hstep x y) hden.le
      _ = (3/2)*(moment x/R^j+moment y/R^j)+loss (.split x y)/R^(j+k) := by
        rw [add_div, pow_add]
        field_simp
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hx' hy') (by norm_num)) hl
  have h := balanced_tree_power A hA tree hbal base hb V loss hloss hVleaf hVstep
  exact (div_le_iff₀ (pow_pos hRp _)).mp h |>.trans_eq (mul_comm _ _)


/-- Along a branch through integer halves, the row count minus one doubles
toward the root. This gives the geometric per-leaf sum of the mean errors. -/
theorem balanced_path_mean_error (A : ℕ) (hA : 2 ≤ A) (size : ℕ → ℕ)
    (hbase : A ≤ size 0) (hgrowth : ∀ j, 2*size j ≤ size (j+1)+1)
    (error : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (herr : ∀ j, error j ≤ C*(size j : ℝ)^(-2/5 : ℝ)) (depth : ℕ) :
    (∑ j ∈ Finset.range depth, error j) ≤
      C*((A : ℝ)-1)^(-2/5 : ℝ) / (1-(2 : ℝ)^(-2/5 : ℝ)) := by
  have hsize (j : ℕ) : 2^j*(A-1)+1 ≤ size j := by
    induction j with
    | zero => simpa [Nat.sub_add_cancel (by omega : 1 ≤ A)] using hbase
    | succ j ih =>
      rw [pow_succ, Nat.mul_comm (2^j) 2, Nat.mul_assoc]
      have H := hgrowth j
      omega
  have hA' : (0 : ℝ) < (A : ℝ)-1 := by
    have h : (1 : ℝ) < A := by exact_mod_cast (show 1 < A by omega)
    linarith
  have hcast (j : ℕ) : (2 : ℝ)^j*((A : ℝ)-1) ≤ size j := by
    have H : 2^j * (A-1) ≤ size j := (Nat.le_succ _).trans (hsize j)
    have H' : ((2^j*(A-1) : ℕ) : ℝ) ≤ (size j : ℝ) := by exact_mod_cast H
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one] using H'
  apply tree_mean_error error (C*((A : ℝ)-1)^(-2/5 : ℝ)) ((2 : ℝ)^(-2/5 : ℝ))
  · exact mul_nonneg hC (Real.rpow_nonneg hA'.le _)
  · positivity
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  · intro j
    calc
      _ ≤ C*(size j : ℝ)^(-2/5 : ℝ) := herr j
      _ ≤ C*((2 : ℝ)^j*((A : ℝ)-1))^(-2/5 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) hA') (hcast j) (by norm_num)) hC
      _ = _ := by
        rw [Real.mul_rpow (by positivity) hA'.le,
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm (j : ℝ) (-2/5 : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        ring

end WindowMerge
