module

public import Joined.WindowMerge.Tree

@[expose] public section

namespace WindowMerge

/-- The shape of a merge tree with a positive number of rows at each leaf. -/
inductive MergeShape where
  | leaf (extraRows : ℕ)
  | split (left right : MergeShape)

noncomputable def MergeShape.rows (tree : MergeShape) : ℕ :=
  MergeShape.rec (motive := fun _ => ℕ) (fun extra => extra+1)
    (fun _ _ left right => left+right) tree

noncomputable def MergeShape.height (tree : MergeShape) : ℕ :=
  MergeShape.rec (motive := fun _ => ℕ) (fun _ => 0)
    (fun _ _ left right => max left right+1) tree

/-- Record the two integer half-size inequalities at every split, and the
least size allowed at a leaf. -/
def MergeShape.IsBalanced (A : ℕ) (tree : MergeShape) : Prop :=
  MergeShape.rec (motive := fun _ => Prop) (fun extra => A ≤ extra+1)
    (fun left right hleft hright =>
      left.rows ≤ right.rows+1 ∧ right.rows ≤ left.rows+1 ∧ hleft ∧ hright) tree

/-- The height bound for uneven binary splitting with floor and ceiling halves. -/
theorem balanced_tree_height (A : ℕ) (hA : 1 ≤ A) (tree : MergeShape)
    (hbal : tree.IsBalanced A) :
    2^tree.height * (A-1) + 1 ≤ tree.rows := by
  induction tree with
  | leaf r => simpa [MergeShape.height, MergeShape.rows, MergeShape.IsBalanced, Nat.sub_add_cancel hA] using hbal
  | split left right ihL ihR =>
    obtain ⟨hl, hr, hL, hR⟩ := hbal
    have h₁ := ihL hL
    have h₂ := ihR hR
    change 2^(max left.height right.height + 1) * (A-1) + 1 ≤ left.rows + right.rows
    rcases le_total left.height right.height with h | h
    · rw [max_eq_right h, pow_succ, Nat.mul_comm (2^right.height) 2, Nat.mul_assoc]
      omega
    · rw [max_eq_left h, pow_succ, Nat.mul_comm (2^left.height) 2, Nat.mul_assoc]
      omega

/-- Sum the cap losses over the actual internal nodes, including uneven levels. -/
noncomputable def MergeShape.capBudget (loss : MergeShape → ℝ) (tree : MergeShape) : ℝ :=
  MergeShape.rec (motive := fun _ => ℝ) (fun _ => 0)
    (fun left right hleft hright => hleft+hright+loss (.split left right)) tree

/-- Uneven-height recursion with leaf cost proportional to the row count. -/
theorem uneven_tree_moment (base factor : ℝ) (hb : 0 ≤ base) (hf : 1 ≤ factor)
    (moment loss : MergeShape → ℝ) (hloss : ∀ tree, 0 ≤ loss tree)
    (hleaf : ∀ extra, moment (.leaf extra) ≤ base * (.leaf extra : MergeShape).rows)
    (hstep : ∀ x y, moment (.split x y) ≤ factor*(moment x+moment y)+loss (.split x y))
    (tree : MergeShape) :
    moment tree ≤ factor^tree.height * (base*tree.rows + tree.capBudget loss) := by
  have hbudget : ∀ t : MergeShape, 0 ≤ t.capBudget loss := by
    intro t
    induction t with
    | leaf r => exact le_rfl
    | split x y hx hy => exact add_nonneg (add_nonneg hx hy) (hloss _)
  have hfac : 0 ≤ factor := zero_le_one.trans hf
  induction tree with
  | leaf n => simpa [MergeShape.height, MergeShape.capBudget] using hleaf n
  | split x y ihx ihy =>
    let X := base*x.rows + x.capBudget loss
    let Y := base*y.rows + y.capBudget loss
    let h := max x.height y.height
    have hX : 0 ≤ X := add_nonneg (mul_nonneg hb (Nat.cast_nonneg _)) (hbudget x)
    have hY : 0 ≤ Y := add_nonneg (mul_nonneg hb (Nat.cast_nonneg _)) (hbudget y)
    have hx : moment x ≤ factor^h * X :=
      ihx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hf (le_max_left _ _)) hX)
    have hy : moment y ≤ factor^h * Y :=
      ihy.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hf (le_max_right _ _)) hY)
    have hpow : 1 ≤ factor^(h+1) := one_le_pow₀ hf
    calc
      _ ≤ factor*(moment x+moment y)+loss (.split x y) := hstep x y
      _ ≤ factor*(factor^h * X+factor^h * Y)+loss (.split x y) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add hx hy) hfac) le_rfl
      _ ≤ factor^(h+1)*(X+Y)+factor^(h+1)*loss (.split x y) := by
        rw [pow_succ (a := factor)]
        have hL := mul_le_mul_of_nonneg_right hpow (hloss (.split x y))
        rw [one_mul, pow_succ] at hL
        linarith only [hL, show factor*(factor^h * X+factor^h * Y) = factor^h * factor * (X+Y) by ring]
      _ = _ := by simp only [MergeShape.height, MergeShape.rows, MergeShape.capBudget, Nat.cast_add, h, X, Y]; ring

theorem balanced_tree_cap_budget (tree : MergeShape) (loss : MergeShape → ℝ)
    (h : ∀ t, loss t ≤ 1) : tree.capBudget loss ≤ (tree.rows : ℝ)-1 := by
  induction tree with
  | leaf extra => simp [MergeShape.rows, MergeShape.capBudget]
  | split left right hl hr =>
    simp only [MergeShape.rows, MergeShape.capBudget, Nat.cast_add] at hl hr ⊢
    linarith [h (.split left right)]

/-- The size exponent in §14.3 for an uneven tree with the small-density factor
throughout and at most one unit of cap loss per merge. -/
theorem balanced_tree_power (A : ℕ) (hA : 2 ≤ A) (tree : MergeShape)
    (hbal : tree.IsBalanced A) (base : ℝ) (hb : 0 ≤ base)
    (moment loss : MergeShape → ℝ) (hloss : ∀ t, 0 ≤ loss t ∧ loss t ≤ 1)
    (hleaf : ∀ extra, moment (.leaf extra) ≤ base * (.leaf extra : MergeShape).rows)
    (hstep : ∀ x y, moment (.split x y) ≤ (3/2)*(moment x+moment y)+loss (.split x y)) :
    moment tree ≤ (base+1) * tree.rows * ((tree.rows : ℝ)/(A-1))^(3/5 : ℝ) := by
  have hH := balanced_tree_height A (by omega) tree hbal
  have hAp : (0 : ℝ) < (A : ℝ)-1 := by
    have h : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (show 1 < A by omega)
    linarith
  have hbnd : (2 : ℝ)^tree.height ≤ (tree.rows : ℝ)/(A-1) := by
    apply (le_div_iff₀ hAp).2
    have H' : 2^tree.height * (A-1) ≤ tree.rows := by omega
    have hcast := (show (↑(2^tree.height * (A-1)) : ℝ) ≤ ↑tree.rows by exact_mod_cast H')
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one] using hcast
  have hg : (3/2 : ℝ)^tree.height ≤ ((2 : ℝ)^tree.height)^(3/5 : ℝ) := by
    rw [div_pow]
    have hp : (0 : ℝ) < (2 : ℝ)^tree.height := by positivity
    calc
      _ ≤ (((2 : ℝ)^tree.height)^(8/5 : ℝ)) / ((2 : ℝ)^tree.height) :=
        div_le_div_of_nonneg_right (dyadic_moment_growth tree.height) hp.le
      _ = _ := by
        rw [← Real.rpow_sub_one hp.ne']
        congr 1
        norm_num
  have hR : (3/2 : ℝ)^tree.height ≤ ((tree.rows : ℝ)/(A-1))^(3/5 : ℝ) :=
    hg.trans (Real.rpow_le_rpow (by positivity) hbnd (by norm_num))
  have hcap := balanced_tree_cap_budget tree loss (fun t => (hloss t).2)
  have hledger : base*(tree.rows : ℝ) + tree.capBudget loss ≤ (base+1)*tree.rows := by
    linarith
  calc
    _ ≤ (3/2 : ℝ)^tree.height * (base*tree.rows + tree.capBudget loss) :=
      uneven_tree_moment base (3/2) hb (by norm_num) moment loss (fun t => (hloss t).1) hleaf hstep tree
    _ ≤ (3/2 : ℝ)^tree.height * ((base+1)*tree.rows) :=
      mul_le_mul_of_nonneg_left hledger (by positivity)
    _ ≤ ((tree.rows : ℝ)/(A-1))^(3/5 : ℝ) * ((base+1)*tree.rows) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := mul_comm _ _

end WindowMerge
