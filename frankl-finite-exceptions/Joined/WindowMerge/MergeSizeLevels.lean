module

public import Joined.WindowMerge.ExceptionalTree

@[expose] public section

namespace WindowMerge

theorem MergeShape.rows_pos (t : MergeShape) : 0 < t.rows := by
  induction t with
  | leaf e => exact Nat.succ_pos e
  | split x y hx hy => change 0 < x.rows+y.rows; omega

/-- If a balanced branch meets k merges of size at least the threshold,
the size minus one has grown by at least 2^(k−1) since the first such
merge. -/
theorem balanced_exceptional_size {A threshold : ℕ} (tree : MergeShape)
    (hbal : tree.IsBalanced A) :
    let exc (t : MergeShape) := decide (threshold ≤ t.rows)
    let k := tree.exceptionalDepth exc
    0 < k → 2^(k-1)*(threshold-1)+1 ≤ tree.rows := by
  let exc (t : MergeShape) := decide (threshold ≤ t.rows)
  change 0 < tree.exceptionalDepth exc →
    2^(tree.exceptionalDepth exc-1)*(threshold-1)+1 ≤ tree.rows
  induction tree with
  | leaf extra => simp [MergeShape.exceptionalDepth]
  | split x y ihx ihy =>
    obtain ⟨hxy,hyx,hx,hy⟩ := hbal
    let j := max (x.exceptionalDepth exc) (y.exceptionalDepth exc)
    let r := x.rows+y.rows
    have hxl : 2*x.rows ≤ r+1 := by dsimp [r]; omega
    have hyr : 2*y.rows ≤ r+1 := by dsimp [r]; omega
    have hchild (hj : 0 < j) : 2*(2^(j-1)*(threshold-1)+1) ≤ r+1 := by
      rcases le_total (x.exceptionalDepth exc) (y.exceptionalDepth exc) with h | h
      · have he : j = y.exceptionalDepth exc := max_eq_right h
        have hh := ihy hy (he ▸ hj)
        rw [← he] at hh
        exact (Nat.mul_le_mul_left 2 hh).trans hyr
      · have he : j = x.exceptionalDepth exc := max_eq_left h
        have hh := ihx hx (he ▸ hj)
        rw [← he] at hh
        exact (Nat.mul_le_mul_left 2 hh).trans hxl
    change 0 < j+(if exc (.split x y) then 1 else 0) →
      2^((j+(if exc (.split x y) then 1 else 0))-1)*(threshold-1)+1 ≤ r
    by_cases h : threshold ≤ r
    · have he : exc (.split x y) = true := decide_eq_true h
      simp only [he,ite_true,add_tsub_cancel_right]
      intro _
      by_cases hj : j = 0
      · rw [hj,pow_zero,one_mul]
        have hr : 0 < r := (MergeShape.split x y).rows_pos
        omega
      · have hh := hchild (Nat.pos_of_ne_zero hj)
        have he' : 2^j = 2*2^(j-1) := by
          conv_lhs => rw [show j=j-1+1 by omega,pow_succ,Nat.mul_comm]
        rw [he',Nat.mul_assoc]
        omega
    · have he : exc (.split x y) = false := decide_eq_false h
      simp only [he,Bool.false_eq_true,ite_false,add_zero]
      intro hj
      have hh := hchild hj
      omega

theorem balanced_exceptional_depth_le {A threshold B r : ℕ} (tree : MergeShape)
    (hbal : tree.IsBalanced A) (hrows : tree.rows ≤ r)
    (hstop : r < 2^B*(threshold-1)+1) :
    tree.exceptionalDepth (fun t => decide (threshold ≤ t.rows)) ≤ B := by
  let k := tree.exceptionalDepth (fun t => decide (threshold ≤ t.rows))
  change k ≤ B
  by_contra! hk
  have hl : 2^(k-1)*(threshold-1)+1 ≤ tree.rows :=
    balanced_exceptional_size tree hbal (by omega)
  have hpow : 2^B ≤ 2^(k-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul := Nat.mul_le_mul_right (threshold-1) hpow
  omega

/-- The variance and higher-moment estimates can be propagated
through a balanced tree with separate low-size and high-size factors. -/
theorem balanced_merge_moment_bound (A threshold depth r : ℕ) (tree : MergeShape)
    (hA : 2 ≤ A) (hbal : tree.IsBalanced A) (hrows : tree.rows ≤ r)
    (hstop : r < 2^depth*(threshold-1)+1)
    (base R ε : ℝ) (hbase : 0 ≤ base) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (variance power a b d loss : MergeShape → ℝ)
    (hv : ∀ t, 0 ≤ variance t) (hp : ∀ t, 0 ≤ power t)
    (hloss : ∀ t, 0 ≤ loss t ∧ (1+ε)*loss t ≤ 1)
    (hleaf : ∀ e, variance (.leaf e)+ε*power (.leaf e) ≤ base*(.leaf e : MergeShape).rows)
    (hvar : ∀ x y, variance (.split x y) ≤
      a (.split x y)*(variance x+variance y)+loss (.split x y))
    (hpower : ∀ x y, power (.split x y) ≤
      b (.split x y)*(power x+power y)+d (.split x y)*(variance x+variance y)+loss (.split x y))
    (ha : ∀ t, a t+ε*d t ≤ (3/2)*R^(if threshold ≤ t.rows then 1 else 0 : ℕ))
    (hb : ∀ t, b t ≤ (3/2)*R^(if threshold ≤ t.rows then 1 else 0 : ℕ)) :
    variance tree+ε*power tree ≤ R^depth*
      ((base+1)*tree.rows*((tree.rows : ℝ)/(A-1))^(3/5 : ℝ)) := by
  let V (t : MergeShape) := variance t+ε*power t
  let L (t : MergeShape) := (1+ε)*loss t
  let exc (t : MergeShape) := decide (threshold ≤ t.rows)
  have hV (t : MergeShape) : 0 ≤ V t := add_nonneg (hv t) (mul_nonneg hε (hp t))
  have hL (t : MergeShape) : 0 ≤ L t ∧ L t ≤ 1 :=
    ⟨mul_nonneg (by positivity) (hloss t).1,(hloss t).2⟩
  have hstep (x y : MergeShape) : V (.split x y) ≤
    (3/2)*R^(if exc (.split x y) then 1 else 0 : ℕ)*(V x+V y)+L (.split x y) := by
    let t := MergeShape.split x y
    let F := (3/2)*R^(if threshold ≤ t.rows then 1 else 0 : ℕ)
    have hcoef₁ : a t+ε*d t ≤ F := ha t
    have hcoef₂ : b t ≤ F := hb t
    have he₁ := mul_le_mul_of_nonneg_right hcoef₁ (add_nonneg (hv x) (hv y))
    have he₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcoef₂ (add_nonneg (hp x) (hp y))) hε
    have he₃ := add_le_add (hvar x y) (mul_le_mul_of_nonneg_left (hpower x y) hε)
    change V t ≤ _
    have he : (if exc (.split x y) then 1 else 0 : ℕ) = if threshold ≤ t.rows then 1 else 0 := by
      simp [exc,t]
    rw [he]
    change V t ≤ F*(V x+V y)+L t
    dsimp only [V,L,t]
    nlinarith only [he₁,he₂,he₃]
  have h := balanced_tree_exceptional_power A hA tree hbal base R hbase hR V L exc hV hL hleaf hstep
  have hd : tree.exceptionalDepth exc ≤ depth := balanced_exceptional_depth_le tree hbal hrows hstop
  refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hd) ?_)
  exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (by
      have h : (1:ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
      linarith)) _)

end WindowMerge
