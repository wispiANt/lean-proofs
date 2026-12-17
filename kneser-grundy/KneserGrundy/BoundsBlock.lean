module

public import KneserGrundy.BoundsRect

@[expose] public section

namespace KneserGrundy.Finite

/-- Coefficient of the product of two negative binomial series. -/
def negConv (a b q : Nat) :=
  below (fun i => (a+i).choose a * (b+(q-i)).choose b) (q+1)

theorem negConv_step (a b q : Nat) :
    negConv (a+1) b (q+1) = negConv a b (q+1) + negConv (a+1) b q := by
  unfold negConv
  rw [below_split, below_split (fun i => (a+i).choose a * (b+(q+1-i)).choose b)]
  simp only [Nat.add_zero, Nat.choose_self, Nat.one_mul, Nat.succ_sub_succ_eq_sub, Nat.add_assoc]
  congr 1
  rw [← below_add]
  apply below_ext
  intro i _
  rw [← Nat.add_mul, ← Nat.add_assoc a 1, Nat.add_comm 1, Nat.add_assoc]
  simp only [← Nat.add_assoc]
  rw [show a+1+i = a+i+1 by omega, Nat.choose_succ_succ' (a+i+1) a]

theorem negConv_eq (a b q : Nat) : negConv a b q = (a+b+1+q).choose q := by
  induction q generalizing a with
  | zero => simp [negConv, below]
  | succ q ih =>
    induction a with
    | zero =>
      unfold negConv
      rw [below_split]
      simp only [Nat.choose_zero_right, Nat.one_mul, Nat.zero_add, Nat.sub_zero,
        Nat.succ_sub_succ_eq_sub]
      have he := ih 0
      simp only [negConv, Nat.choose_zero_right, Nat.one_mul, Nat.zero_add] at he
      rw [he, ← Nat.add_assoc (b+1) q 1, Nat.choose_succ_succ' (b+1+q) q,
        Nat.choose_symm_of_eq_add (n := b+(q+1)) (a := b) (b := q+1) (by omega),
        show b+(q+1) = b+1+q by omega, Nat.add_comm]
    | succ a ha =>
      rw [negConv_step, ha, ih, show a+1+b+1+q = a+b+1+(q+1) by omega,
        show a+1+b+1+(q+1) = a+b+1+(q+1)+1 by omega,
        Nat.choose_succ_succ' (a+b+1+(q+1)) q, Nat.add_comm]

theorem hist_prefix {N s k i : Nat} (hk : N.choose s ≤ k) (hi : s+i ≤ N)
    (d : Nat) : hist N s (N.choose s) (s+i) ≤ hist (N+d) (s+d) k (s+d+i) := by
  induction d generalizing k with
  | zero => exact hist_mono _ _ _ hk
  | succ d ih =>
    rw [show s+(d+1)+i = s+d+i+1 by omega, ← Nat.add_assoc N d 1, ← Nat.add_assoc s d 1, hist]
    split
    next hz =>
      have := Nat.choose_pos (show s ≤ N by omega)
      omega
    apply Nat.le_trans (ih (k := min k ((N+d).choose (s+d))) ?_) (Nat.le_add_right _ _)
    apply le_min hk
    clear ih
    induction d with
    | zero => exact Nat.le_refl _
    | succ d hd =>
      rw [← Nat.add_assoc N d 1, ← Nat.add_assoc s d 1, Nat.choose_succ_succ' (N+d) (s+d)]
      omega

/-- The complete block whose sets contain the prescribed first r-j+1
positions. Its left and right copies suffice to realize all completions
containing both ends. -/
theorem block {n r j k : ℕ} (hn : 3*r ≤ n) (hj : 2 ≤ j) (hjr : j ≤ r)
    (hk : (n-1-r+(j-1)).choose (j-1) ≤ k) :
    (n-1-2*(r-j+1)).choose (r-1) ≤ B n r k k := by
  let a := j-2
  let b := n-3*r
  let c := a+b+1
  have hh (i : Nat) (hi : i < r) : (a+i).choose a ≤ hist (n-1) r k (r+i) := by
    have h := hist_prefix (i := i) hk (by omega) (r-j+1)
    rw [show n-1-r+(j-1)+(r-j+1) = n-1 by omega, show j-1+(r-j+1) = r by omega,
        show j-1 = a+1 by unfold a; omega, show a+1+i = a+i+1 by omega,
        hist_saturated le_rfl (by unfold a; omega)] at h
    exact h
  rw [show n-1-2*(r-j+1) = a+c+1+(r-1) by unfold c b a; omega, ← negConv_eq]
  unfold negConv
  rw [show r-1+1 = r by omega]
  apply below_le
  intro i hi
  apply Nat.mul_le_mul (hh i hi)
  rw [Nat.choose_symm_of_eq_add (n := c+(r-1-i)) (a := c) (b := r-1-i) rfl]
  unfold c
  rw [← negConv_eq]
  unfold negConv
  rw [show r-1-i+1 = r-i by omega]
  apply below_le
  intro t ht
  apply Nat.mul_le_mul (hh t (by omega))
  unfold b
  rw [show n-3*r+(r-1-i-t) = n-1-2*r-i-t by omega]
end KneserGrundy.Finite
