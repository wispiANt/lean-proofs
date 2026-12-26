module
public import CrossMany.Near
public import Mathlib.Data.Nat.Choose.Vandermonde
@[expose] public section
noncomputable section
open EF Finset
namespace CrossMany.Suffix
variable {m a k j b n : ℕ} {w : ℝ}

theorem atom_step (hj : j ≤ m) (w : ℝ) :
    topAtom w m (j+1)*(j+1:ℕ) = topAtom w m j * ((m:ℝ)-j)*w := by
  have e : (m.choose (j+1):ℝ)*(j+1:ℕ) = m.choose j*((m:ℝ)-j) := by
    rw [← Nat.cast_sub hj]; exact_mod_cast Nat.choose_succ_right_eq m j
  unfold topAtom ThreeWise.bin
  rw [pow_succ]
  linear_combination w^j*w*e

theorem atom_mode (hw : 0 < w) (ha : a ≤ m) (e : w*(m-a:ℝ) = a) (j : ℕ) :
    topAtom w m j ≤ topAtom w m a := by
  have nn (i) : 0 ≤ topAtom w m i := by unfold topAtom ThreeWise.bin; positivity
  rcases le_total j a with h|h
  · suffices ∀ i, j ≤ i → i ≤ a → topAtom w m j ≤ topAtom w m i from this a h le_rfl
    intro i ji
    induction i,ji using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i ji ih =>
      intro u
      apply (ih (by omega)).trans
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (i+1:ℕ))
      rw [atom_step (by omega)]
      have v : ((i+1:ℕ):ℝ) ≤ a := by exact_mod_cast u
      push_cast at *
      have f : (i:ℝ)+1 ≤ (m-i)*w := by nlinarith
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left f (nn i)
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ i h ih =>
    by_cases l : i ≤ m
    · apply le_trans _ ih
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (i+1:ℕ))
      rw [atom_step l]
      have v : (a:ℝ) ≤ i := by exact_mod_cast h
      push_cast
      have f : (m-i)*w ≤ (i:ℝ)+1 := by nlinarith
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left f (nn i)
    have z : topAtom w m (i+1) = 0 := by
      simp [topAtom,ThreeWise.bin,Nat.choose_eq_zero_of_lt (show m < i+1 by omega)]
    rw [z]; exact nn _

theorem atom_split (w : ℝ) (hw : 0 < w) (n k b j : ℕ) :
    topAtom w n b * topAtom w k j ≤ topAtom w (n+k) (b+j) := by
  have u : n.choose b * k.choose j ≤ (n+k).choose (b+j) := by
    rw [Nat.add_choose_eq]
    exact single_le_sum (a := (b,j)) (f := fun p : ℕ × ℕ => n.choose p.1 * k.choose p.2)
      (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr (show b+j = _ from rfl))
  have v : (n.choose b:ℝ) * k.choose j ≤ (n+k).choose (b+j) := by exact_mod_cast u
  unfold topAtom ThreeWise.bin
  rw [pow_add]
  convert mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ w^b*w^j) using 1
  ring

theorem atom_compare (hw : 0 < w) (ha : a ≤ n+k) (e : w*((n+k:ℕ)-a:ℝ) = a) (b : ℕ) :
    topAtom w n b * (w+1)^k ≤ (k+1:ℕ) * topAtom w (n+k) a := by
  rw [add_pow,mul_sum]
  trans ∑ _j ∈ range (k+1), topAtom w (n+k) a
  · refine sum_le_sum fun j _ => ?_
    rw [one_pow,mul_one,mul_comm (w^j)]
    exact (atom_split w hw n k b j).trans (atom_mode hw ha e _)
  rw [sum_const,card_range,nsmul_eq_mul]
end CrossMany.Suffix
