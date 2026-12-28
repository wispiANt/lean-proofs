module

public import TransferWeight

@[expose] public section

/-! Each step proposes a displacement and a lower estimate of the geometric
mean for the segment that ends there. One grid applies to every larger N. -/
namespace TwoColours.Cells.Quad
open Reduced

def check (n k scale : ℕ) (t b : Fr) : Fr → List (Fr × Fr) → Bool
  | a, [] => a.le b && b.le a
  | a, (u,z)::xs => a.le u &&
      (z.mul z).le ((lower n k scale t u).mul (lower n k scale t a)) &&
      check n k scale t b u xs

def amount : Fr → List (Fr × Fr) → Fr
  | _, [] => Fr.nat 0
  | a, (u,z)::xs => ((u.sub a).mul z).add (amount u xs)

variable {n k scale N : ℕ} {h : ℝ} {t b a : Fr} {xs : List (Fr × Fr)}

private lemma ordered (ok : check n k scale t b a xs = true) : a.val ≤ b.val := by
  induction xs generalizing a with
  | nil => simp only [check,Bool.and_eq_true,Fr.vle] at ok; exact ok.1
  | cons x xs ih =>
    rcases x with ⟨u,z⟩
    simp only [check,Bool.and_eq_true,Fr.vle] at ok
    exact ok.1.1.trans (ih ok.2)

theorem sound (hn : 1 ≤ n) (hne : n ≤ N) (hh : 0 < h) (hh' : h ≤ 1)
    (ht : (1-h)/h ≤ t.val) (hy : 0 ≤ move N h b.val)
    (ok : check n k scale t b a xs = true) :
    (1-h)/N * weight (N+k) (N-1) h * (amount a xs).val ≤
      primitive (N+k+N) (N+k) (move N h a.val) -
      primitive (N+k+N) (N+k) (move N h b.val) := by
  have anti : Antitone (move N h) := fun _ _ hab =>
    sub_le_sub_left (mul_le_mul_of_nonneg_left hab
      (div_nonneg (sub_nonneg.mpr hh') (by positivity))) _
  induction xs generalizing a with
  | nil =>
    simp only [check,Bool.and_eq_true,Fr.vle] at ok
    simp [amount,le_antisymm ok.1 ok.2]
  | cons x xs ih =>
    rcases x with ⟨u,z⟩
    simp only [check,Bool.and_eq_true,Fr.vle,Fr.vmul] at ok
    obtain ⟨⟨hau,hz⟩,rest⟩ := ok
    have hu := hy.trans (anti (ordered rest))
    have ha := hu.trans (anti hau)
    let W := weight (N+k) (N-1) h
    have hw : 0 ≤ W := weight_nn _ _ hh.le hh'
    have hm : (W*z.val)^2 ≤ weight (N+k) (N-1) (move N h u.val) *
        weight (N+k) (N-1) (move N h a.val) := by
      rw [mul_pow,sq z.val]
      refine (mul_le_mul_of_nonneg_left hz (sq_nonneg W)).trans ?_
      rw [sq,mul_mul_mul_comm]
      exact mul_le_mul (lower_ok hn hne k scale u hh hh' ht hu)
        (lower_ok hn hne k scale a hh hh' ht ha) (mul_nonneg hw (Fr.nn _))
        (weight_nn _ _ hu ((move_le _ hh' u.nn).trans hh'))
    have he := segment _ _ hu (anti hau) ((move_le _ hh' a.nn).trans hh') hm
    rw [Nat.sub_add_cancel (show 1 ≤ N by omega)] at he
    rw [amount,Fr.vadd,Fr.vmul,Fr.vsub,max_eq_right (sub_nonneg.mpr hau),mul_add]
    have ht' := add_le_add he (ih rest)
    rw [show move N h a.val - move N h u.val = (1-h)/N * (u.val-a.val) by
      unfold move; ring] at ht'
    unfold W at ht'
    linarith only [ht']

end TwoColours.Cells.Quad
