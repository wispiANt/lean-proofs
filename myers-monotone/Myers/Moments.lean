module

public import Myers.Supporting

@[expose] public section

open Finset
namespace Myers

def spanAt (n i : ℕ) : ℤ := (i : ℤ) * (n - 1 - i)
def edgeDist (n i : ℕ) : ℤ := ↑(min i (n-1-i))

theorem sum_span (n : ℕ) :
    6 * ∑ i : Fin n, spanAt n i.val = (n : ℤ) * (n-1) * (n-2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h : ∀ i : Fin n, spanAt (n+1) i.castSucc.val = spanAt n i.val + i.val := by
      intro i; simp [spanAt]; ring
    simp only [h, sum_add_distrib, Fin.val_last]
    have hs : 2 * ∑ i : Fin n, (i.val : ℤ) = (n : ℤ) * (n-1) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℤ))]
      clear ih h
      induction n with
      | zero => simp
      | succ n hi =>
        rw [sum_range_succ]; push_cast; linarith
    have hz : spanAt (n+1) n = 0 := by simp [spanAt]
    rw [hz]; push_cast; linarith

theorem sum_dist_step (n : ℕ) :
    ∑ i : Fin (n+2), edgeDist (n+2) i.val =
    (∑ i : Fin n, edgeDist n i.val) + n := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h : ∀ i : Fin n, edgeDist (n+2) (i.val+1) = edgeDist n i.val + 1 := by
    intro i
    unfold edgeDist
    omega
  simp [h, sum_add_distrib, show edgeDist (n+2) 0 = 0 by simp [edgeDist],
    show edgeDist (n+2) (n+1) = 0 by simp [edgeDist]]

theorem sum_dist_even (u : ℕ) :
    ∑ i : Fin (2*u), edgeDist (2*u) i.val = (u : ℤ)*(u-1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ, sum_dist_step, ih]
    push_cast; ring

theorem sum_dist_odd (u : ℕ) :
    ∑ i : Fin (2*u+1), edgeDist (2*u+1) i.val = (u : ℤ)^2 := by
  induction u with
  | zero => simp [edgeDist]
  | succ u ih =>
    rw [show 2*(u+1)+1 = 2*u+1+2 by omega, sum_dist_step, ih]
    push_cast; ring

theorem choose_three_int (u : ℕ) :
    6 * (u.choose 3 : ℤ) = (u : ℤ)*(u-1)*(u-2) := by
  have hc (n : ℕ) : 2 * (n.choose 2 : ℤ) = (n : ℤ)*(n-1) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.cast_succ, add_sub_cancel_right]
      exact_mod_cast (by simpa using Nat.two_mul_choose_two (n+1) :
        2 * (n+1).choose 2 = (n+1)*n)
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.choose_succ_succ]; push_cast
    linarith [hc u]

end Myers
