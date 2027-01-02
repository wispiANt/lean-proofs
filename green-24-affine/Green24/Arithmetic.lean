module

public import Std

@[expose] public section

namespace Green24

def H (n : Nat) := n*n/3

def bonus (a b c : Nat) : Nat := if a = 6 ∧ b+c = 1 then 1 else 0

def RowBound (a b c k : Nat) : Prop :=
  k + a + H (a-b) + H (a-c) ≤ a*a + bonus a b c

theorem remSq (n : Nat) : n*n ≤ 3 * H n + 1 := by
  let k := n / 3
  have h : n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := by unfold k; omega
  unfold H
  rcases h with e|e|e
  · rw [show n*n = 3*(3*k*k) by grind]; omega
  · rw [show n*n = 3*(3*k*k+2*k)+1 by grind]; omega
  · rw [show n*n = 3*(3*k*k+4*k+1)+1 by grind]; omega

private theorem gap (a b : Nat) :
    a*a+b*b ≤ 2*(a*b) + 3*(H (a-b)+H (b-a)) + 1 := by
  rcases Nat.le_total a b with h|h
  · have e : a*a+b*b = 2*(a*b) + (b-a)*(b-a) := by
      have : b = a + (b-a) := by omega
      grind
    have := remSq (b-a)
    omega
  · have e : a*a+b*b = 2*(a*b) + (a-b)*(a-b) := by
      have : a = b + (a-b) := by omega
      grind
    have := remSq (a-b)
    omega

theorem combine {a b c i j k : Nat}
    (ha : RowBound a b c i) (hb : RowBound b c a j) (hc : RowBound c a b k) :
    i+j+k ≤ (a+b+c)*(a+b+c)/3 + 1 - (a+b+c) + (if a+b+c = 7 then 1 else 0) := by
  have hbonus : bonus a b c + bonus b c a + bonus c a b ≤
      if a+b+c = 7 then 1 else 0 := by
    unfold bonus
    split <;> split <;> split <;> split <;> omega
  have := gap a b
  have := gap b c
  have := gap c a
  have e : (a+b+c)*(a+b+c) = a*a+b*b+c*c+2*(a*b+b*c+c*a) := by grind
  unfold RowBound at *
  split at hbonus <;> split <;> omega
