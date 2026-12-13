module

public import Alspach.Langford.Basic

@[expose] public section

namespace Alspach.Langford
/-! ### Case 2: defect `4*s+2` (Simpson 1983, Theorem 1, Case 2) -/

/-- First positions for Simpson's Case 2 table, indexed by the difference `i`. -/
def a2 (s t i : ℕ) : ℕ :=
  if 4*s+3+2*(0) ≤ i ∧ i < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ i % 2 = (4*s+3+2*(0)) % 2 then 2*t-3*s-1-(((i - (4*s+3+2*(0))) / 2)) else
  if 2*t+3*s+1+2*(0) ≤ i ∧ i < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ i % 2 = (2*t+3*s+1+2*(0)) % 2 then t-2*s-(((i - (2*t+3*s+1+2*(0))) / 2)) else
  if 4*s+2+2*(0) ≤ i ∧ i < 4*s+2+2*(0) + 2 * (t-2*s-1) ∧ i % 2 = (4*s+2+2*(0)) % 2 then 6*t-s-(((i - (4*s+2+2*(0))) / 2)) else
  if 2*t+3*s+2+2*(0) ≤ i ∧ i < 2*t+3*s+2+2*(0) + 2 * (t-2*s-1) ∧ i % 2 = (2*t+3*s+2+2*(0)) % 2 then 5*t-s-1-(((i - (2*t+3*s+2+2*(0))) / 2)) else
  if 2*t+2*s+1 ≤ i ∧ i < 2*t+2*s+1 + 1 * (0+1) then 5*t-s else
  if 2*t+1+2*(0) ≤ i ∧ i < 2*t+1+2*(0) + 2 * (s) ∧ i % 2 = (2*t+1+2*(0)) % 2 then 2*t-(((i - (2*t+1+2*(0))) / 2)) else
  if 2*t+2*s+2+(0) ≤ i ∧ i < 2*t+2*s+2+(0) + 1 * (s-1) then 4*t-s+1+((i - (2*t+2*s+2+(0)))) else
  if 2*t+2*(0) ≤ i ∧ i < 2*t+2*(0) + 2 * (s+1) ∧ i % 2 = (2*t+2*(0)) % 2 then 3*t+1-(((i - (2*t+2*(0))) / 2)) else
  if 4*t+2+2*(0) ≤ i ∧ i < 4*t+2+2*(0) + 2 * (s-1) ∧ i % 2 = (4*t+2+2*(0)) % 2 then 3*t+s-(((i - (4*t+2+2*(0))) / 2)) else
  if 4*t+1+2*(0) ≤ i ∧ i < 4*t+1+2*(0) + 2 * (s) ∧ i % 2 = (4*t+1+2*(0)) % 2 then t-s-(((i - (4*t+1+2*(0))) / 2)) else
  if 4*t+2*s+2+(0) ≤ i ∧ i < 4*t+2*s+2+(0) + 1 * (2*s) then 2*t-3*s+((i - (4*t+2*s+2+(0)))) else
  if 4*t-s+(0) ≤ i ∧ i < 4*t-s+(0) + 1 * (s) then 2*t+1+((i - (4*t-s+(0)))) else
  if 4*t+2*s ≤ i ∧ i < 4*t+2*s + 1 * (0+1) then 2*t+s+1 else
  if 4*t+2*s+1 ≤ i ∧ i < 4*t+2*s+1 + 1 * (0+1) then 2*t-s else
  if 4*t ≤ i ∧ i < 4*t + 1 * (0+1) then 4*t else
  0

theorem a2_row1 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < t-2*s-1) :
    a2 s t (4*s+3+2*(0) + 2 * j) = 2*t-3*s-1-j := by
  unfold a2
  rw [if_pos (show 4*s+3+2*(0) ≤ (4*s+3+2*(0) + 2 * j) ∧ (4*s+3+2*(0) + 2 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (4*s+3+2*(0) + 2 * j) % 2 = (4*s+3+2*(0)) % 2 by omega)]
  all_goals omega

theorem a2_row2 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < t-2*s) :
    a2 s t (2*t+3*s+1+2*(0) + 2 * j) = t-2*s-j := by
  unfold a2
  rw [if_neg (show ¬(4*s+3+2*(0) ≤ (2*t+3*s+1+2*(0) + 2 * j) ∧ (2*t+3*s+1+2*(0) + 2 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (2*t+3*s+1+2*(0) + 2 * j) % 2 = (4*s+3+2*(0)) % 2) by omega),
    if_pos (show 2*t+3*s+1+2*(0) ≤ (2*t+3*s+1+2*(0) + 2 * j) ∧ (2*t+3*s+1+2*(0) + 2 * j) < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ (2*t+3*s+1+2*(0) + 2 * j) % 2 = (2*t+3*s+1+2*(0)) % 2 by omega)]
  all_goals omega

theorem a2_row3 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < t-2*s-1) :
    a2 s t (4*s+2+2*(0) + 2 * j) = 6*t-s-j := by
  unfold a2
  rw [if_neg (show ¬(4*s+3+2*(0) ≤ (4*s+2+2*(0) + 2 * j) ∧ (4*s+2+2*(0) + 2 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (4*s+2+2*(0) + 2 * j) % 2 = (4*s+3+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+1+2*(0) ≤ (4*s+2+2*(0) + 2 * j) ∧ (4*s+2+2*(0) + 2 * j) < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ (4*s+2+2*(0) + 2 * j) % 2 = (2*t+3*s+1+2*(0)) % 2) by omega),
    if_pos (show 4*s+2+2*(0) ≤ (4*s+2+2*(0) + 2 * j) ∧ (4*s+2+2*(0) + 2 * j) < 4*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*s+2+2*(0) + 2 * j) % 2 = (4*s+2+2*(0)) % 2 by omega)]
  all_goals omega

theorem a2_row4 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < t-2*s-1) :
    a2 s t (2*t+3*s+2+2*(0) + 2 * j) = 5*t-s-1-j := by
  unfold a2
  rw [if_neg (show ¬(4*s+3+2*(0) ≤ (2*t+3*s+2+2*(0) + 2 * j) ∧ (2*t+3*s+2+2*(0) + 2 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (2*t+3*s+2+2*(0) + 2 * j) % 2 = (4*s+3+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+1+2*(0) ≤ (2*t+3*s+2+2*(0) + 2 * j) ∧ (2*t+3*s+2+2*(0) + 2 * j) < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ (2*t+3*s+2+2*(0) + 2 * j) % 2 = (2*t+3*s+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*s+2+2*(0) ≤ (2*t+3*s+2+2*(0) + 2 * j) ∧ (2*t+3*s+2+2*(0) + 2 * j) < 4*s+2+2*(0) + 2 * (t-2*s-1) ∧ (2*t+3*s+2+2*(0) + 2 * j) % 2 = (4*s+2+2*(0)) % 2) by omega),
    if_pos (show 2*t+3*s+2+2*(0) ≤ (2*t+3*s+2+2*(0) + 2 * j) ∧ (2*t+3*s+2+2*(0) + 2 * j) < 2*t+3*s+2+2*(0) + 2 * (t-2*s-1) ∧ (2*t+3*s+2+2*(0) + 2 * j) % 2 = (2*t+3*s+2+2*(0)) % 2 by omega)]
  all_goals omega

theorem a2_row5 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < 0+1) :
    a2 s t (2*t+2*s+1 + 1 * j) = 5*t-s := by
  unfold a2
  rw [if_neg (show ¬(4*s+3+2*(0) ≤ (2*t+2*s+1 + 1 * j) ∧ (2*t+2*s+1 + 1 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (2*t+2*s+1 + 1 * j) % 2 = (4*s+3+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+1+2*(0) ≤ (2*t+2*s+1 + 1 * j) ∧ (2*t+2*s+1 + 1 * j) < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ (2*t+2*s+1 + 1 * j) % 2 = (2*t+3*s+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*s+2+2*(0) ≤ (2*t+2*s+1 + 1 * j) ∧ (2*t+2*s+1 + 1 * j) < 4*s+2+2*(0) + 2 * (t-2*s-1) ∧ (2*t+2*s+1 + 1 * j) % 2 = (4*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+2+2*(0) ≤ (2*t+2*s+1 + 1 * j) ∧ (2*t+2*s+1 + 1 * j) < 2*t+3*s+2+2*(0) + 2 * (t-2*s-1) ∧ (2*t+2*s+1 + 1 * j) % 2 = (2*t+3*s+2+2*(0)) % 2) by omega),
    if_pos (show 2*t+2*s+1 ≤ (2*t+2*s+1 + 1 * j) ∧ (2*t+2*s+1 + 1 * j) < 2*t+2*s+1 + 1 * (0+1) by omega)]
  all_goals omega

theorem a2_row6 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < s) :
    a2 s t (2*t+1+2*(0) + 2 * j) = 2*t-j := by
  unfold a2
  rw [if_neg (show ¬(4*s+3+2*(0) ≤ (2*t+1+2*(0) + 2 * j) ∧ (2*t+1+2*(0) + 2 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (2*t+1+2*(0) + 2 * j) % 2 = (4*s+3+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+1+2*(0) ≤ (2*t+1+2*(0) + 2 * j) ∧ (2*t+1+2*(0) + 2 * j) < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ (2*t+1+2*(0) + 2 * j) % 2 = (2*t+3*s+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*s+2+2*(0) ≤ (2*t+1+2*(0) + 2 * j) ∧ (2*t+1+2*(0) + 2 * j) < 4*s+2+2*(0) + 2 * (t-2*s-1) ∧ (2*t+1+2*(0) + 2 * j) % 2 = (4*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+2+2*(0) ≤ (2*t+1+2*(0) + 2 * j) ∧ (2*t+1+2*(0) + 2 * j) < 2*t+3*s+2+2*(0) + 2 * (t-2*s-1) ∧ (2*t+1+2*(0) + 2 * j) % 2 = (2*t+3*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+1 ≤ (2*t+1+2*(0) + 2 * j) ∧ (2*t+1+2*(0) + 2 * j) < 2*t+2*s+1 + 1 * (0+1)) by omega),
    if_pos (show 2*t+1+2*(0) ≤ (2*t+1+2*(0) + 2 * j) ∧ (2*t+1+2*(0) + 2 * j) < 2*t+1+2*(0) + 2 * (s) ∧ (2*t+1+2*(0) + 2 * j) % 2 = (2*t+1+2*(0)) % 2 by omega)]
  all_goals omega

theorem a2_row7 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < s-1) :
    a2 s t (2*t+2*s+2+(0) + 1 * j) = 4*t-s+1+j := by
  unfold a2
  rw [if_neg (show ¬(4*s+3+2*(0) ≤ (2*t+2*s+2+(0) + 1 * j) ∧ (2*t+2*s+2+(0) + 1 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (2*t+2*s+2+(0) + 1 * j) % 2 = (4*s+3+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+1+2*(0) ≤ (2*t+2*s+2+(0) + 1 * j) ∧ (2*t+2*s+2+(0) + 1 * j) < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ (2*t+2*s+2+(0) + 1 * j) % 2 = (2*t+3*s+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*s+2+2*(0) ≤ (2*t+2*s+2+(0) + 1 * j) ∧ (2*t+2*s+2+(0) + 1 * j) < 4*s+2+2*(0) + 2 * (t-2*s-1) ∧ (2*t+2*s+2+(0) + 1 * j) % 2 = (4*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+2+2*(0) ≤ (2*t+2*s+2+(0) + 1 * j) ∧ (2*t+2*s+2+(0) + 1 * j) < 2*t+3*s+2+2*(0) + 2 * (t-2*s-1) ∧ (2*t+2*s+2+(0) + 1 * j) % 2 = (2*t+3*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+1 ≤ (2*t+2*s+2+(0) + 1 * j) ∧ (2*t+2*s+2+(0) + 1 * j) < 2*t+2*s+1 + 1 * (0+1)) by omega),
    if_neg (show ¬(2*t+1+2*(0) ≤ (2*t+2*s+2+(0) + 1 * j) ∧ (2*t+2*s+2+(0) + 1 * j) < 2*t+1+2*(0) + 2 * (s) ∧ (2*t+2*s+2+(0) + 1 * j) % 2 = (2*t+1+2*(0)) % 2) by omega),
    if_pos (show 2*t+2*s+2+(0) ≤ (2*t+2*s+2+(0) + 1 * j) ∧ (2*t+2*s+2+(0) + 1 * j) < 2*t+2*s+2+(0) + 1 * (s-1) by omega)]
  all_goals omega

theorem a2_row8 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < s+1) :
    a2 s t (2*t+2*(0) + 2 * j) = 3*t+1-j := by
  unfold a2
  rw [if_neg (show ¬(4*s+3+2*(0) ≤ (2*t+2*(0) + 2 * j) ∧ (2*t+2*(0) + 2 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (2*t+2*(0) + 2 * j) % 2 = (4*s+3+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+1+2*(0) ≤ (2*t+2*(0) + 2 * j) ∧ (2*t+2*(0) + 2 * j) < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ (2*t+2*(0) + 2 * j) % 2 = (2*t+3*s+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*s+2+2*(0) ≤ (2*t+2*(0) + 2 * j) ∧ (2*t+2*(0) + 2 * j) < 4*s+2+2*(0) + 2 * (t-2*s-1) ∧ (2*t+2*(0) + 2 * j) % 2 = (4*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+2+2*(0) ≤ (2*t+2*(0) + 2 * j) ∧ (2*t+2*(0) + 2 * j) < 2*t+3*s+2+2*(0) + 2 * (t-2*s-1) ∧ (2*t+2*(0) + 2 * j) % 2 = (2*t+3*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+1 ≤ (2*t+2*(0) + 2 * j) ∧ (2*t+2*(0) + 2 * j) < 2*t+2*s+1 + 1 * (0+1)) by omega),
    if_neg (show ¬(2*t+1+2*(0) ≤ (2*t+2*(0) + 2 * j) ∧ (2*t+2*(0) + 2 * j) < 2*t+1+2*(0) + 2 * (s) ∧ (2*t+2*(0) + 2 * j) % 2 = (2*t+1+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+2+(0) ≤ (2*t+2*(0) + 2 * j) ∧ (2*t+2*(0) + 2 * j) < 2*t+2*s+2+(0) + 1 * (s-1)) by omega),
    if_pos (show 2*t+2*(0) ≤ (2*t+2*(0) + 2 * j) ∧ (2*t+2*(0) + 2 * j) < 2*t+2*(0) + 2 * (s+1) ∧ (2*t+2*(0) + 2 * j) % 2 = (2*t+2*(0)) % 2 by omega)]
  all_goals omega

theorem a2_row9 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < s-1) :
    a2 s t (4*t+2+2*(0) + 2 * j) = 3*t+s-j := by
  unfold a2
  rw [if_neg (show ¬(4*s+3+2*(0) ≤ (4*t+2+2*(0) + 2 * j) ∧ (4*t+2+2*(0) + 2 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (4*t+2+2*(0) + 2 * j) % 2 = (4*s+3+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+1+2*(0) ≤ (4*t+2+2*(0) + 2 * j) ∧ (4*t+2+2*(0) + 2 * j) < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ (4*t+2+2*(0) + 2 * j) % 2 = (2*t+3*s+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*s+2+2*(0) ≤ (4*t+2+2*(0) + 2 * j) ∧ (4*t+2+2*(0) + 2 * j) < 4*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*t+2+2*(0) + 2 * j) % 2 = (4*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+2+2*(0) ≤ (4*t+2+2*(0) + 2 * j) ∧ (4*t+2+2*(0) + 2 * j) < 2*t+3*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*t+2+2*(0) + 2 * j) % 2 = (2*t+3*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+1 ≤ (4*t+2+2*(0) + 2 * j) ∧ (4*t+2+2*(0) + 2 * j) < 2*t+2*s+1 + 1 * (0+1)) by omega),
    if_neg (show ¬(2*t+1+2*(0) ≤ (4*t+2+2*(0) + 2 * j) ∧ (4*t+2+2*(0) + 2 * j) < 2*t+1+2*(0) + 2 * (s) ∧ (4*t+2+2*(0) + 2 * j) % 2 = (2*t+1+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+2+(0) ≤ (4*t+2+2*(0) + 2 * j) ∧ (4*t+2+2*(0) + 2 * j) < 2*t+2*s+2+(0) + 1 * (s-1)) by omega),
    if_neg (show ¬(2*t+2*(0) ≤ (4*t+2+2*(0) + 2 * j) ∧ (4*t+2+2*(0) + 2 * j) < 2*t+2*(0) + 2 * (s+1) ∧ (4*t+2+2*(0) + 2 * j) % 2 = (2*t+2*(0)) % 2) by omega),
    if_pos (show 4*t+2+2*(0) ≤ (4*t+2+2*(0) + 2 * j) ∧ (4*t+2+2*(0) + 2 * j) < 4*t+2+2*(0) + 2 * (s-1) ∧ (4*t+2+2*(0) + 2 * j) % 2 = (4*t+2+2*(0)) % 2 by omega)]
  all_goals omega

theorem a2_row10 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < s) :
    a2 s t (4*t+1+2*(0) + 2 * j) = t-s-j := by
  unfold a2
  rw [if_neg (show ¬(4*s+3+2*(0) ≤ (4*t+1+2*(0) + 2 * j) ∧ (4*t+1+2*(0) + 2 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (4*t+1+2*(0) + 2 * j) % 2 = (4*s+3+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+1+2*(0) ≤ (4*t+1+2*(0) + 2 * j) ∧ (4*t+1+2*(0) + 2 * j) < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ (4*t+1+2*(0) + 2 * j) % 2 = (2*t+3*s+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*s+2+2*(0) ≤ (4*t+1+2*(0) + 2 * j) ∧ (4*t+1+2*(0) + 2 * j) < 4*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*t+1+2*(0) + 2 * j) % 2 = (4*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+2+2*(0) ≤ (4*t+1+2*(0) + 2 * j) ∧ (4*t+1+2*(0) + 2 * j) < 2*t+3*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*t+1+2*(0) + 2 * j) % 2 = (2*t+3*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+1 ≤ (4*t+1+2*(0) + 2 * j) ∧ (4*t+1+2*(0) + 2 * j) < 2*t+2*s+1 + 1 * (0+1)) by omega),
    if_neg (show ¬(2*t+1+2*(0) ≤ (4*t+1+2*(0) + 2 * j) ∧ (4*t+1+2*(0) + 2 * j) < 2*t+1+2*(0) + 2 * (s) ∧ (4*t+1+2*(0) + 2 * j) % 2 = (2*t+1+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+2+(0) ≤ (4*t+1+2*(0) + 2 * j) ∧ (4*t+1+2*(0) + 2 * j) < 2*t+2*s+2+(0) + 1 * (s-1)) by omega),
    if_neg (show ¬(2*t+2*(0) ≤ (4*t+1+2*(0) + 2 * j) ∧ (4*t+1+2*(0) + 2 * j) < 2*t+2*(0) + 2 * (s+1) ∧ (4*t+1+2*(0) + 2 * j) % 2 = (2*t+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+2+2*(0) ≤ (4*t+1+2*(0) + 2 * j) ∧ (4*t+1+2*(0) + 2 * j) < 4*t+2+2*(0) + 2 * (s-1) ∧ (4*t+1+2*(0) + 2 * j) % 2 = (4*t+2+2*(0)) % 2) by omega),
    if_pos (show 4*t+1+2*(0) ≤ (4*t+1+2*(0) + 2 * j) ∧ (4*t+1+2*(0) + 2 * j) < 4*t+1+2*(0) + 2 * (s) ∧ (4*t+1+2*(0) + 2 * j) % 2 = (4*t+1+2*(0)) % 2 by omega)]
  all_goals omega

theorem a2_row11 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < 2*s) :
    a2 s t (4*t+2*s+2+(0) + 1 * j) = 2*t-3*s+j := by
  unfold a2
  rw [if_neg (show ¬(4*s+3+2*(0) ≤ (4*t+2*s+2+(0) + 1 * j) ∧ (4*t+2*s+2+(0) + 1 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (4*t+2*s+2+(0) + 1 * j) % 2 = (4*s+3+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+1+2*(0) ≤ (4*t+2*s+2+(0) + 1 * j) ∧ (4*t+2*s+2+(0) + 1 * j) < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ (4*t+2*s+2+(0) + 1 * j) % 2 = (2*t+3*s+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*s+2+2*(0) ≤ (4*t+2*s+2+(0) + 1 * j) ∧ (4*t+2*s+2+(0) + 1 * j) < 4*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*t+2*s+2+(0) + 1 * j) % 2 = (4*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+2+2*(0) ≤ (4*t+2*s+2+(0) + 1 * j) ∧ (4*t+2*s+2+(0) + 1 * j) < 2*t+3*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*t+2*s+2+(0) + 1 * j) % 2 = (2*t+3*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+1 ≤ (4*t+2*s+2+(0) + 1 * j) ∧ (4*t+2*s+2+(0) + 1 * j) < 2*t+2*s+1 + 1 * (0+1)) by omega),
    if_neg (show ¬(2*t+1+2*(0) ≤ (4*t+2*s+2+(0) + 1 * j) ∧ (4*t+2*s+2+(0) + 1 * j) < 2*t+1+2*(0) + 2 * (s) ∧ (4*t+2*s+2+(0) + 1 * j) % 2 = (2*t+1+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+2+(0) ≤ (4*t+2*s+2+(0) + 1 * j) ∧ (4*t+2*s+2+(0) + 1 * j) < 2*t+2*s+2+(0) + 1 * (s-1)) by omega),
    if_neg (show ¬(2*t+2*(0) ≤ (4*t+2*s+2+(0) + 1 * j) ∧ (4*t+2*s+2+(0) + 1 * j) < 2*t+2*(0) + 2 * (s+1) ∧ (4*t+2*s+2+(0) + 1 * j) % 2 = (2*t+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+2+2*(0) ≤ (4*t+2*s+2+(0) + 1 * j) ∧ (4*t+2*s+2+(0) + 1 * j) < 4*t+2+2*(0) + 2 * (s-1) ∧ (4*t+2*s+2+(0) + 1 * j) % 2 = (4*t+2+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+1+2*(0) ≤ (4*t+2*s+2+(0) + 1 * j) ∧ (4*t+2*s+2+(0) + 1 * j) < 4*t+1+2*(0) + 2 * (s) ∧ (4*t+2*s+2+(0) + 1 * j) % 2 = (4*t+1+2*(0)) % 2) by omega),
    if_pos (show 4*t+2*s+2+(0) ≤ (4*t+2*s+2+(0) + 1 * j) ∧ (4*t+2*s+2+(0) + 1 * j) < 4*t+2*s+2+(0) + 1 * (2*s) by omega)]
  all_goals omega

theorem a2_row12 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < s) :
    a2 s t (4*t-s+(0) + 1 * j) = 2*t+1+j := by
  unfold a2
  rw [if_neg (show ¬(4*s+3+2*(0) ≤ (4*t-s+(0) + 1 * j) ∧ (4*t-s+(0) + 1 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (4*t-s+(0) + 1 * j) % 2 = (4*s+3+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+1+2*(0) ≤ (4*t-s+(0) + 1 * j) ∧ (4*t-s+(0) + 1 * j) < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ (4*t-s+(0) + 1 * j) % 2 = (2*t+3*s+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*s+2+2*(0) ≤ (4*t-s+(0) + 1 * j) ∧ (4*t-s+(0) + 1 * j) < 4*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*t-s+(0) + 1 * j) % 2 = (4*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+2+2*(0) ≤ (4*t-s+(0) + 1 * j) ∧ (4*t-s+(0) + 1 * j) < 2*t+3*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*t-s+(0) + 1 * j) % 2 = (2*t+3*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+1 ≤ (4*t-s+(0) + 1 * j) ∧ (4*t-s+(0) + 1 * j) < 2*t+2*s+1 + 1 * (0+1)) by omega),
    if_neg (show ¬(2*t+1+2*(0) ≤ (4*t-s+(0) + 1 * j) ∧ (4*t-s+(0) + 1 * j) < 2*t+1+2*(0) + 2 * (s) ∧ (4*t-s+(0) + 1 * j) % 2 = (2*t+1+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+2+(0) ≤ (4*t-s+(0) + 1 * j) ∧ (4*t-s+(0) + 1 * j) < 2*t+2*s+2+(0) + 1 * (s-1)) by omega),
    if_neg (show ¬(2*t+2*(0) ≤ (4*t-s+(0) + 1 * j) ∧ (4*t-s+(0) + 1 * j) < 2*t+2*(0) + 2 * (s+1) ∧ (4*t-s+(0) + 1 * j) % 2 = (2*t+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+2+2*(0) ≤ (4*t-s+(0) + 1 * j) ∧ (4*t-s+(0) + 1 * j) < 4*t+2+2*(0) + 2 * (s-1) ∧ (4*t-s+(0) + 1 * j) % 2 = (4*t+2+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+1+2*(0) ≤ (4*t-s+(0) + 1 * j) ∧ (4*t-s+(0) + 1 * j) < 4*t+1+2*(0) + 2 * (s) ∧ (4*t-s+(0) + 1 * j) % 2 = (4*t+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+2*s+2+(0) ≤ (4*t-s+(0) + 1 * j) ∧ (4*t-s+(0) + 1 * j) < 4*t+2*s+2+(0) + 1 * (2*s)) by omega),
    if_pos (show 4*t-s+(0) ≤ (4*t-s+(0) + 1 * j) ∧ (4*t-s+(0) + 1 * j) < 4*t-s+(0) + 1 * (s) by omega)]
  all_goals omega

theorem a2_row13 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < 0+1) :
    a2 s t (4*t+2*s + 1 * j) = 2*t+s+1 := by
  unfold a2
  rw [if_neg (show ¬(4*s+3+2*(0) ≤ (4*t+2*s + 1 * j) ∧ (4*t+2*s + 1 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (4*t+2*s + 1 * j) % 2 = (4*s+3+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+1+2*(0) ≤ (4*t+2*s + 1 * j) ∧ (4*t+2*s + 1 * j) < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ (4*t+2*s + 1 * j) % 2 = (2*t+3*s+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*s+2+2*(0) ≤ (4*t+2*s + 1 * j) ∧ (4*t+2*s + 1 * j) < 4*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*t+2*s + 1 * j) % 2 = (4*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+2+2*(0) ≤ (4*t+2*s + 1 * j) ∧ (4*t+2*s + 1 * j) < 2*t+3*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*t+2*s + 1 * j) % 2 = (2*t+3*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+1 ≤ (4*t+2*s + 1 * j) ∧ (4*t+2*s + 1 * j) < 2*t+2*s+1 + 1 * (0+1)) by omega),
    if_neg (show ¬(2*t+1+2*(0) ≤ (4*t+2*s + 1 * j) ∧ (4*t+2*s + 1 * j) < 2*t+1+2*(0) + 2 * (s) ∧ (4*t+2*s + 1 * j) % 2 = (2*t+1+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+2+(0) ≤ (4*t+2*s + 1 * j) ∧ (4*t+2*s + 1 * j) < 2*t+2*s+2+(0) + 1 * (s-1)) by omega),
    if_neg (show ¬(2*t+2*(0) ≤ (4*t+2*s + 1 * j) ∧ (4*t+2*s + 1 * j) < 2*t+2*(0) + 2 * (s+1) ∧ (4*t+2*s + 1 * j) % 2 = (2*t+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+2+2*(0) ≤ (4*t+2*s + 1 * j) ∧ (4*t+2*s + 1 * j) < 4*t+2+2*(0) + 2 * (s-1) ∧ (4*t+2*s + 1 * j) % 2 = (4*t+2+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+1+2*(0) ≤ (4*t+2*s + 1 * j) ∧ (4*t+2*s + 1 * j) < 4*t+1+2*(0) + 2 * (s) ∧ (4*t+2*s + 1 * j) % 2 = (4*t+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+2*s+2+(0) ≤ (4*t+2*s + 1 * j) ∧ (4*t+2*s + 1 * j) < 4*t+2*s+2+(0) + 1 * (2*s)) by omega),
    if_neg (show ¬(4*t-s+(0) ≤ (4*t+2*s + 1 * j) ∧ (4*t+2*s + 1 * j) < 4*t-s+(0) + 1 * (s)) by omega),
    if_pos (show 4*t+2*s ≤ (4*t+2*s + 1 * j) ∧ (4*t+2*s + 1 * j) < 4*t+2*s + 1 * (0+1) by omega)]
  all_goals omega

theorem a2_row14 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < 0+1) :
    a2 s t (4*t+2*s+1 + 1 * j) = 2*t-s := by
  unfold a2
  rw [if_neg (show ¬(4*s+3+2*(0) ≤ (4*t+2*s+1 + 1 * j) ∧ (4*t+2*s+1 + 1 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (4*t+2*s+1 + 1 * j) % 2 = (4*s+3+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+1+2*(0) ≤ (4*t+2*s+1 + 1 * j) ∧ (4*t+2*s+1 + 1 * j) < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ (4*t+2*s+1 + 1 * j) % 2 = (2*t+3*s+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*s+2+2*(0) ≤ (4*t+2*s+1 + 1 * j) ∧ (4*t+2*s+1 + 1 * j) < 4*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*t+2*s+1 + 1 * j) % 2 = (4*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+2+2*(0) ≤ (4*t+2*s+1 + 1 * j) ∧ (4*t+2*s+1 + 1 * j) < 2*t+3*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*t+2*s+1 + 1 * j) % 2 = (2*t+3*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+1 ≤ (4*t+2*s+1 + 1 * j) ∧ (4*t+2*s+1 + 1 * j) < 2*t+2*s+1 + 1 * (0+1)) by omega),
    if_neg (show ¬(2*t+1+2*(0) ≤ (4*t+2*s+1 + 1 * j) ∧ (4*t+2*s+1 + 1 * j) < 2*t+1+2*(0) + 2 * (s) ∧ (4*t+2*s+1 + 1 * j) % 2 = (2*t+1+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+2+(0) ≤ (4*t+2*s+1 + 1 * j) ∧ (4*t+2*s+1 + 1 * j) < 2*t+2*s+2+(0) + 1 * (s-1)) by omega),
    if_neg (show ¬(2*t+2*(0) ≤ (4*t+2*s+1 + 1 * j) ∧ (4*t+2*s+1 + 1 * j) < 2*t+2*(0) + 2 * (s+1) ∧ (4*t+2*s+1 + 1 * j) % 2 = (2*t+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+2+2*(0) ≤ (4*t+2*s+1 + 1 * j) ∧ (4*t+2*s+1 + 1 * j) < 4*t+2+2*(0) + 2 * (s-1) ∧ (4*t+2*s+1 + 1 * j) % 2 = (4*t+2+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+1+2*(0) ≤ (4*t+2*s+1 + 1 * j) ∧ (4*t+2*s+1 + 1 * j) < 4*t+1+2*(0) + 2 * (s) ∧ (4*t+2*s+1 + 1 * j) % 2 = (4*t+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+2*s+2+(0) ≤ (4*t+2*s+1 + 1 * j) ∧ (4*t+2*s+1 + 1 * j) < 4*t+2*s+2+(0) + 1 * (2*s)) by omega),
    if_neg (show ¬(4*t-s+(0) ≤ (4*t+2*s+1 + 1 * j) ∧ (4*t+2*s+1 + 1 * j) < 4*t-s+(0) + 1 * (s)) by omega),
    if_neg (show ¬(4*t+2*s ≤ (4*t+2*s+1 + 1 * j) ∧ (4*t+2*s+1 + 1 * j) < 4*t+2*s + 1 * (0+1)) by omega),
    if_pos (show 4*t+2*s+1 ≤ (4*t+2*s+1 + 1 * j) ∧ (4*t+2*s+1 + 1 * j) < 4*t+2*s+1 + 1 * (0+1) by omega)]
  all_goals omega

theorem a2_row15 (s t j : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) (hj : j < 0+1) :
    a2 s t (4*t + 1 * j) = 4*t := by
  unfold a2
  rw [if_neg (show ¬(4*s+3+2*(0) ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 4*s+3+2*(0) + 2 * (t-2*s-1) ∧ (4*t + 1 * j) % 2 = (4*s+3+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+1+2*(0) ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 2*t+3*s+1+2*(0) + 2 * (t-2*s) ∧ (4*t + 1 * j) % 2 = (2*t+3*s+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*s+2+2*(0) ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 4*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*t + 1 * j) % 2 = (4*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+3*s+2+2*(0) ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 2*t+3*s+2+2*(0) + 2 * (t-2*s-1) ∧ (4*t + 1 * j) % 2 = (2*t+3*s+2+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+1 ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 2*t+2*s+1 + 1 * (0+1)) by omega),
    if_neg (show ¬(2*t+1+2*(0) ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 2*t+1+2*(0) + 2 * (s) ∧ (4*t + 1 * j) % 2 = (2*t+1+2*(0)) % 2) by omega),
    if_neg (show ¬(2*t+2*s+2+(0) ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 2*t+2*s+2+(0) + 1 * (s-1)) by omega),
    if_neg (show ¬(2*t+2*(0) ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 2*t+2*(0) + 2 * (s+1) ∧ (4*t + 1 * j) % 2 = (2*t+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+2+2*(0) ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 4*t+2+2*(0) + 2 * (s-1) ∧ (4*t + 1 * j) % 2 = (4*t+2+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+1+2*(0) ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 4*t+1+2*(0) + 2 * (s) ∧ (4*t + 1 * j) % 2 = (4*t+1+2*(0)) % 2) by omega),
    if_neg (show ¬(4*t+2*s+2+(0) ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 4*t+2*s+2+(0) + 1 * (2*s)) by omega),
    if_neg (show ¬(4*t-s+(0) ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 4*t-s+(0) + 1 * (s)) by omega),
    if_neg (show ¬(4*t+2*s ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 4*t+2*s + 1 * (0+1)) by omega),
    if_neg (show ¬(4*t+2*s+1 ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 4*t+2*s+1 + 1 * (0+1)) by omega),
    if_pos (show 4*t ≤ (4*t + 1 * j) ∧ (4*t + 1 * j) < 4*t + 1 * (0+1) by omega)]
  all_goals omega

set_option maxHeartbeats 20000000 in
theorem fills2 (s t : ℕ) (hs : 1 ≤ s) (ht : 2*s+1 ≤ t) :
    Fills (4*s+2) (4 * t) (a2 s t) (Finset.Icc 1 (8 * t)) := by
  apply fills_Icc_of (by ring)
  · intro i hi1 hi2
    by_cases h4_0 : i < 2*t+2*(0)
    · by_cases hq6 : i % 2 = (4*s+2+2*(0)) % 2
      · obtain ⟨j, hj, rfl⟩ : ∃ j, j < t-2*s-1 ∧ i = 4*s+2+2*(0) + 2 * j :=
          ⟨((i - (4*s+2+2*(0))) / 2), by omega, by omega⟩
        rw [a2_row3 s t j hs ht hj]
        omega
      · obtain ⟨j, hj, rfl⟩ : ∃ j, j < t-2*s-1 ∧ i = 4*s+3+2*(0) + 2 * j :=
          ⟨((i - (4*s+3+2*(0))) / 2), by omega, by omega⟩
        rw [a2_row1 s t j hs ht hj]
        omega
    by_cases h4_1 : i < 2*t+2*s+1
    · by_cases hq6 : i % 2 = (2*t+2*(0)) % 2
      · obtain ⟨j, hj, rfl⟩ : ∃ j, j < s+1 ∧ i = 2*t+2*(0) + 2 * j :=
          ⟨((i - (2*t+2*(0))) / 2), by omega, by omega⟩
        rw [a2_row8 s t j hs ht hj]
        omega
      · obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ i = 2*t+1+2*(0) + 2 * j :=
          ⟨((i - (2*t+1+2*(0))) / 2), by omega, by omega⟩
        rw [a2_row6 s t j hs ht hj]
        omega
    by_cases h4_2 : i < 2*t+2*s+2+(0)
    · obtain ⟨j, hj, rfl⟩ : ∃ j, j < 0+1 ∧ i = 2*t+2*s+1 + 1 * j :=
        ⟨((i - (2*t+2*s+1)) / 2), by omega, by omega⟩
      rw [a2_row5 s t j hs ht hj]
      omega
    by_cases h4_3 : i < 2*t+3*s+1+2*(0)
    · obtain ⟨j, hj, rfl⟩ : ∃ j, j < s-1 ∧ i = 2*t+2*s+2+(0) + 1 * j :=
        ⟨(i - (2*t+2*s+2+(0))), by omega, by omega⟩
      rw [a2_row7 s t j hs ht hj]
      omega
    by_cases h4_4 : i < 4*t-s+(0)
    · by_cases hq6 : i % 2 = (2*t+3*s+1+2*(0)) % 2
      · obtain ⟨j, hj, rfl⟩ : ∃ j, j < t-2*s ∧ i = 2*t+3*s+1+2*(0) + 2 * j :=
          ⟨((i - (2*t+3*s+1+2*(0))) / 2), by omega, by omega⟩
        rw [a2_row2 s t j hs ht hj]
        omega
      · obtain ⟨j, hj, rfl⟩ : ∃ j, j < t-2*s-1 ∧ i = 2*t+3*s+2+2*(0) + 2 * j :=
          ⟨((i - (2*t+3*s+2+2*(0))) / 2), by omega, by omega⟩
        rw [a2_row4 s t j hs ht hj]
        omega
    by_cases h4_5 : i < 4*t
    · obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ i = 4*t-s+(0) + 1 * j :=
        ⟨(i - (4*t-s+(0))), by omega, by omega⟩
      rw [a2_row12 s t j hs ht hj]
      omega
    by_cases h4_6 : i < 4*t+1+2*(0)
    · obtain ⟨j, hj, rfl⟩ : ∃ j, j < 0+1 ∧ i = 4*t + 1 * j :=
        ⟨((i - (4*t)) / 2), by omega, by omega⟩
      rw [a2_row15 s t j hs ht hj]
      omega
    by_cases h4_7 : i < 4*t+2*s
    · by_cases hq6 : i % 2 = (4*t+1+2*(0)) % 2
      · obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ i = 4*t+1+2*(0) + 2 * j :=
          ⟨((i - (4*t+1+2*(0))) / 2), by omega, by omega⟩
        rw [a2_row10 s t j hs ht hj]
        omega
      · obtain ⟨j, hj, rfl⟩ : ∃ j, j < s-1 ∧ i = 4*t+2+2*(0) + 2 * j :=
          ⟨((i - (4*t+2+2*(0))) / 2), by omega, by omega⟩
        rw [a2_row9 s t j hs ht hj]
        omega
    by_cases h4_8 : i < 4*t+2*s+1
    · obtain ⟨j, hj, rfl⟩ : ∃ j, j < 0+1 ∧ i = 4*t+2*s + 1 * j :=
        ⟨((i - (4*t+2*s)) / 2), by omega, by omega⟩
      rw [a2_row13 s t j hs ht hj]
      omega
    by_cases h4_9 : i < 4*t+2*s+2+(0)
    · obtain ⟨j, hj, rfl⟩ : ∃ j, j < 0+1 ∧ i = 4*t+2*s+1 + 1 * j :=
        ⟨((i - (4*t+2*s+1)) / 2), by omega, by omega⟩
      rw [a2_row14 s t j hs ht hj]
      omega
    obtain ⟨j, hj, rfl⟩ : ∃ j, j < 2*s ∧ i = 4*t+2*s+2+(0) + 1 * j :=
      ⟨(i - (4*t+2*s+2+(0))), by omega, by omega⟩
    rw [a2_row11 s t j hs ht hj]
    omega
  · intro p hp1 hp2
    by_cases h4_0 : p < t-s-(0)+1-(s)
    · refine ⟨2*t+3*s+1+2*(0) + 2 * (t-2*s-(0) - p), by omega, by omega, Or.inl ?_⟩
      rw [a2_row2 s t (t-2*s-(0) - p) hs ht (by omega)]
      omega
    by_cases h4_1 : p < 2*t-3*s-1-(0)+1-(t-2*s-1)
    · refine ⟨4*t+1+2*(0) + 2 * (t-s-(0) - p), by omega, by omega, Or.inl ?_⟩
      rw [a2_row10 s t (t-s-(0) - p) hs ht (by omega)]
      omega
    by_cases h4_2 : p < 2*t-3*s+(0)
    · refine ⟨4*s+3+2*(0) + 2 * (2*t-3*s-1-(0) - p), by omega, by omega, Or.inl ?_⟩
      rw [a2_row1 s t (2*t-3*s-1-(0) - p) hs ht (by omega)]
      omega
    by_cases h4_3 : p < 2*t-s
    · refine ⟨4*t+2*s+2+(0) + 1 * (p - (2*t-3*s+(0))), by omega, by omega, Or.inl ?_⟩
      rw [a2_row11 s t (p - (2*t-3*s+(0))) hs ht (by omega)]
      omega
    by_cases h4_4 : p < 2*t-(0)+1-(s)
    · refine ⟨4*t+2*s+1 + 1 * 0, by omega, by omega, Or.inl ?_⟩
      rw [a2_row14 s t 0 hs ht (by omega)]
      omega
    by_cases h4_5 : p < 2*t+1+(0)
    · refine ⟨2*t+1+2*(0) + 2 * (2*t-(0) - p), by omega, by omega, Or.inl ?_⟩
      rw [a2_row6 s t (2*t-(0) - p) hs ht (by omega)]
      omega
    by_cases h4_6 : p < 2*t+s+1
    · refine ⟨4*t-s+(0) + 1 * (p - (2*t+1+(0))), by omega, by omega, Or.inl ?_⟩
      rw [a2_row12 s t (p - (2*t+1+(0))) hs ht (by omega)]
      omega
    by_cases h4_7 : p < 2*t+s+2+(0)
    · refine ⟨4*t+2*s + 1 * 0, by omega, by omega, Or.inl ?_⟩
      rw [a2_row13 s t 0 hs ht (by omega)]
      omega
    by_cases h4_8 : p < 3*t+1-(0)+1-(s+1)
    · refine ⟨4*s+3+2*(0) + 2 * (p - (2*t+s+2+(0))), by omega, by omega, Or.inr ?_⟩
      rw [a2_row1 s t (p - (2*t+s+2+(0))) hs ht (by omega)]
      omega
    by_cases h4_9 : p < 3*t+s-(0)+1-(s-1)
    · refine ⟨2*t+2*(0) + 2 * (3*t+1-(0) - p), by omega, by omega, Or.inl ?_⟩
      rw [a2_row8 s t (3*t+1-(0) - p) hs ht (by omega)]
      omega
    by_cases h4_10 : p < 3*t+s+1+(0)
    · refine ⟨4*t+2+2*(0) + 2 * (3*t+s-(0) - p), by omega, by omega, Or.inl ?_⟩
      rw [a2_row9 s t (3*t+s-(0) - p) hs ht (by omega)]
      omega
    by_cases h4_11 : p < 4*t-s+1+(0)
    · refine ⟨2*t+3*s+1+2*(0) + 2 * (p - (3*t+s+1+(0))), by omega, by omega, Or.inr ?_⟩
      rw [a2_row2 s t (p - (3*t+s+1+(0))) hs ht (by omega)]
      omega
    by_cases h4_12 : p < 4*t
    · refine ⟨2*t+2*s+2+(0) + 1 * (p - (4*t-s+1+(0))), by omega, by omega, Or.inl ?_⟩
      rw [a2_row7 s t (p - (4*t-s+1+(0))) hs ht (by omega)]
      omega
    by_cases h4_13 : p < 4*t+1+(0)
    · refine ⟨4*t + 1 * 0, by omega, by omega, Or.inl ?_⟩
      rw [a2_row15 s t 0 hs ht (by omega)]
      omega
    by_cases h4_14 : p < 5*t-s-1-(0)+1-(t-2*s-1)
    · refine ⟨2*t+1+2*(0) + 2 * (p - (4*t+1+(0))), by omega, by omega, Or.inr ?_⟩
      rw [a2_row6 s t (p - (4*t+1+(0))) hs ht (by omega)]
      omega
    by_cases h4_15 : p < 5*t-s
    · refine ⟨2*t+3*s+2+2*(0) + 2 * (5*t-s-1-(0) - p), by omega, by omega, Or.inl ?_⟩
      rw [a2_row4 s t (5*t-s-1-(0) - p) hs ht (by omega)]
      omega
    by_cases h4_16 : p < 5*t-s+1+(0)
    · refine ⟨2*t+2*s+1 + 1 * 0, by omega, by omega, Or.inl ?_⟩
      rw [a2_row5 s t 0 hs ht (by omega)]
      omega
    by_cases h4_17 : p < 5*t+1+(0)
    · refine ⟨4*t+1+2*(0) + 2 * (p - (5*t-s+1+(0))), by omega, by omega, Or.inr ?_⟩
      rw [a2_row10 s t (p - (5*t-s+1+(0))) hs ht (by omega)]
      omega
    by_cases h4_18 : p < 6*t-s-(0)+1-(t-2*s-1)
    · refine ⟨2*t+2*(0) + 2 * (p - (5*t+1+(0))), by omega, by omega, Or.inr ?_⟩
      rw [a2_row8 s t (p - (5*t+1+(0))) hs ht (by omega)]
      omega
    by_cases h4_19 : p < 6*t-s+1+2*(0)
    · refine ⟨4*s+2+2*(0) + 2 * (6*t-s-(0) - p), by omega, by omega, Or.inl ?_⟩
      rw [a2_row3 s t (6*t-s-(0) - p) hs ht (by omega)]
      omega
    by_cases h4_20 : p < 6*t+3*s+1
    · by_cases hq6 : p % 2 = (6*t-s+1+2*(0)) % 2
      · by_cases h8_0 : p < 6*t+s+1
        · refine ⟨4*t-s+(0) + 1 * ((p - (6*t-s+1+2*(0))) / 2), by omega, by omega, Or.inr ?_⟩
          rw [a2_row12 s t ((p - (6*t-s+1+2*(0))) / 2) hs ht (by omega)]
          omega
        by_cases h8_1 : p < 6*t+s+3+2*(0)
        · refine ⟨4*t+2*s+1 + 1 * 0, by omega, by omega, Or.inr ?_⟩
          rw [a2_row14 s t 0 hs ht (by omega)]
          omega
        refine ⟨2*t+2*s+2+(0) + 1 * ((p - (6*t+s+3+2*(0))) / 2), by omega, by omega, Or.inr ?_⟩
        rw [a2_row7 s t ((p - (6*t+s+3+2*(0))) / 2) hs ht (by omega)]
        omega
      · refine ⟨4*t+2*s+2+(0) + 1 * ((p - (6*t-s+2+2*(0))) / 2), by omega, by omega, Or.inr ?_⟩
        rw [a2_row11 s t ((p - (6*t-s+2+2*(0))) / 2) hs ht (by omega)]
        omega
    by_cases h4_21 : p < 6*t+3*s+2+(0)
    · refine ⟨4*t+2*s + 1 * 0, by omega, by omega, Or.inr ?_⟩
      rw [a2_row13 s t 0 hs ht (by omega)]
      omega
    by_cases h4_22 : p < 7*t+s+1
    · refine ⟨4*s+2+2*(0) + 2 * (p - (6*t+3*s+2+(0))), by omega, by omega, Or.inr ?_⟩
      rw [a2_row3 s t (p - (6*t+3*s+2+(0))) hs ht (by omega)]
      omega
    by_cases h4_23 : p < 7*t+s+2+(0)
    · refine ⟨2*t+2*s+1 + 1 * 0, by omega, by omega, Or.inr ?_⟩
      rw [a2_row5 s t 0 hs ht (by omega)]
      omega
    by_cases h4_24 : p < 7*t+2*s+1+(0)
    · refine ⟨4*t+2+2*(0) + 2 * (p - (7*t+s+2+(0))), by omega, by omega, Or.inr ?_⟩
      rw [a2_row9 s t (p - (7*t+s+2+(0))) hs ht (by omega)]
      omega
    by_cases h4_25 : p < 8*t
    · refine ⟨2*t+3*s+2+2*(0) + 2 * (p - (7*t+2*s+1+(0))), by omega, by omega, Or.inr ?_⟩
      rw [a2_row4 s t (p - (7*t+2*s+1+(0))) hs ht (by omega)]
      omega
    refine ⟨4*t + 1 * 0, by omega, by omega, Or.inr ?_⟩
    rw [a2_row15 s t 0 hs ht (by omega)]
    omega


end Alspach.Langford
