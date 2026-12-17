module
public import Sagan.Rows
public section
namespace Sagan
open Finset

private theorem slideDiff (h : ℕ) (u : ℤ → ℚ) (n : ℤ) :
    win h u (n+1) - win h u n = u n - u (n-h) := by
  induction h with
  | zero => simp [win]
  | succ h ih =>
    unfold win at *
    rw [sum_range_succ, sum_range_succ, show n+1-h-1 = n-h by omega,
      show n-((h+1 : ℕ) : ℤ) = n-h-1 by omega]
    linarith

private theorem bneg (c : List ℕ) (n : ℤ) (hn : n < 0) : b c n = 0 := by
  have e : rows c n = ∅ := by
    ext x
    rw [memRows]
    simp only [notMem_empty, iff_false]
    omega
  simp [b, ksum, e]

private theorem bzero (c : List ℕ) : b c 0 = 1 := by
  cases c with
  | nil => simp [b,K,point,one]
  | cons h c =>
    change point 0 one + win h (b c) 0 = 1
    have z : win h (b c) 0 = 0 := sum_eq_zero fun i _ => bneg _ _ (by omega)
    simp [z,point,one]

private theorem diff (h : ℕ) (c : List ℕ) (n : ℤ) (hn : 0 < n) :
    b (h::c) (n+1) - b (h::c) n = b c n - b c (n-h) := by
  change point (n+1) one + win h (b c) (n+1) - (point n one + win h (b c) n) = _
  simp [point, show n+1 ≠ 0 by omega, show n ≠ 0 by omega, slideDiff]

private theorem walk (u : ℤ → ℚ) (i j : ℤ) (e : i ≤ j)
    (h : ∀ n, i ≤ n → n < j → u n ≤ u (n+1)) : u i ≤ u j := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, j = i+k := ⟨(j-i).toNat, by omega⟩
  subst j
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact (ih (by omega) (fun n a b => h n a (by omega))).trans (h _ (by omega) (by omega))

theorem mode (c : List ℕ) (hc : Positive c) :
    ∃ m : ℕ, (∀ n : ℤ, n < m → b c n ≤ b c (n+1)) ∧
      (∀ n : ℤ, (m : ℤ) ≤ n → b c (n+1) ≤ b c n) := by
  classical
  induction c with
  | nil =>
    refine ⟨0, ?_, ?_⟩ <;> intro n hn <;> simp only [b,K,point,one] <;>
      split_ifs <;> first | omega | simp
  | cons h c ih =>
    obtain ⟨m,up,dn⟩ := ih (fun i hi => hc i (by simp [hi]))
    have hh := hc h (by simp)
    have u (i j : ℤ) (e : i ≤ j) (l : j ≤ m) : b c i ≤ b c j :=
      walk _ _ _ e fun n _ hn => up n (by omega)
    have d (i j : ℤ) (e : i ≤ j) (l : (m : ℤ) ≤ i) : b c j ≤ b c i := by
      have z := walk (fun n => -b c n) i j e fun n hn _ => neg_le_neg (dn n (by omega))
      exact neg_le_neg_iff.mp z
    let tail (k : ℕ) := ∀ n : ℤ, (k : ℤ) ≤ n → b (h::c) (n+1) ≤ b (h::c) n
    have ex : ∃ k, tail k := by
      refine ⟨m+h, fun n hn => sub_nonpos.mp ?_⟩
      rw [diff _ _ _ (by omega)]
      exact sub_nonpos.mpr (d _ _ (by omega) (by omega))
    refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
    intro i hi
    rcases lt_trichotomy i 0 with l|rfl|l
    · rw [bneg _ _ l]
      by_cases z : i+1 = 0
      · simp [z,bzero]
      · rw [bneg _ _ (by omega)]
    · have z : b (h::c) 1 - b (h::c) 0 = 0 := by
        change point 1 one + win h (b c) 1 - b (h::c) 0 = 0
        have w := slideDiff h (b c) 0
        have v : win h (b c) 0 = 0 := sum_eq_zero fun i _ => bneg _ _ (by omega)
        rw [v, bzero, bneg c (0-h) (by omega)] at w
        simp [point,bzero] at *
        linarith
      simpa using (sub_eq_zero.mp z).symm.le
    by_contra! drop
    have z := diff h c i l
    have t : b c i < b c (i-h) := by linarith
    have mi : (m : ℤ) < i := lt_of_not_ge fun e => t.not_ge (u _ _ (by omega) e)
    have ht : tail i.toNat := by
      intro j hj
      apply sub_nonpos.mp
      rw [diff _ _ _ (by omega)]
      apply sub_nonpos.mpr
      by_cases e : (m : ℤ) ≤ j-h
      · exact d _ _ (by omega) e
      exact (d i j (by omega) mi.le).trans (t.le.trans (u _ _ (by omega) (by omega)))
    have := Nat.find_min' ex ht
    omega
end Sagan
