module

public import Sumset.Polynomials
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace Sumsets.Four
noncomputable def F (q : ℕ) : ℝ := q * (U q : ℝ) / (q.choose 4 : ℝ)

private lemma difference {q : ℕ} (hq : 4 ≤ q) :
    F (q+1) - F q =
      (((q:ℝ)-3)*U (q+1) - q*U q) / (q.choose 4 : ℝ) := by
  have ha : (0:ℝ) < q.choose 4 := by exact_mod_cast Nat.choose_pos hq
  have hb : (0:ℝ) < (q+1).choose 4 := by exact_mod_cast Nat.choose_pos (by omega : 4 ≤ q+1)
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq q 4)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at he
  push_cast at he
  unfold F
  rw [sub_div]
  congr 1
  rw [div_eq_div_iff hb.ne' ha.ne']
  push_cast
  linear_combination (U (q+1) : ℝ) * he

theorem peaks (n : ℕ) (hn : 3 ≤ n) :
    F (12*n) < F (12*n+1) ∧ F (12*n+2) < F (12*n+1) := by
  have a := congrArg (Int.cast : ℤ → ℝ) (count0 n)
  have b := congrArg (Int.cast : ℤ → ℝ) (count1 n)
  have c := congrArg (Int.cast : ℤ → ℝ) (count2 n)
  push_cast at a b c
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have ht : (0:ℝ) ≤ (n:ℝ) - 3 := by linarith
  constructor
  · rw [← sub_pos, difference (by omega : 4 ≤ 12*n)]
    apply div_pos _ (by exact_mod_cast Nat.choose_pos (by omega : 4 ≤ 12*n))
    rw [a,b]
    push_cast
    have H : (0:ℝ) < 66*((n:ℝ)-3)^2 + 369*((n:ℝ)-3) + 513 := by positivity
    linarith only [H]
  · change F (12*n+1+1) < F (12*n+1)
    rw [← sub_neg, difference (by omega : 4 ≤ 12*n+1)]
    apply div_neg_of_neg_of_pos _ (by exact_mod_cast Nat.choose_pos (by omega : 4 ≤ 12*n+1))
    change ((↑(12*n+1:ℕ) : ℝ)-3)*U (12*n+2) - ↑(12*n+1:ℕ)*U (12*n+1) < (0:ℝ)
    rw [b,c]
    push_cast
    have H : (0:ℝ) < 6*((n:ℝ)-3)^2 + 23*((n:ℝ)-3) + 15 := by positivity
    linarith only [H]

theorem neither_eventually_monotone :
    (¬ ∃ N : ℕ, MonotoneOn F (Set.Ici N)) ∧
    (¬ ∃ N : ℕ, AntitoneOn F (Set.Ici N)) := by
  constructor
  · rintro ⟨N, h⟩
    apply (peaks (N+3) (by omega)).2.not_ge
    apply h <;> first | omega | (rw [Set.mem_Ici]; omega)
  · rintro ⟨N, h⟩
    apply (peaks (N+3) (by omega)).1.not_ge
    apply h <;> first | omega | (rw [Set.mem_Ici]; omega)

end Sumsets.Four
