module

public import Chord.BernoulliEqualization
public import Chord.BinomialStrict
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Set

namespace Chord

theorem binomial_atom_gt_predecessor {n k : ℕ} (hk : k < n) {p : ℝ}
    (hp : p ∈ Ioo 0 1) (hmean : (k : ℝ) < (n : ℝ)*p) :
    (if k = 0 then (0 : ℝ) else
      ((n-1).choose (k-1) : ℝ)*p^(k-1)*(1-p)^(n-k)) <
      ((n-1).choose k : ℝ)*p^k*(1-p)^(n-1-k) := by
  by_cases h : k = 0
  · subst k
    simp only [ite_true,Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,Nat.sub_zero,one_mul]
    exact pow_pos (sub_pos.mpr hp.2) _
  · rw [ite_eq_right h]
    obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    have hk₀ : (0 : ℝ) < (k+1 : ℕ) := by positivity
    have hn₀ : (0 : ℝ) < (n-(k+1) : ℕ) := by exact_mod_cast (show 0 < n-(k+1) by omega)
    have he : ((n-1).choose (k+1) : ℝ)*(k+1 : ℕ) =
        ((n-1).choose k : ℝ)*(n-(k+1) : ℕ) := by
      have hC := Nat.choose_succ_right_eq (n-1) k
      rw [show n-1-k = n-(k+1) by omega] at hC
      exact_mod_cast hC
    have hineq : ((k+1 : ℕ) : ℝ)*(1-p) < (n-(k+1) : ℕ)*p := by
      rw [Nat.cast_sub hk.le]
      linarith only [hmean]
    have hchoose : (0 : ℝ) < (n-1).choose k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hfac : 0 < ((n-1).choose k : ℝ)*p^k*(1-p)^(n-1-(k+1)) :=
      mul_pos (mul_pos hchoose (pow_pos hp.1 _)) (pow_pos (sub_pos.mpr hp.2) _)
    apply (mul_lt_mul_iff_of_pos_right hk₀).mp
    have hleft : ((n-1).choose k : ℝ) * p^k * (1-p)^(n-(k+1)) * (k+1 : ℕ) =
        (((n-1).choose k : ℝ)*p^k*(1-p)^(n-1-(k+1))) * ((k+1 : ℕ)*(1-p)) := by
      have hpower : (1-p)^(n-(k+1)) = (1-p)^(n-1-(k+1))*(1-p) := by
        rw [← pow_succ, show n-1-(k+1)+1 = n-(k+1) by omega]
      rw [hpower]
      ring
    simp only [Nat.add_sub_cancel]
    rw [hleft]
    have hright : ((n-1).choose (k+1) : ℝ)*p^(k+1)*(1-p)^(n-1-(k+1))*(k+1 : ℕ) =
        (((n-1).choose k : ℝ)*p^k*(1-p)^(n-1-(k+1)))*((n-(k+1) : ℕ)*p) := by
      rw [pow_succ p k]
      linear_combination p^k*p*(1-p)^(n-1-(k+1))*he
    rw [hright]
    exact mul_lt_mul_of_pos_left hineq hfac

theorem bernoulliPair_split_lt {a₀ a₁ a₂ p t : ℝ}
    (h : a₁-a₂ < a₀-a₁) (ht : 0 < t) (hp : t < p) :
    bernoulliPairAverage a₀ a₁ a₂ p 0 < bernoulliPairAverage a₀ a₁ a₂ (p-t) t := by
  simp only [bernoulliPairAverage_eq,add_zero,mul_zero,zero_mul]
  have he : p-t+t = p := by ring
  rw [he]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos (sub_pos.mpr hp) ht) (by linarith))

end Chord
