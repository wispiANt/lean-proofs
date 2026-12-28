module

public import Joined.Window.Parameters
public import Joined.Window.RankLog

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window

theorem rank_nonempty_of_bounds {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (hK : b.K ≤ a.d) {j : ℤ}
    (hk₀ : 0 ≤ (b.K : ℤ) + j) (hkm : (b.K : ℤ) + j ≤ b.m)
    (hg₀ : 0 ≤ (b.g : ℤ) - j) (hgN : (b.g : ℤ) - j ≤ b.N) : (b.rank j).Nonempty := by
  let k := ((b.K : ℤ) + j).toNat
  let g := ((b.g : ℤ) - j).toNat
  have hk : (k : ℤ) = (b.K : ℤ) + j := Int.toNat_of_nonneg hk₀
  have hg : (g : ℤ) = (b.g : ℤ) - j := Int.toNat_of_nonneg hg₀
  have hg' : b.g = a.d - b.K := rfl
  have hSum : k + g = a.d := by omega
  have hcard := rank_card b hm k g hSum
  rw [show (k : ℤ) - b.K = j by omega] at hcard
  exact card_pos.mp (hcard ▸ Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))

theorem finite_rank_expansion {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hK : b.K ≤ a.d) (d : ℝ) (N : ℕ) (hd : 0 < d)
    (h₁ : d ≤ (b.m : ℝ) - b.K) (h₂ : d ≤ (b.K : ℝ))
    (h₃ : d ≤ (b.g : ℝ)) (h₄ : d ≤ (b.N : ℝ) - b.g) (hN : (N : ℝ) + 1 ≤ d / 2) :
    ∀ j : ℤ, |j| ≤ (N : ℤ) →
      |Real.log (b.W j / b.W 0) - b.ell * j +
        (1 / ((b.m : ℝ) - b.K) + 1 / (b.g : ℝ) + 1 / (b.K : ℝ) +
          1 / ((b.N : ℝ) - b.g)) * (j : ℝ)^2 / 2| ≤
        |(j : ℝ)| * (4 / d + 8 / d^2 * (|(j : ℝ)| + 1)^2) := by
  have hNonempty (j : ℤ) (hj : |j| ≤ (N : ℤ)) : (b.rank j).Nonempty := by
    have hj' : |(j : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hj
    obtain ⟨hjl, hjr⟩ := abs_le.mp hj'
    apply rank_nonempty_of_bounds hm hK
    · exact_mod_cast (show (0 : ℝ) ≤ b.K + j by linarith)
    · exact_mod_cast (show (b.K : ℝ) + j ≤ b.m by linarith)
    · exact_mod_cast (show (0 : ℝ) ≤ b.g - (j : ℝ) by linarith)
    · exact_mod_cast (show (b.g : ℝ) - j ≤ b.N by linarith)
  have hP : ∀ j : ℤ, |j| ≤ (N : ℤ) → 0 < b.W j := by
    intro j hj
    obtain ⟨X, hX⟩ := hNonempty j hj
    have hS : (slice a.n a.d).Nonempty := ⟨X, (mem_filter.mp hX).1⟩
    exact div_pos (by exact_mod_cast card_pos.mpr (hNonempty j hj)) (by exact_mod_cast card_pos.mpr hS)
  have hR : ∀ j : ℤ, -(N : ℤ) ≤ j → j < N →
      b.W (j + 1) / b.W j =
        ((b.m : ℝ) - b.K - j) * ((b.g : ℝ) - j) /
          (((b.K : ℝ) + j + 1) * ((b.N : ℝ) - b.g + j + 1)) :=
    fun j hlo hhi => rank_ratio b j hm hK (hNonempty j (abs_le.mpr ⟨hlo, hhi.le⟩))
  have hem : (0 : ℝ) < b.m := by linarith
  have heN : (0 : ℝ) < b.N := by linarith
  have hEll : Real.log (((b.m : ℝ) - b.K) * b.g / ((b.K : ℝ) * ((b.N : ℝ) - b.g))) =
      b.ell := by
    unfold Split.ell Split.a Split.e
    congr 1
    field_simp
  simpa only [hEll] using log_rank_window b.W ((b.m : ℝ) - b.K) b.K b.g
    ((b.N : ℝ) - b.g) d N hd h₁ h₂ h₃ h₄ hN hP hR

end Window
