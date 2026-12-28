module

public import Joined.Last.Avg
public import Joined.TailComparison
public import Joined.Window.Ranks

@[expose] public section

open Finset Window

namespace WindowRanks

private theorem rank_positive_feasible {a : Parameters} (b : Split a) (j : ℕ)
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d)
    (hin : b.K + j ≤ b.m) (hout : j ≤ b.g) (hN : b.g ≤ b.N) :
    (b.rank j).Nonempty := by
  have hadd : b.K + j + (b.g - j) = a.d := by unfold Split.g at *; omega
  have hc := Window.rank_card b hm (b.K + j) (b.g - j) hadd
  rw [show ((b.K + j : ℕ) : ℤ) - b.K = j by omega] at hc
  exact card_pos.mp (hc ▸ Nat.mul_pos (Nat.choose_pos hin) (Nat.choose_pos (by omega)))

private theorem rank_p_eq_acc {a : Parameters} (b : Split a) (D : Family a.n)
    (j : ℕ) (hm : b.m ≤ a.n) (hK : b.K ≤ a.d)
    (hin : b.K + j ≤ b.m) (hout : j ≤ b.g) (hN : b.g ≤ b.N) :
    b.p D j = Last.acc b.m a.d D (b.K + j) := by
  have hk : b.K + j ≤ a.d := by unfold Split.g at hout; omega
  have hl : a.d - (b.K + j) ≤ a.n - b.m := by
    change b.g ≤ a.n - b.m at hN
    unfold Split.g at hN
    omega
  have heq : b.rank j = Last.slice a.n b.m a.d (b.K + j) := by
    ext X
    rw [Split.rank, mem_filter, Window.mem_slice, Last.mem_slice]
    change X.card = a.d ∧ (prefixCount b.m X : ℤ) - b.K = j ↔
      X.card = a.d ∧ prefixCount b.m X = b.K + j
    omega
  rw [Last.acc_eq hm hin hk hl, Finset.expect_eq_sum_div_card, Split.p, heq]
  unfold Last.ind
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  simp only [filter_mem_eq_inter]

/-- Moving upward in the same split reduces acceptance for a shifted family.
The lower rank has enough space for both parts of a row. -/
theorem positive_acceptance_antitone {a : Parameters} (b : Split a) (D : Family a.n)
    (hs : Shifted D) (hD : Admissible a D) (hd : 0 < a.d)
    (hroom : a.d + b.m ≤ a.n) (hK : b.K ≤ a.d)
    (hN : b.g ≤ b.N) {i j : ℕ} (hij : i ≤ j)
    (hi : b.K + i ≤ b.m) (hig : i ≤ b.g) :
    b.p D j ≤ b.p D i := by
  by_cases H : (b.rank j).Nonempty
  swap
  · rw [Split.p, not_nonempty_iff_eq_empty.mp H]
    simp only [empty_inter, card_empty, Nat.cast_zero, zero_div]
    unfold Split.p
    positivity
  have hm : b.m ≤ a.n := by omega
  obtain ⟨_, hj, hg, _⟩ := Window.rank_bounds hm hK H
  rw [rank_p_eq_acc b D j hm hK (by exact_mod_cast hj) (by omega) hN,
    rank_p_eq_acc b D i hm hK hi hig hN]
  have hSize : Last.Sized a.d D := fun X hX => hD.1 X hX
  have hShift : Last.Shifted D := by
    intro X hX x y hxy hx hy
    exact hs X x y hX hx hy hxy
  exact Last.acc_anti hSize hShift hroom hd (by omega)

/-- One-step decay of the weighted acceptance masses beyond the comparison
window. The case where the outside part terminates the window is exact. -/
theorem weighted_acceptance_halving {a : Parameters} (b : Split a) (D : Family a.n)
    (hs : Shifted D) (hD : Admissible a D) (hd : 0 < a.d)
    (hroom : a.d + b.m ≤ a.n) (hK : b.K ≤ a.d)
    (hr : 100 ≤ a.r)
    (hpopI : (b.m : ℝ) ≤ 2 * a.r * b.K)
    (hpopO : (a.r : ℝ) * b.g ≤ 2 * b.N)
    (j : ℕ) (hj : min b.g (a.r * b.K / 10) ≤ j) :
    b.W (j + 1 : ℕ) * b.p D (j + 1 : ℕ) ≤ (b.W j * b.p D j) / 2 := by
  have hn : 0 ≤ b.W j * b.p D j / 2 := by unfold Split.W Split.p; positivity
  by_cases H : (b.rank (j + 1 : ℕ)).Nonempty
  swap
  · rw [Split.W, not_nonempty_iff_eq_empty.mp H]
    simp only [card_empty, Nat.cast_zero, zero_div, zero_mul]
    exact hn
  have hm : b.m ≤ a.n := by omega
  have hN : b.g ≤ b.N := by unfold Split.g Split.N; omega
  obtain ⟨_, hin, hout, _⟩ := Window.rank_bounds hm hK H
  have hJ : j < b.g := by push_cast at hout; omega
  have hil : b.K + j ≤ b.m := by push_cast at hin; omega
  have hprev := rank_positive_feasible b j hm hK hil hJ.le hN
  have hsmall := positive_acceptance_antitone b D hs hD hd hroom hK hN
    (Nat.le_succ j) hil hJ.le
  have hfar : (a.r : ℝ) * b.K ≤ 10 * ((j : ℝ) + 1) := by
    have hcut : a.r * b.K / 10 ≤ j := by
      have h := min_def b.g (a.r * b.K / 10)
      split at h <;> omega
    have hnat : a.r * b.K ≤ 10 * (j + 1) := by omega
    exact_mod_cast hnat
  have hratio := rank_ratio_far_right b (j : ℤ) hr (by positivity)
    (by exact_mod_cast hJ.le) hpopI hpopO hfar
  have hW : 0 < b.W j := by
    unfold Split.W
    exact div_pos (by exact_mod_cast card_pos.mpr hprev)
      (by exact_mod_cast card_pos.mpr ⟨hprev.choose, (mem_filter.mp hprev.choose_spec).1⟩)
  have hh := Window.rank_ratio b j hm hK hprev
  have hstep : b.W (j + 1 : ℕ) ≤ b.W j / 2 := by
    push_cast
    rw [← hh] at hratio
    linarith only [(div_le_iff₀ hW).mp hratio]
  calc
    _ ≤ (b.W j / 2) * b.p D j := mul_le_mul hstep hsmall
      (by unfold Split.p; positivity) (by positivity)
    _ = _ := by ring

end WindowRanks
