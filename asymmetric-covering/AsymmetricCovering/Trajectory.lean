module
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace AsymmetricCovering.Board
open Finset
noncomputable section

/-- Degree divided by the degree cap. N is the population scale. -/
def trajectory (K N c : ℝ) : ℕ → ℝ
  | 0 => c
  | i+1 => trajectory K N c i - K * (trajectory K N c i)^2 / N

def exposure (K N c : ℝ) (j : ℕ) := ∑ i ∈ range j, trajectory K N c i / N

variable {K N c : ℝ}

theorem trajectory_bounds (hk : 0 ≤ K) (hn : 0 < N) (hs : 2*K ≤ N)
    (hc : 0 < c) (hc' : c ≤ 1) (j : ℕ) :
    0 < trajectory K N c j ∧ trajectory K N c j ≤ 1 ∧
    c ≤ trajectory K N c j * (1 + 2*K*c*j/N) := by
  induction j with
  | zero => simp [trajectory,hc,hc']
  | succ j ih =>
    obtain ⟨hd,hle,hinv⟩ := ih
    let d := trajectory K N c j
    have hm : 2*K*d ≤ N := (mul_le_of_le_one_right (by positivity) hle).trans hs
    have hl : d/2 ≤ d-K*d^2/N := by
      rw [le_sub_comm,div_le_iff₀ hn]
      nlinarith [mul_le_mul_of_nonneg_right hm hd.le]
    rw [trajectory]
    refine ⟨lt_of_lt_of_le (half_pos hd) hl,
      (sub_le_self _ (by positivity)).trans hle, ?_⟩
    have hx : 1 ≤ (d-K*d^2/N) * (1/d + 2*K/N) := by
      have hd' : 0 < d := hd
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hm hk]
    push_cast
    have hd' : 0 < d := hd
    calc
      c ≤ (d-K*d^2/N) * (1/d + 2*K/N) * c := le_mul_of_one_le_left hc.le hx
      _ = (d-K*d^2/N) * (c/d + 2*K*c/N) := by ring
      _ ≤ (d-K*d^2/N) * ((1 + 2*K*c*j/N) + 2*K*c/N) := by
        apply mul_le_mul_of_nonneg_left _ (le_trans (by positivity) hl)
        exact add_le_add_left ((div_le_iff₀ hd').mpr (by rw [mul_comm]; exact hinv)) _
      _ = _ := by unfold d; ring

theorem exposure_grows (hk : 0 < K) (hn : 0 < N) (hs : 2*K ≤ N)
    (hc : 0 < c) (hc' : c ≤ 1) (j : ℕ) :
    1 + 2*K*c*j/N ≤ Real.exp (2*K*exposure K N c j) := by
  induction j with
  | zero => simp [exposure]
  | succ j ih =>
    have h := trajectory_bounds hk.le hn hs hc hc' j
    rw [exposure, sum_range_succ, ← exposure, mul_add, Real.exp_add]
    push_cast
    refine le_trans ?_ (mul_le_mul ih (Real.add_one_le_exp _)
      (by have := h.1; positivity) (Real.exp_pos _).le)
    have hh := mul_le_mul_of_nonneg_left h.2.2 (show 0 ≤ 2*K/N by positivity)
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]

theorem exposure_rounds (hk : 0 < K) (hc : 0 < c) (hc' : c ≤ 1) (L : ℝ) :
    ∃ s : ℕ, 0 < s ∧ ∀ n : ℕ, 0 < (n:ℝ) → 2*K ≤ n → L ≤ exposure K n c (s*n) := by
  obtain ⟨s,hs⟩ := exists_nat_gt (Real.exp (2*K*L) / (2*K*c))
  have hs0 : (0:ℝ) < s := lt_trans (by positivity) hs
  refine ⟨s,by exact_mod_cast hs0, ?_⟩
  intro n hn hn'
  have hx := exposure_grows hk hn hn' hc hc' (s*n)
  have he : 2*K*c*((s*n : ℕ):ℝ)/(n:ℝ) = s*(2*K*c) := by
    push_cast
    field_simp
  rw [he] at hx
  apply le_of_mul_le_mul_left _ (show 0 < 2*K by positivity)
  apply Real.exp_le_exp.mp
  exact le_trans ((div_lt_iff₀ (by positivity)).mp hs).le ((le_add_of_nonneg_left zero_le_one).trans hx)
end
end AsymmetricCovering.Board
