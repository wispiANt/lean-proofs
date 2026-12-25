module

public import Shen.Structure.Separation.Global
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BrualdiShen.Separation
open Finset Staircase
variable {m n : ℕ} {A : Board m n} {γ s t : ℝ}

def eta (γ : ℝ) : ℝ := γ^2/100

def ball (A : Board m n) (i : Fin m) (t : ℝ) :=
  univ.filter fun j => rho A i j ≤ t

@[simp] theorem mem_ball (i j : Fin m) : j ∈ ball A i t ↔ rho A i j ≤ t := by
  simp [ball]

theorem ball_fraction (h : Balanced A) (hn : 0 < n) (hg : 0 ≤ γ) (hd : dense A γ)
    (i : Fin m) (ht : t ≤ 4 * eta γ) :
    ((ball A i t).card : ℝ) / m ≤ 1/2 - γ^2/2 := by
  have : Nonempty (Fin m) := ⟨i⟩
  have step (j : Fin m) : min (rho A i j) (1 - rho A i j) ≤
      (1 + 8 * eta γ) - rho A i j - (if rho A i j ≤ t then 1 else 0) := by
    split
    · exact (min_le_left _ _).trans (by linarith)
    have hp : 0 ≤ eta γ := div_nonneg (sq_nonneg _) (by norm_num)
    exact (min_le_right _ _).trans (by linarith)
  have bound := (mean_projective h.signs hn hg hd i).trans (avg_le step)
  rw [avg_sub,avg_sub,avg_const,mean_rho h hn,avg_filter,Fintype.card_fin] at bound
  unfold eta at bound
  unfold ball
  linarith only [bound,sq_nonneg γ]

/-- A closed ordinary Hamming ball, at any tested radius, omits at least
half the rows plus the quantified separation margin. -/
theorem one_ball (h : Balanced A) (hn : 0 < n) (hg : 0 ≤ γ) (hd : dense A γ)
    (i : Fin m) (ht : t ≤ 4 * eta γ) :
    ((ball A i t).card : ℝ) ≤ (1/2 - γ^2/2) * m := by
  have hm : (0:ℝ) < m := by exact_mod_cast (show 0 < m from Nat.zero_lt_of_lt i.isLt)
  exact (div_le_iff₀ hm).mp (ball_fraction h hn hg hd i ht)

theorem two_balls (h : Balanced A) (hn : 0 < n) (hg : 0 ≤ γ) (hd : dense A γ)
    (i j : Fin m) (hs : s ≤ 4 * eta γ) (ht : t ≤ 4 * eta γ) :
    ((ball A i s ∪ ball A j t).card : ℝ) ≤ (1 - γ^2) * m := by
  have hu : ((ball A i s ∪ ball A j t).card : ℝ) ≤
      ((ball A i s).card : ℝ) + ((ball A j t).card : ℝ) := by exact_mod_cast card_union_le _ _
  linarith only [hu,one_ball h hn hg hd i hs,one_ball h hn hg hd j ht]

end BrualdiShen.Separation
