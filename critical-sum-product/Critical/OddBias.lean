module
public import Critical.FaceBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real CrossMany Filter Topology
namespace Critical.TwoRow
variable {k b r : ℕ} {ε η : ℝ}

theorem denominator (hb : 0 < b) (D : Family k) :
    ∃ n : ℕ, μ (1/(b:ℝ)) D * (b:ℝ)^k = n := by
  refine ⟨∑ A ∈ D, (b-1)^(k-A.card),?_⟩
  rw [μ,sum_mul,Nat.cast_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [Nat.cast_pow,Nat.cast_sub hb,Nat.cast_one,show 1-1/(b:ℝ) = (b-1)/b by field_simp]
  conv_lhs => rhs; rw [← Nat.add_sub_of_le (card_finset_fin_le A),pow_add]
  rw [div_pow,div_pow,one_pow]
  field_simp

theorem odd_gap (h : Odd b) (D : Family k) :
    1/(2*(b:ℝ)^k) ≤ |μ (1/(b:ℝ)) D-1/2| := by
  have hb : 0 < b := h.pos
  obtain ⟨n,e⟩ := denominator hb D
  rw [div_le_iff₀ (by positivity),mul_comm,← abs_of_pos (by positivity : (0:ℝ)<2*(b:ℝ)^k),
    ← abs_mul,show 2*(b:ℝ)^k*(μ (1/(b:ℝ)) D-1/2) = 2*n-(b:ℝ)^k by linarith]
  obtain ⟨j,u⟩ := (show Odd (b^k) from h.pow)
  have w : (b:ℝ)^k = 2*j+1 := by exact_mod_cast u
  rcases le_or_gt n j with v|v
  · have a : (n:ℝ) ≤ j := by exact_mod_cast v
    linarith [neg_le_abs (2*(n:ℝ)-(b:ℝ)^k)]
  have a : (j:ℝ)+1 ≤ n := by exact_mod_cast v
  linarith [le_abs_self (2*(n:ℝ)-(b:ℝ)^k)]

variable {p : Fin r → ℝ} {i j : Fin r}

def Winner (p : Fin r → ℝ) (i j : Fin r) (D : Family k) :=
  Downward D ∧ score p (fun a => dual (One.paired i j D a)) = M p 1

end Critical.TwoRow
