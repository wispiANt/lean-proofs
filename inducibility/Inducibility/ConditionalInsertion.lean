module

public import Inducibility.Exchange
public import Inducibility.Pair

@[expose] public section
noncomputable section
namespace Inducibility.Model
open Finset
open scoped Classical
variable {α : Type} [Fintype α] (M : Model α)

lemma wedge_pos (v : α) : 0 ≤ M.Dv v := by
  apply sum_nonneg; intro i _
  apply sum_nonneg; intro j _
  have := M.pos i
  have := M.pos j
  unfold A
  split_ifs <;> simp; positivity

/-- Conditional insertion, averaged in the sum of absolute coefficient errors. -/
theorem insertion (n : ℕ) (hn : 2 ≤ n) {Δ : ℝ} (hd : ∀ v, M.d v ≤ Δ) :
    M.Insertion n Δ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let N := m+2
  have d0 : 0 ≤ Δ := by
    obtain ⟨v,_⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, M.w i ≠ 0 by rw [M.total]; norm_num)
    exact le_trans (sum_nonneg fun i _ => mul_nonneg (M.pos i)
      (show 0 ≤ M.A v i by unfold A; split <;> norm_num)) (hd v)
  have D0 : 0 ≤ M.D := sum_nonneg fun v _ => mul_nonneg (M.pos v) (M.wedge_pos v)
  let P (v : α) := M.pairTerm m v - ((M.d v)^2 • timesZ (M.h (m+1) v) +
      M.Dv v • (M.B m, M.S m - 3 * M.B m))
  have step (v : α) : size (M.h (N+1) v - M.prediction N v) ≤
      48 * (N.choose 3 : ℝ) * Δ * M.Dv v + (N.choose 2 : ℝ) * size (P v) := by
    rw [show M.h (N+1) v - M.prediction N v = (M.h (N+1) v - M.approxH m v) +
        (N.choose 2 : ℝ) • P v by
          unfold prediction approxH P N
          rw [smul_sub]
          abel]
    apply (rec_add _ _).trans
    rw [rec_smul (by positivity)]
    exact add_le_add ((M.truncation_avg m v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd v) (by positivity)) (M.wedge_pos v))) le_rfl
  unfold Insertion
  refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (step v) (M.pos v)).trans ?_
  simp only [mul_add, sum_add_distrib, mul_left_comm (M.w _) (48 * (N.choose 3 : ℝ) * Δ),
    mul_left_comm (M.w _) (N.choose 2 : ℝ), ← mul_sum]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (M.pair_bound m hd)
    (Nat.cast_nonneg (α := ℝ) (N.choose 2)))).trans ?_
  have c2 := Nat.choose_le_pow_div (α := ℝ) 2 N
  have c3 := Nat.choose_le_pow_div (α := ℝ) 3 N
  norm_num [Nat.factorial] at c2 c3
  change 48 * (N.choose 3 : ℝ) * Δ * M.D + (N.choose 2 : ℝ) * _ ≤ 20 * (N:ℝ)^3 * Δ * M.D
  have hm : (m:ℝ) ≤ N := by exact_mod_cast (show m ≤ N by unfold N; omega)
  calc
    _ ≤ 48 * ((N:ℝ)^3/6) * Δ * M.D + ((N:ℝ)^2/2) * (18 * N * Δ * M.D) := by gcongr
    _ ≤ _ := by linarith [show 0 ≤ (N:ℝ)^3 * Δ * M.D by positivity]

end Inducibility.Model
