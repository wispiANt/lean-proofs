module

public import Joined.Recover.LocalRankSummation

@[expose] public section

open Finset

namespace Window.Recover

/-- Summing the cell-count losses by height gives an exponential
tail even with the linear number of occupied cells. -/
theorem cell_height_tail {c : ℝ} (hc : 0 < c) (H N : ℕ) :
    (∑ i ∈ range N, if H ≤ i then ((i : ℝ)+2)*Real.exp (-c*i) else 0) ≤
      ((2+2/c)/(1-Real.exp (-c/2)))*Real.exp (-(c/2)*H) := by
  let f (i : ℕ) := ((i : ℝ)+2)*Real.exp (-c*i)
  let q := Real.exp (-(c/2))
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hc])
  have hqp : 0 ≤ q := (Real.exp_pos _).le
  have hC : 0 ≤ 2+2/c := by positivity
  have h (i : ℕ) : f i ≤ (2+2/c)*Real.exp (-(c/2)*i) := by
    have h₁ : (i : ℝ) ≤ (2/c)*Real.exp ((c/2)*i) := by
      have h := Real.add_one_le_exp ((c/2)*i)
      have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2/c by positivity)
      rw [show (2/c)*((c/2)*(i : ℝ)+1)=i+2/c by field_simp [hc.ne'] <;> ring] at hh
      linarith only [hh,show 0 ≤ 2/c by positivity]
    have h₂ : (2 : ℝ) ≤ 2*Real.exp ((c/2)*i) := by
      have h := Real.one_le_exp (show 0 ≤ (c/2)*(i : ℝ) by positivity)
      linarith only [h]
    have h₃ : (i : ℝ)+2 ≤ (2+2/c)*Real.exp ((c/2)*i) := by
      linarith only [h₁,h₂,show (2+2/c)*Real.exp ((c/2)*(i : ℝ))
        = 2*Real.exp ((c/2)*i)+(2/c)*Real.exp ((c/2)*i) by ring]
    unfold f
    refine (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hG : (∑ j ∈ range N, q^j) ≤ 1/(1-q) := by
    simpa using (geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hqp hq)
  refine (sum_truncated_tail (f := f) (fun i => by dsimp [f]; positivity) H N).trans ?_
  calc
    _ ≤ ∑ i ∈ range N, (2+2/c)*Real.exp (-(c/2)*(H+i : ℕ)) :=
      sum_le_sum fun i _ => h (H+i)
    _ = ((2+2/c)*Real.exp (-(c/2)*H))*(∑ j ∈ range N, q^j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      push_cast
      rw [mul_add,Real.exp_add]
      unfold q
      rw [← Real.exp_nat_mul]
      ring_nf
    _ ≤ _ := (mul_le_mul_of_nonneg_left hG (by positivity)).trans_eq (by unfold q; ring)

end Window.Recover
