module

public import Myers.Initial

@[expose] public section

/-! A uniform grid simultaneously samples all diagonals. At stage m,
take floor((m+1)i/N) and its complement in m. Both coordinates increase
weakly and every point of each diagonal occurs equally often. -/
namespace Myers.Three
open Finset

def cut (N i m : ℕ) := (m+1)*i/N

theorem cuts {N i : ℕ} (hi : i < N) (m : ℕ) :
    cut N i m ≤ m ∧ cut N i m ≤ cut N i (m+1) ∧
    cut N i (m+1) ≤ cut N i m + 1 := by
  have hN : 0 < N := by omega
  unfold cut
  refine ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hN).mpr (by nlinarith)), ?_, ?_⟩
  · exact Nat.div_le_div_right (by nlinarith)
  · rw [Nat.succ_mul]
    have he : ((m+1)*i+i)/N ≤ ((m+1)*i+N)/N := Nat.div_le_div_right (Nat.add_le_add_left hi.le ((m+1)*i))
    rwa [Nat.add_div_right _ hN] at he

theorem cut_mono {N i m l : ℕ} (hi : i < N) (h : m ≤ l) :
    cut N i m ≤ cut N i l ∧ m-cut N i m ≤ l-cut N i l := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ l _ ih => have := cuts hi l; omega

theorem block_sum (d m : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (m*d), f i = ∑ j ∈ range m, ∑ k ∈ range d, f (j*d+k) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem cut_sum {N m : ℕ} (hn : 0 < N) (hd : m+1 ∣ N) (f : ℕ → ℤ) :
    (m+1:ℤ) * ∑ i ∈ range N, f (cut N i m) = N * ∑ j ∈ range (m+1), f j := by
  obtain ⟨d,rfl⟩ := hd
  rw [block_sum]
  have h (j : ℕ) : ∑ k ∈ range d, f (cut ((m+1)*d) (j*d+k) m) = (d:ℤ)*f j := by
    rw [← nsmul_eq_mul, ← card_range d, ← sum_const, card_range]
    refine sum_congr rfl fun k hk => congrArg f ?_
    have := mem_range.mp hk
    apply Nat.div_eq_of_lt_le
    · nlinarith
    · nlinarith [Nat.mul_lt_mul_of_pos_left this (Nat.succ_pos m)]
  simp only [h, ← mul_sum]; push_cast; ring
end Myers.Three
