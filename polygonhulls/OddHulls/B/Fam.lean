module

public import OddHulls.B.Circulant

/-! Value of the stairs with letters `0..k-1` and `0..k` and numbers `q 0, q 1, …`, written with the cyclic matrix
of `Circulant.lean`, and the constants of `lowerBlock`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real Finset
open Chains (ang rad)

variable {k : ℕ}

def fam (q : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map q

theorem fam_succ (q : ℕ → ℕ) (n : ℕ) : fam q (n + 1) = q 0 :: fam (fun i => q (i + 1)) n := by
  simp [fam, List.range_succ_eq_map, List.map_map, Function.comp_def]

theorem ssum_fam (f : ℤ → ℝ) (q : ℕ → ℕ) (n : ℕ) (j : ℤ) : ssum f (fam q n) j =
    ∑ i ∈ range n, (f (j + i) + q i * (f (j + i + 1) + f (j + i))) := by
  induction n generalizing q j with
  | zero => rfl
  | succ n ih =>
    rw [fam_succ, ssum, ih, sum_range_succ', Nat.cast_zero, add_zero, add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by push_cast; rw [show j + 1 + (i : ℤ) = j + (i + 1) by ring]

theorem sum_fam (q : ℕ → ℕ) (n : ℕ) : (fam q n).sum = ∑ i ∈ range n, q i := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => rw [fam_succ, List.sum_cons, ih, sum_range_succ', add_comm]

/-- All sines between position `i` and a later position `l` of a stair. -/
def cross (k : ℕ) (q : ℕ → ℕ) (i l : ℕ) : ℝ := sin ((l - i) * ang k) + q l * (sin ((l + 1 - i) * ang k) + sin ((l - i) * ang k)) +
  q i * (sin ((l - i) * ang k) + sin ((l - i - 1) * ang k)) +
  q i * q l * (2 * sin ((l - i) * ang k) + sin ((l + 1 - i) * ang k) + sin ((l - i - 1) * ang k))

theorem spairs_fam (q : ℕ → ℕ) (n : ℕ) (j : ℤ) : spairs k (fam q n) j = ∑ l ∈ range n, ∑ i ∈ range l, cross k q i l := by
  induction n generalizing q j with
  | zero => rfl
  | succ n ih =>
    rw [fam_succ, spairs, ih, ssum_fam, ssum_fam, sum_range_succ', sum_range_zero, add_zero, mul_sum, mul_sum,
      ← sum_add_distrib, add_comm]
    conv_rhs => rw [sum_congr rfl fun l _ => sum_range_succ' _ l, sum_add_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_) (sum_congr rfl fun l _ => ?_)
    · simp only [cross]; push_cast; simp only [add_sub_add_right_eq_sub, show (l : ℝ) + 1 + 1 - (i + 1) = l + 1 - i by ring]
    · simp only [cross]; push_cast
      rw [show (j : ℝ) + 1 + l - j = l + 1 - 0 by ring, show (j : ℝ) + 1 + l + 1 - j = l + 1 + 1 - 0 by ring,
        show (j : ℝ) + 1 + l - (j + 1) = l + 1 - 0 - 1 by ring, show (j : ℝ) + 1 + l + 1 - (j + 1) = l + 1 - 0 by ring]
      ring

theorem sum_tri (W : ℕ → ℕ → ℝ) (n : ℕ) : ∑ l ∈ range n, ∑ i ∈ range l, (W l i + W i l) =
    ∑ a ∈ range n, ∑ b ∈ range n, W a b - ∑ a ∈ range n, W a a := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sum_range_succ, sum_add_distrib] at *; linarith

theorem sin_cyc (hk : 5 ≤ k) {n : ℤ} (h0 : 0 ≤ n) (h1 : n ≤ k) : sin (n * ang k) = cyc k n := (cyc_eq hk h0 h1).symm

theorem cross_cyc (hk : 5 ≤ k) (q : ℕ → ℕ) {i l : ℕ} (hi : i < l) (hl : l < k) : cross k q i l =
    cyc k (l - i) + q l * (cyc k (l - i) + cyc k (l + 1 - i)) + q i * (cyc k (i - l) + cyc k (i + 1 - l)) +
      4 * co k ^ 2 * (q i * q l * cyc k (l - i)) := by
  have hc := (trig_pos hk).2.2.2.2.2
  rw [← cyc_neg (i - l), ← cyc_neg (i + 1 - l), show -((i : ℤ) - l) = l - i by ring, show -((i : ℤ) + 1 - l) = l - i - 1 by ring,
    cyc_eq hk (by omega) (by omega), cyc_eq hk (by omega) (by omega), cyc_eq hk (by omega) (by omega), cross]
  push_cast
  rw [show ((l : ℝ) + 1 - i) * ang k = (l - i) * ang k + ang k by ring, show ((l : ℝ) - i - 1) * ang k = (l - i) * ang k - ang k by ring,
    sin_add, sin_sub]
  linear_combination -2 * (q i : ℝ) * q l * sin ((l - i) * ang k) * hc

theorem cyc_zero : cyc k 0 = 0 := by simp [cyc]

theorem spairs_k (hk : 5 ≤ k) (q : ℕ → ℕ) : ∑ l ∈ range k, ∑ i ∈ range l, cross k q i l =
    k / 2 * (co k / si k) + (2 * (co k / si k) - sin (ang k)) * ∑ i ∈ range k, (q i : ℝ) +
      2 * co k ^ 2 * ∑ a ∈ range k, ∑ b ∈ range k, (q a : ℝ) * (q b * cyc k (a - b)) := by
  set W : ℕ → ℕ → ℝ := fun a b => cyc k (a - b) / 2 + q a * (cyc k (a - b) + cyc k (a + 1 - b)) +
    2 * co k ^ 2 * (q a * (q b * cyc k (a - b))) with hW
  have h1 : ∑ l ∈ range k, ∑ i ∈ range l, cross k q i l = ∑ l ∈ range k, ∑ i ∈ range l, (W l i + W i l) := by
    refine sum_congr rfl fun l hl => sum_congr rfl fun i hi => ?_
    rw [cross_cyc hk q (mem_range.mp hi) (mem_range.mp hl), hW]
    simp only [show cyc k ((i : ℤ) - l) = cyc k (l - i) by rw [← cyc_neg]; congr 1; ring]; ring
  rw [h1, sum_tri]
  have row (a : ℕ) : ∑ b ∈ range k, W a b = (co k / si k) / 2 + q a * (2 * (co k / si k)) +
      2 * co k ^ 2 * ∑ b ∈ range k, (q a : ℝ) * (q b * cyc k (a - b)) := by
    simp only [hW, sum_add_distrib, ← mul_sum, ← sum_div, row_sum hk]
    ring
  have diag (a : ℕ) : W a a = q a * sin (ang k) := by
    simp only [hW, sub_self, cyc_zero, add_sub_cancel_left]; rw [cyc_eq hk (by norm_num) (by omega)]; simp
  rw [sum_congr rfl fun a _ => row a, sum_congr rfl fun a _ => diag a, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum]
  simp; ring

end OddHulls.B
