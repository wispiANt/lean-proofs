module

public import OddHulls.B.Fam

/-! Target `block`: the lower bound `lowerBlock`. The numbers of pairs are rounded with `k` equally spaced phases. For every
phase the base is `(k, k-1)` or `(k, k)`, so no search for the best base is needed. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real Finset
open Chains (ang rad)

variable {k : ℕ}

/-! ### Constants -/

theorem block_const (hk : 5 ≤ k) : k * tan (ang k / 2) ≤ cell2 k ∧ 1 / co k ≤ stepC k ∧ 2 * co k ≤ xi k - sin (ang k) + 2 * stepC k ∧
    1 ≤ 2 * rad k ∧ 1 ≤ 2 * rad k * co k ^ 2 := by
  obtain ⟨hS, hC, hc, hs, hs3, h2⟩ := trig_pos hk
  have F := Chains.ang_facts hk
  have hr : 0 < rad k := F.2.2.2.2.2.2.2.1
  have h1 : 2 * rad k * cos (ang k) = 1 := F.2.2.2.2.2.2.2.2
  have e2 : sin (ang k) = 2 * si k * co k := F.2.2.2.2.2.2.1
  have e3 : cos (ang k) = 1 - 2 * si k ^ 2 := F.2.2.2.2.2.1
  have hs2 : si k ^ 2 ≤ 1 / 9 := by nlinarith
  have hC1 : cos (ang k) ≤ 1 := cos_le_one _
  have r1 : 1 ≤ 2 * rad k := by nlinarith
  have c1 : co k ≤ 1 := cos_le_one _
  have r2 : rad k ≤ 9 / 14 := by nlinarith
  refine ⟨?_, ?_, ?_, r1, by nlinarith⟩
  · have : tan (ang k / 2) = si k / co k := tan_eq_sin_div_cos _
    rw [cell2, tan_ang hk, this, e2, show (k : ℝ) / 2 * (2 * rad k * (2 * si k * co k)) = k * (2 * rad k * si k * co k) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    rw [div_le_iff₀ hc]
    have : 1 ≤ 2 * rad k * co k ^ 2 := by nlinarith
    nlinarith
  · -- `2rc - 1/c = 2 r s²/c` and `δ = 4 r² s³ c`
    have lo : 2 * rad k * co k - rad k ^ 2 * sin (ang k) * (1 - cos (ang k)) ≤ stepC k := by
      have : 0 ≤ rad k ^ 2 * sin (ang k) * (1 - cos (ang k)) := by have : 0 ≤ 1 - cos (ang k) := by linarith
                                                                   positivity
      rw [stepC]; split_ifs <;> linarith
    refine le_trans ?_ lo
    rw [div_le_iff₀ hc, e2, show 1 - cos (ang k) = 2 * si k ^ 2 by rw [e3]; ring]
    have k1 : 2 * rad k * co k * co k = 1 + 2 * rad k * si k ^ 2 := by linear_combination rad k * h2 + h1 - rad k * e3
    have k2 : rad k * si k * co k ^ 2 ≤ 1 / 2 := by
      have : rad k * si k ≤ 9 / 14 * (1 / 3) := mul_le_mul r2 hs3.le hs.le (by norm_num)
      nlinarith [mul_pos hr hs, sq_nonneg (co k)]
    have k3 : 0 ≤ 2 * rad k * si k ^ 2 * (1 - 2 * (rad k * si k * co k ^ 2)) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  · rw [stepC, xi]
    split_ifs with h
    · nlinarith
    · have : 2 * si k / cos (ang k) = 4 * rad k * si k := by
        rw [div_eq_mul_one_div, inv_cos hk]; ring
      rw [this, e2]
      have : 2 * co k = 4 * rad k * co k * (1 - 2 * si k ^ 2) := by rw [← e3]; linear_combination -2 * co k * h1
      nlinarith

/-! ### Rounded numbers of pairs -/

def part (k P i j : ℕ) : ℕ := (i + (j + 1) * P) / k - (i + j * P) / k

/-- Rounding error of the partial sums. -/
def err (k P i : ℕ) (a : ℤ) : ℝ := (((k : ℝ) - 1) / 2 - ((a * P + i) % k : ℤ)) / k

theorem part_floor (k P i j : ℕ) : (part k P i j : ℝ) =
    ((((((j + 1) * P : ℕ) : ℤ) + i) / k : ℤ) : ℝ) - (((((j * P : ℕ) : ℤ) + i) / k : ℤ) : ℝ) := by
  rw [part, Nat.cast_sub (Nat.div_le_div_right (by gcongr; omega)), add_comm i, add_comm i]
  norm_cast

theorem part_err (hk : 0 < k) (P i j : ℕ) : (part k P i j : ℝ) = P / k + (err k P i (j + 1) - err k P i j) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have h (u : ℤ) : ((u / k : ℤ) : ℝ) = (u - (u % k : ℤ)) / k := by
    rw [eq_div_iff hk0, eq_sub_iff_add_eq]; have := Int.mul_ediv_add_emod u k; exact_mod_cast (by linarith : u / k * k + u % k = u)
  rw [part_floor, h, h, err, err]; push_cast; field_simp; ring

theorem err_periodic (k P i : ℕ) (u : ℤ) : err k P i (u + k) = err k P i u := by
  rw [err, err, show (u + k) * P + i = u * P + i + k * P by ring, Int.add_mul_emod_self_left]

theorem sum_part (hk : 0 < k) (P i : ℕ) : ∑ j ∈ range k, (part k P i j : ℝ) = P := by
  have := sum_shift (err k P i) k 0
  rw [err_periodic] at this
  simp only [zero_add, add_comm (1 : ℤ)] at this
  rw [sum_congr rfl fun j _ => part_err hk P i j, sum_add_distrib, sum_sub_distrib, this]
  simp; field_simp

theorem mean_part (hk : 0 < k) (P j : ℕ) : ∑ i ∈ range k, (part k P i j : ℝ) = P := by
  rw [sum_congr rfl fun i _ => part_floor k P i j, sum_sub_distrib, sum_floor hk, sum_floor hk]; push_cast; ring

theorem mean_err (hk : 0 < k) (P : ℕ) (a : ℤ) : ∑ i ∈ range k, err k P i a ^ 2 ≤ k / 12 := by
  have h := sum_periodic (G := fun u => ((((k : ℝ) - 1) / 2 - (u % k : ℤ)) / k) ^ 2) (N := k)
    (fun u => by simp only [Int.add_emod_right]) (a * P)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [err]; rw [h]
  have e (n : ℕ) (c : ℝ) : ∑ i ∈ range n, (c - i) ^ 2 = n * c ^ 2 - c * n * (n - 1) + n * (n - 1) * (2 * n - 1) / 6 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [sum_congr rfl fun (i : ℕ) hi => show ((((k : ℝ) - 1) / 2 - ((i : ℤ) % k : ℤ)) / k) ^ 2 = (((k : ℝ) - 1) / 2 - i) ^ 2 / k ^ 2 by
    rw [Int.emod_eq_of_lt (by omega) (by have := mem_range.mp hi; omega), div_pow, Int.cast_natCast], ← sum_div, e,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (k : ℝ)]

/-! ### The mean of the quadratic part -/

theorem circ_const (hk : 5 ≤ k) (p : ℝ) (x : ℤ → ℝ) : circ k (fun a => p + x a) (fun a => p + x a) =
    p ^ 2 * k * (co k / si k) + 2 * p * (co k / si k) * ∑ a ∈ range k, x a + circ k x x := by
  have col (b : ℤ) : ∑ a ∈ range k, cyc k (a - b) = co k / si k := by
    rw [← row_sum hk b]; exact sum_congr rfl fun a _ => by rw [← cyc_neg]; congr 1; ring
  have : circ k (fun a => p + x a) (fun a => p + x a) = ∑ a ∈ range k, (p + x a) * p * ∑ b ∈ range k, cyc k (a - b) +
      p * ∑ b ∈ range k, x b * ∑ a ∈ range k, cyc k (a - b) + circ k x x := by
    simp only [circ, mul_sum]; rw [sum_comm (f := fun b a : ℕ => p * (x b * cyc k (a - b))), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun b _ => by ring
  simp only [this, row_sum hk, col, ← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring

theorem circ_part (hk : 5 ≤ k) (P i : ℕ) : ∑ a ∈ range k, ∑ b ∈ range k, (part k P i a : ℝ) * (part k P i b * cyc k (a - b)) ≥
    P ^ 2 * (co k / si k) / k - 8 * co k ^ 2 * sin (ang k) / (1 + 2 * cos (ang k)) * ∑ a ∈ range k, err k P i a ^ 2 := by
  have hk0 : 0 < k := by omega
  have h := circ_bound hk (err_periodic k P i)
  have h0 : ∑ a ∈ range k, (err k P i (a + 1) - err k P i a) = 0 := by
    have := sum_shift (err k P i) k 0
    rw [err_periodic] at this
    simp only [zero_add, add_comm (1 : ℤ)] at this
    rw [sum_sub_distrib, this]; ring
  have e := circ_const hk (P / k) fun a => err k P i (a + 1) - err k P i a
  rw [h0] at e
  have e' : ∑ a ∈ range k, ∑ b ∈ range k, (part k P i a : ℝ) * (part k P i b * cyc k (a - b)) =
      circ k (fun a => P / k + (err k P i (a + 1) - err k P i a)) (fun a => P / k + (err k P i (a + 1) - err k P i a)) :=
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [part_err hk0, part_err hk0]
  rw [e', e]
  have : ((P : ℝ) / k) ^ 2 * k * (co k / si k) = P ^ 2 * (co k / si k) / k := by
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
  linarith

/-- One phase is at least as good as the mean. -/
theorem exists_part (hk : 5 ≤ k) (P : ℕ) (A : ℝ) (w : ℕ → ℝ) : ∃ i, A + P / k * ∑ j ∈ range k, w j + 4 * co k ^ 2 * alpha k * P ^ 2 -
    (if P = 0 then 0 else 4 * co k ^ 4 * k * sin (ang k) / (3 * (1 + 2 * cos (ang k)))) ≤ A + ∑ j ∈ range k, part k P i j * w j +
      2 * co k ^ 2 * ∑ a ∈ range k, ∑ b ∈ range k, (part k P i a : ℝ) * (part k P i b * cyc k (a - b)) := by
  obtain ⟨hS, hC, hc, hs, -, -⟩ := trig_pos hk
  have hk0 : 0 < k := by omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  set Y : ℝ := A + P / k * ∑ j ∈ range k, w j + 4 * co k ^ 2 * alpha k * P ^ 2 -
    (if P = 0 then 0 else 4 * co k ^ 4 * k * sin (ang k) / (3 * (1 + 2 * cos (ang k)))) with hY
  obtain ⟨i, -, h⟩ := exists_le_of_sum_le (s := range k) (f := fun _ => Y) (g := fun i => A + ∑ j ∈ range k, part k P i j * w j +
      2 * co k ^ 2 * ∑ a ∈ range k, ∑ b ∈ range k, (part k P i a : ℝ) * (part k P i b * cyc k (a - b))) ⟨0, mem_range.mpr hk0⟩ (by
    have m1 : ∑ j ∈ range k, ∑ i ∈ range k, (part k P i j : ℝ) * w j = P * ∑ j ∈ range k, w j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [← sum_mul, mean_part hk0]
    rw [sum_add_distrib, sum_add_distrib, sum_comm (f := fun (i j : ℕ) => (part k P i j : ℝ) * w j), m1, ← mul_sum, sum_const, sum_const,
      card_range, nsmul_eq_mul, nsmul_eq_mul]
    have q : k * (4 * co k ^ 2 * alpha k * P ^ 2) - k * (if P = 0 then 0 else 4 * co k ^ 4 * k * sin (ang k) / (3 * (1 + 2 * cos (ang k)))) ≤
        2 * co k ^ 2 * ∑ i ∈ range k, ∑ a ∈ range k, ∑ b ∈ range k, (part k P i a : ℝ) * (part k P i b * cyc k (a - b)) := by
      split_ifs with h0
      · subst h0; simp only [CharP.cast_eq_zero]
        have : 0 ≤ ∑ i ∈ range k, ∑ a ∈ range k, ∑ b ∈ range k, (part k 0 i a : ℝ) * (part k 0 i b * cyc k (a - b)) :=
          sum_nonneg fun i _ => sum_nonneg fun a _ => sum_nonneg fun b _ => by have := abs_nonneg (sin (((a - b : ℤ) : ℝ) * ang k))
                                                                               rw [cyc]; positivity
        nlinarith [sq_nonneg (co k)]
      · have l1 := sum_le_sum fun i (_ : i ∈ range k) => circ_part hk P i
        rw [sum_sub_distrib, ← mul_sum, sum_comm (f := fun (i a : ℕ) => err k P i a ^ 2)] at l1
        have l2 := sum_le_sum fun a (_ : a ∈ range k) => mean_err hk0 P a
        simp only [sum_const, card_range, nsmul_eq_mul] at l1 l2
        have p1 : 0 < 1 + 2 * cos (ang k) := by linarith
        have l3 := mul_le_mul_of_nonneg_left l2 (by positivity : 0 ≤ 8 * co k ^ 2 * sin (ang k) / (1 + 2 * cos (ang k)))
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ((sub_le_sub_left l3 _).trans l1) (by positivity : 0 ≤ 2 * co k ^ 2))
        rw [alpha]; field_simp; ring
    rw [hY]
    have : (k : ℝ) * (P / k * ∑ j ∈ range k, w j) = P * ∑ j ∈ range k, w j := by field_simp
    linarith)
  exact ⟨i, h⟩

/-! ### The two families of words -/

theorem sin_flip (hk : 5 ≤ k) (x : ℝ) : sin ((k - x) * ang k) = sin (x * ang k) := by
  rw [sub_mul, Chains.k_ang hk, sin_pi_sub]

theorem sum_cyc' (hk : 5 ≤ k) : ∑ j ∈ range k, cyc k (j + 1) = co k / si k := by
  rw [← cyc_sum hk, ← sum_periodic (cyc_periodic hk) 1]; exact sum_congr rfl fun j _ => by rw [add_comm]

theorem sin_nat (hk : 5 ≤ k) {j : ℕ} (hj : j < k) : sin (j * ang k) = cyc k j ∧ sin ((j + 1) * ang k) = cyc k (j + 1) := by
  rw [cyc_eq hk (by omega) (by omega), cyc_eq hk (by omega) (by omega)]; push_cast; exact ⟨rfl, rfl⟩

theorem value_one (hk : 5 ≤ k) (q : ℕ → ℕ) {P : ℕ} (hP : ∑ j ∈ range k, q j = P) : stairValue k (fam q k) k (k - 1) =
    cell2 k + (2 * P + k) * stepC k + (k / 2 * (co k / si k) + (2 * (co k / si k) - sin (ang k)) * P) + P * xi k +
      2 * rad k * (co k / si k) + rad k ^ 2 * sin (ang k) * (1 - cos (ang k)) +
      ∑ j ∈ range k, q j * (4 * rad k * co k ^ 2 * cyc k (j + 1)) +
      2 * co k ^ 2 * ∑ a ∈ range k, ∑ b ∈ range k, (q a : ℝ) * (q b * cyc k (a - b)) := by
  have hP' : ∑ j ∈ range k, (q j : ℝ) = P := by exact_mod_cast hP
  have hc := (trig_pos hk).2.2.2.2.2
  have base : ssum (fun x => sin ((((k : ℤ) : ℝ) - x) * ang k)) (fam q k) 0 + ssum (fun x => sin ((((k - 1 : ℤ) : ℝ) - x) * ang k)) (fam q k) 0 =
      2 * (co k / si k) + ∑ j ∈ range k, q j * (4 * co k ^ 2 * cyc k (j + 1)) := by
    rw [ssum_fam, ssum_fam, ← sum_add_distrib, two_mul]
    conv_rhs => rw [← sum_cyc' hk]
    nth_rw 1 [sum_cyc' hk]
    rw [← cyc_sum hk, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h1, h2⟩ := sin_nat hk (mem_range.mp hj)
    push_cast
    rw [show ((k : ℝ) - 1 - (0 + j)) = k - (j + 1) by ring, show ((k : ℝ) - 1 - (0 + j + 1)) = k - (j + 1 + 1) by ring, zero_add,
      sin_flip hk, sin_flip hk, sin_flip hk, h1, h2, ← h1, ← h2, show ((j : ℝ) + 1 + 1) * ang k = (j + 1) * ang k + ang k by ring,
      show (j : ℝ) * ang k = (j + 1) * ang k - ang k by ring, sin_add, sin_sub]
    linear_combination -2 * (q j : ℝ) * sin ((j + 1) * ang k) * hc
  rw [stairValue, spairs_fam, spairs_k hk, base, sum_fam, hP, hP', show (fam q k).length = k by simp [fam], mul_add (rad k), mul_sum (a := rad k)]
  push_cast
  rw [show ((k : ℝ) - (k - 1)) * ang k = ang k by ring, sin_two_mul,
    sum_congr rfl fun (j : ℕ) _ => show rad k * (q j * (4 * co k ^ 2 * cyc k (j + 1))) = q j * (4 * rad k * co k ^ 2 * cyc k (j + 1)) by ring]
  ring

theorem value_two (hk : 5 ≤ k) (q : ℕ → ℕ) {P : ℕ} (hP : ∑ j ∈ range k, q j = P) (h0 : q k = 0) : stairValue k (fam q (k + 1)) k k =
    cell2 k + (2 * P + k + 1) * stepC k + (k / 2 * (co k / si k) + (2 * (co k / si k) - sin (ang k)) * P) + P * xi k +
      (1 + 2 * rad k) * (co k / si k) + ∑ j ∈ range k, q j * ((1 + 2 * rad k) * (cyc k j + cyc k (j + 1))) +
      2 * co k ^ 2 * ∑ a ∈ range k, ∑ b ∈ range k, (q a : ℝ) * (q b * cyc k (a - b)) := by
  have hP' : ∑ j ∈ range k, (q j : ℝ) = P := by exact_mod_cast hP
  have base : ssum (fun x => sin ((((k : ℤ) : ℝ) - x) * ang k)) (fam q (k + 1)) 0 =
      co k / si k + ∑ j ∈ range k, q j * (cyc k j + cyc k (j + 1)) := by
    rw [ssum_fam, sum_range_succ, h0, ← cyc_sum hk, ← sum_add_distrib]; push_cast
    rw [zero_add, sub_self, zero_mul, sin_zero, zero_mul, add_zero, add_zero]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h1, h2⟩ := sin_nat hk (mem_range.mp hj)
    rw [zero_add, sin_flip hk, sin_flip hk, h1, h2, add_comm (cyc k (j + 1))]
  have last : ∑ i ∈ range k, cross k q i k = co k / si k + ∑ j ∈ range k, q j * (cyc k j + cyc k (j + 1)) := by
    rw [← cyc_sum hk, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h1, h2⟩ := sin_nat hk (mem_range.mp hj)
    rw [cross, h0, sub_sub, sin_flip hk, sin_flip hk, h1, h2]; push_cast; ring
  rw [stairValue, spairs_fam, sum_range_succ, spairs_k hk, last, base, sum_fam, sum_range_succ, hP, hP', h0, show (fam q (k + 1)).length = k + 1 by simp [fam],
    sum_congr rfl fun (j : ℕ) _ => show (q j : ℝ) * ((1 + 2 * rad k) * (cyc k j + cyc k (j + 1))) = (1 + 2 * rad k) * (q j * (cyc k j + cyc k (j + 1))) by ring,
    ← mul_sum]
  push_cast; simp only [sub_self, zero_mul, sin_zero, zero_div, mul_zero, add_zero]
  ring

theorem block : Target.block := by
  intro k P hk ho
  have hk5 : 5 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  obtain ⟨hS, hC, hc, hs, -, -⟩ := trig_pos hk5
  obtain ⟨c1, c2, c3, c4, c5⟩ := block_const hk5
  have hG : 0 < co k / si k := by positivity
  have hP (i : ℕ) : ∑ j ∈ range k, part k P i j = P := by exact_mod_cast sum_part hk0 P i
  have hk2 : (k : ℤ) % 2 = 1 := by obtain ⟨z, rfl⟩ := ho; omega
  have hn (q : ℕ → ℕ) (n : ℕ) : (fam q n).length = n := by simp [fam]
  have m1 := mul_le_mul_of_nonneg_left c2 (by positivity : (0 : ℝ) ≤ k)
  have m2 := mul_le_mul_of_nonneg_left c3 (by positivity : (0 : ℝ) ≤ P)
  have m3 := mul_le_mul_of_nonneg_right c4 hG.le
  have gP : 0 ≤ P / k * (co k / si k) := by positivity
  constructor
  · obtain ⟨i, hi⟩ := exists_part hk5 P (cell2 k + (2 * P + k) * stepC k + (k / 2 * (co k / si k) + (2 * (co k / si k) - sin (ang k)) * P) + P * xi k +
      2 * rad k * (co k / si k) + rad k ^ 2 * sin (ang k) * (1 - cos (ang k))) fun j => 4 * rad k * co k ^ 2 * cyc k (j + 1)
    rw [← value_one hk5 _ (hP i), ← mul_sum, sum_cyc' hk5] at hi
    obtain ⟨h, L, hL, hv⟩ := stair_reaches hk5 ho (fam (part k P i) k) (by rw [← List.length_pos_iff, hn]; exact hk0) (a := k) (b := k - 1)
      hk2 (by rw [hn]; simp) (by simp) (by omega) (by rw [hn]; omega)
    rw [sum_fam, hP, hn, add_comm] at hL
    refine ⟨h, L, hL, le_trans ?_ (hi.trans hv)⟩
    have d0 : 0 ≤ rad k ^ 2 * sin (ang k) * (1 - cos (ang k)) := mul_nonneg (by positivity) (by linarith [cos_le_one (ang k)])
    have m4 := mul_le_mul_of_nonneg_left c5 gP
    rw [lowerBlock, show (k / 2 + ((1 : ℕ) : ℝ)) * co k / si k = (k / 2 + 1) * (co k / si k) by push_cast; ring,
      show 2 * co k * P / si k = 2 * (co k / si k) * P by ring, show 2 * ((1 : ℕ) : ℝ) * co k * P / (k * si k) = 2 * (P / k * (co k / si k)) by push_cast; field_simp,
      show ((k : ℝ) + ((1 : ℕ) : ℝ) - 1) / co k = k * (1 / co k) by push_cast; ring]
    linarith
  · obtain ⟨i, hi⟩ := exists_part hk5 P (cell2 k + (2 * P + k + 1) * stepC k + (k / 2 * (co k / si k) + (2 * (co k / si k) - sin (ang k)) * P) + P * xi k +
      (1 + 2 * rad k) * (co k / si k)) fun j => (1 + 2 * rad k) * (cyc k j + cyc k (j + 1))
    set q : ℕ → ℕ := fun j => if j < k then part k P i j else 0
    have qe : ∀ j ∈ range k, q j = part k P i j := fun j hj => ite_eq_left (mem_range.mp hj)
    have q0 : q k = 0 := ite_eq_right (lt_irrefl k)
    have hq : ∑ j ∈ range k, q j = P := by rw [sum_congr rfl qe, hP]
    have v := value_two hk5 q hq q0
    rw [sum_congr rfl fun j hj => by rw [qe j hj], sum_congr rfl fun a ha => sum_congr rfl fun b hb => by rw [qe a ha, qe b hb]] at v
    rw [← v, ← mul_sum, sum_add_distrib, sum_cyc' hk5, cyc_sum hk5] at hi
    obtain ⟨h, L, hL, hv⟩ := stair_reaches hk5 ho (fam q (k + 1)) (by rw [← List.length_pos_iff, hn]; omega) (a := k) (b := k)
      hk2 (by rw [hn]; simp) (by simp) (by omega) (by rw [hn]; omega)
    rw [sum_fam, sum_range_succ, hq, q0, hn, add_comm] at hL
    refine ⟨h, L, hL, le_trans ?_ (hi.trans hv)⟩
    have m4 := mul_le_mul_of_nonneg_left c4 gP
    rw [lowerBlock, show (k / 2 + ((2 : ℕ) : ℝ)) * co k / si k = (k / 2 + 2) * (co k / si k) by push_cast; ring,
      show 2 * co k * P / si k = 2 * (co k / si k) * P by ring, show 2 * ((2 : ℕ) : ℝ) * co k * P / (k * si k) = 4 * (P / k * (co k / si k)) by push_cast; field_simp; ring,
      show ((k : ℝ) + ((2 : ℕ) : ℝ) - 1) / co k = (k + 1) * (1 / co k) by push_cast; ring]
    linarith

end OddHulls.B
