module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

/-! Sums over one period, means of rounded numbers, and the discrete Wirtinger inequality
`∑ y (a+1) y a ≤ cos (2π/k) ∑ y a ²` for cyclic sequences of sum 0 (by a finite Fourier sum). -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real Finset

/-! ### Shifts -/

theorem sum_shift (G : ℤ → ℝ) (N : ℕ) (u : ℤ) :
    ∑ w ∈ range N, G (u + 1 + w) = ∑ w ∈ range N, G (u + w) + G (u + N) - G u := by
  have h1 := sum_range_succ (fun w : ℕ => G (u + w)) N
  have h2 := sum_range_succ' (fun w : ℕ => G (u + w)) N
  have h3 : ∑ w ∈ range N, G (u + 1 + w) = ∑ w ∈ range N, G (u + (w + 1 : ℕ)) :=
    sum_congr rfl fun w _ => by push_cast; congr 1; ring
  simp only [Nat.cast_zero, add_zero] at h2
  linarith

theorem sum_periodic {G : ℤ → ℝ} {N : ℕ} (hG : ∀ u, G (u + N) = G u) (u : ℤ) :
    ∑ w ∈ range N, G (u + w) = ∑ w ∈ range N, G w := by
  induction u using Int.induction_on with
  | zero => simp
  | succ u ih => rw [sum_shift, hG, ih]; ring
  | pred u ih => have := sum_shift G N (-u - 1); rw [hG, sub_add_cancel, ih] at this; linarith

theorem sum_reflect {G : ℤ → ℝ} {N : ℕ} (hG : ∀ u, G (u + N) = G u) (u : ℤ) :
    ∑ w ∈ range N, G (u - w) = ∑ w ∈ range N, G w := by
  rw [← sum_periodic hG (u - N + 1), ← sum_range_reflect]
  refine sum_congr rfl fun w hw => congrArg G ?_
  have := mem_range.mp hw
  omega

theorem periodic_mod {G : ℤ → ℝ} {N : ℕ} (hG : ∀ u, G (u + N) = G u) (u q : ℤ) : G (u + N * q) = G u := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih => rw [← ih, ← hG (u + N * q)]; congr 1; ring
  | pred q ih => rw [← ih, ← hG (u + N * (-q - 1))]; congr 1; ring

/-! ### Rounded numbers -/

theorem sum_floor {N : ℕ} (hN : 0 < N) (u : ℤ) : ∑ w ∈ range N, (((u + w) / N : ℤ) : ℝ) = u := by
  have h0 : ∑ w ∈ range N, (((0 + w) / N : ℤ) : ℝ) = 0 := sum_eq_zero fun w hw => by
    rw [zero_add, Int.ediv_eq_zero_of_lt (by omega) (by have := mem_range.mp hw; omega), Int.cast_zero]
  have step (u : ℤ) : (((u + N) / N : ℤ) : ℝ) = ((u / N : ℤ) : ℝ) + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega)]; push_cast; ring
  induction u using Int.induction_on with
  | zero => rw [h0]; simp
  | succ u ih => rw [sum_shift fun u => ((u / N : ℤ) : ℝ), ih, step]; push_cast; ring
  | pred u ih =>
    have := sum_shift (fun u => ((u / N : ℤ) : ℝ)) N (-u - 1)
    rw [step, sub_add_cancel, ih] at this; push_cast at *; linarith

theorem floor_two {N : ℕ} (hN : 0 < N) (u v w : ℤ) :
    (v + w) / N - (u + w) / N = (v - u) / N ∨ (v + w) / N - (u + w) / N = (v - u) / N + 1 := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have e1 := Int.mul_ediv_add_emod (v + w) N; have e2 := Int.mul_ediv_add_emod (u + w) N
  have e3 := Int.mul_ediv_add_emod (v - u) N
  have a1 := Int.emod_nonneg (v + w) hN'.ne'; have a2 := Int.emod_nonneg (u + w) hN'.ne'
  have a3 := Int.emod_nonneg (v - u) hN'.ne'
  have b1 := Int.emod_lt_of_pos (v + w) hN'; have b2 := Int.emod_lt_of_pos (u + w) hN'
  have b3 := Int.emod_lt_of_pos (v - u) hN'
  generalize (v + w) / N = A at *; generalize (u + w) / N = B at *; generalize (v - u) / N = C at *
  have h1 : (N : ℤ) * (A - B - C) < N * 2 := by linarith
  have h2 : (N : ℤ) * (-1) < N * (A - B - C) := by linarith
  have := lt_of_mul_lt_mul_left h1 hN'.le; have := lt_of_mul_lt_mul_left h2 hN'.le
  omega

/-- The mean of a function of a difference of two rounded numbers interpolates the function linearly. -/
theorem sum_two {N : ℕ} (hN : 0 < N) (f : ℤ → ℝ) (u v : ℤ) : ∑ w ∈ range N, f ((v + w) / N - (u + w) / N) =
    N * f ((v - u) / N) + (v - u - N * ((v - u) / N : ℤ)) * (f ((v - u) / N + 1) - f ((v - u) / N)) := by
  have h (w : ℕ) : f ((v + w) / N - (u + w) / N) = f ((v - u) / N) +
      ((((v + w) / N : ℤ) : ℝ) - ((u + w) / N : ℤ) - ((v - u) / N : ℤ)) * (f ((v - u) / N + 1) - f ((v - u) / N)) := by
    have e := floor_two hN u v w
    generalize (v + w) / N = A at *; generalize (u + w) / N = B at *; generalize (v - u) / N = C at *
    rcases e with e | e
    · obtain rfl : A = B + C := by omega
      rw [e]; push_cast; ring
    · obtain rfl : A = B + C + 1 := by omega
      rw [e]; push_cast; ring
  rw [sum_congr rfl fun w _ => h w, sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_sub_distrib, sum_floor hN, sum_floor hN]
  simp

/-! ### Wirtinger -/

theorem sum_cos {k : ℕ} (hk : 0 < k) (d : ℤ) : ∑ m ∈ range k, cos (2 * m * d * (π / k)) = if (k : ℤ) ∣ d then (k : ℝ) else 0 := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    rw [sum_congr rfl fun (m : ℕ) _ => show cos (2 * m * ((k * q : ℤ) : ℝ) * (π / k)) = 1 by
      rw [show 2 * (m : ℝ) * ((k * q : ℤ) : ℝ) * (π / k) = ((m * q : ℤ) : ℝ) * (2 * π) by push_cast; field_simp]
      exact cos_int_mul_two_pi _]
    simp
  · set x : ℝ := d * (π / k)
    have hs : sin x ≠ 0 := fun h0 => h <| by
      obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp h0
      refine ⟨n, ?_⟩
      have : (n : ℝ) * k = d := by
        have : (n : ℝ) * π * k = d * π := by rw [hn]; simp only [x]; field_simp
        exact mul_right_cancel₀ pi_ne_zero (by linarith)
      exact_mod_cast (by linarith : (d : ℝ) = k * n)
    have tel (n : ℕ) : 2 * sin x * ∑ m ∈ range n, cos (2 * m * d * (π / k)) = sin (2 * n * x - x) + sin x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, mul_add, ih, show 2 * ((n + 1 : ℕ) : ℝ) * x - x = 2 * n * x + x by push_cast; ring,
          show 2 * (n : ℝ) * d * (π / k) = 2 * n * x by simp only [x]; ring, sin_sub, sin_add]
        ring
    have e : 2 * (k : ℝ) * x = d * (2 * π) := by simp only [x]; field_simp
    have := tel k
    rw [e, sin_sub, show (d : ℝ) * (2 * π) = ((2 * d : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi,
      show ((2 * d : ℤ) : ℝ) * π = d * (2 * π) by push_cast; ring, cos_int_mul_two_pi] at this
    have h2 : 2 * sin x ≠ 0 := by simpa using hs
    exact (mul_eq_zero.mp (by linarith : 2 * sin x * _ = 0)).resolve_left h2

/-- Picking one term of a periodic sequence. -/
theorem sum_pick {k : ℕ} (hk : 0 < k) {y : ℤ → ℝ} (hy : ∀ u, y (u + k) = y u) (a : ℤ) (c : ℝ) :
    ∑ b ∈ range k, y b * (if (k : ℤ) ∣ a - b then c else 0) = c * y a := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have h0 := Int.emod_nonneg a hk'.ne'; have h1 := Int.emod_lt_of_pos a hk'; have h2 := Int.mul_ediv_add_emod a k
  rw [sum_eq_single_of_mem (a % k).toNat (mem_range.mpr (by omega))]
  · rw [Int.toNat_of_nonneg h0, ite_eq_left ⟨a / k, by linarith⟩, ← periodic_mod hy (a % k) (a / k),
      show a % k + k * (a / k) = a by linarith, mul_comm]
  · intro b hb hne
    rw [ite_eq_right, mul_zero]
    rintro ⟨q, hq⟩
    have := mem_range.mp hb
    apply hne
    have : a % k = b := by rw [show a = b + k * q by linarith, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem wirtinger {k : ℕ} (hk : 0 < k) {y : ℤ → ℝ} (hy : ∀ u, y (u + k) = y u) (h0 : ∑ a ∈ range k, y a = 0) :
    ∑ a ∈ range k, y a * y (a + 1) ≤ cos (2 * (π / k)) * ∑ a ∈ range k, y a ^ 2 := by
  set t : ℝ := π / k with ht
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkt : k * t = π := by rw [ht]; field_simp
  have ht0 : 0 < t := by positivity
  -- `∑_m |ŷ m|² (cos 2t - cos 2mt)`, written as a triple sum
  have key : 0 ≤ ∑ m ∈ range k, ((∑ a ∈ range k, y a * cos (2 * m * a * t)) ^ 2 +
      (∑ a ∈ range k, y a * sin (2 * m * a * t)) ^ 2) * (cos (2 * t) - cos (2 * m * t)) := by
    refine sum_nonneg fun m hm => ?_
    have hm := mem_range.mp hm
    rcases Nat.eq_zero_or_pos m with rfl | h1
    · simp [h0]
    · refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
      have m2 : (m : ℝ) + 1 ≤ k := by exact_mod_cast hm
      rcases le_total (2 * m * t) π with h | h
      · exact cos_le_cos_of_nonneg_of_le_pi (by positivity) h (by nlinarith)
      · rw [← cos_two_pi_sub (2 * m * t)]
        exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)
  have expand (m : ℕ) : ((∑ a ∈ range k, y a * cos (2 * m * a * t)) ^ 2 + (∑ a ∈ range k, y a * sin (2 * m * a * t)) ^ 2) *
      (cos (2 * t) - cos (2 * m * t)) = ∑ a ∈ range k, ∑ b ∈ range k, y a * (y b * (cos (2 * t) * cos (2 * m * ((a - b : ℤ) : ℝ) * t) -
        1 / 2 * cos (2 * m * ((a + 1 - b : ℤ) : ℝ) * t) - 1 / 2 * cos (2 * m * ((a - 1 - b : ℤ) : ℝ) * t))) := by
    rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    push_cast
    rw [show 2 * (m : ℝ) * (a + 1 - b) * t = (2 * m * a * t - 2 * m * b * t) + 2 * m * t by ring,
      show 2 * (m : ℝ) * (a - 1 - b) * t = (2 * m * a * t - 2 * m * b * t) - 2 * m * t by ring,
      show 2 * (m : ℝ) * (a - b) * t = 2 * m * a * t - 2 * m * b * t by ring, cos_add (_ - _), cos_sub (_ - _), cos_sub]
    ring
  rw [sum_congr rfl fun m _ => expand m, sum_comm] at key
  have inner (a : ℕ) : ∑ m ∈ range k, ∑ b ∈ range k, y a * (y b * (cos (2 * t) * cos (2 * m * ((a - b : ℤ) : ℝ) * t) -
        1 / 2 * cos (2 * m * ((a + 1 - b : ℤ) : ℝ) * t) - 1 / 2 * cos (2 * m * ((a - 1 - b : ℤ) : ℝ) * t))) =
      k * (cos (2 * t) * y a ^ 2 - 1 / 2 * (y a * y (a + 1)) - 1 / 2 * (y a * y (a - 1))) := by
    rw [sum_comm]
    simp only [← mul_sum, sum_sub_distrib, ht, sum_cos hk, mul_sub]
    have e (c : ℝ) (z : ℤ) : ∑ b ∈ range k, y b * (c * if (k : ℤ) ∣ z - b then (k : ℝ) else 0) = c * (k * y z) := by
      rw [← sum_pick hk hy z k, mul_sum]; exact sum_congr rfl fun b _ => by ring
    rw [e, e, e]; ring
  rw [sum_congr rfl fun a _ => inner a, ← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at key
  have sh : ∑ a ∈ range k, y a * y (a - 1) = ∑ a ∈ range k, y a * y (a + 1) := by
    have := sum_periodic (G := fun a => y a * y (a - 1)) (N := k)
      (fun u => by simp only [hy, show u + k - 1 = u - 1 + k by ring]) 1
    rw [← this]; exact sum_congr rfl fun a _ => by rw [add_sub_cancel_left, add_comm (1 : ℤ), mul_comm]
  rw [sh] at key
  have := (mul_nonneg_iff_of_pos_left hk0).mp key
  linarith

end OddHulls.B
