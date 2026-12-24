module

public import OddHulls.B.Cyclic
public import OddHulls.B.Stair

/-! The cyclic matrix `|sin((a-b)t)|`, `t = π/k`, and its lower bound on differences: with `x a = D (a+1) - D a`,
`∑∑ x a x b |sin((a-b)t)| ≥ - 8c² sin t/(1 + 2 cos t) ∑ D a ²`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real Finset
open Chains (ang rad)

variable {k : ℕ}

def cyc (k : ℕ) (n : ℤ) : ℝ := |sin (n * ang k)|

theorem cyc_periodic (hk : 5 ≤ k) (n : ℤ) : cyc k (n + k) = cyc k n := by
  have h := Chains.k_ang hk
  rw [cyc, cyc]; push_cast; rw [show ((n : ℝ) + k) * ang k = n * ang k + π by rw [← h]; ring, sin_add_pi, abs_neg]

theorem cyc_neg (n : ℤ) : cyc k (-n) = cyc k n := by
  rw [cyc, cyc]; push_cast; rw [neg_mul, sin_neg, abs_neg]

theorem cyc_eq (hk : 5 ≤ k) {n : ℤ} (h0 : 0 ≤ n) (h1 : n ≤ k) : cyc k n = sin (n * ang k) := by
  have h := Chains.k_ang hk; have h' := (Chains.ang_facts hk).1
  have a0 : (0 : ℝ) ≤ n := by exact_mod_cast h0
  have a1 : (n : ℝ) ≤ k := by exact_mod_cast h1
  exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [← h]; gcongr))

theorem cyc_step (hk : 5 ≤ k) (n : ℤ) : cyc k (n + 1) + cyc k (n - 1) - 2 * cos (ang k) * cyc k n =
    if (k : ℤ) ∣ n then 2 * sin (ang k) else 0 := by
  have hk' : (0 : ℤ) < k := by omega
  have h0 := Int.emod_nonneg n hk'.ne'; have h1 := Int.emod_lt_of_pos n hk'; have h2 := Int.mul_ediv_add_emod n k
  have hd : (k : ℤ) ∣ n ↔ n % k = 0 := Int.dvd_iff_emod_eq_zero
  have e1 := periodic_mod (cyc_periodic hk) (n % k + 1) (n / k); have e2 := periodic_mod (cyc_periodic hk) (n % k - 1) (n / k)
  have e3 := periodic_mod (cyc_periodic hk) (n % k) (n / k)
  rw [show n % k + 1 + k * (n / k) = n + 1 by linarith] at e1; rw [show n % k - 1 + k * (n / k) = n - 1 by linarith] at e2
  rw [show n % k + k * (n / k) = n by linarith] at e3
  rw [e1, e2, e3]
  simp only [hd]
  generalize n % k = r at *
  split_ifs with h
  · subst h
    rw [show (0 : ℤ) - 1 = -1 by rfl, cyc_neg, zero_add, cyc_eq hk (by norm_num) (by omega), cyc_eq hk (by norm_num) (by omega)]
    simp; ring
  · rw [cyc_eq hk (by omega) (by omega), cyc_eq hk (by omega) (by omega), cyc_eq hk h0 h1.le]
    push_cast; rw [add_mul, sub_mul, one_mul, sin_add, sin_sub]; ring

/-- `∑ |sin(a t)| = cot(t/2)` over one period. -/
theorem cyc_sum (hk : 5 ≤ k) : ∑ a ∈ range k, cyc k a = co k / si k := by
  have F := Chains.ang_facts hk
  have hs : si k ≠ 0 := F.2.2.1.ne'
  have tel (n : ℕ) : 2 * si k * ∑ a ∈ range n, sin (a * ang k) = co k - cos (n * ang k - ang k / 2) := by
    induction n with
    | zero => simp [co]
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, show ((n + 1 : ℕ) : ℝ) * ang k - ang k / 2 = n * ang k + ang k / 2 by push_cast; ring,
        cos_sub, cos_add, si]; ring
  have := tel k
  rw [Chains.k_ang hk, cos_pi_sub] at this
  have e : ∑ a ∈ range k, cyc k a = ∑ a ∈ range k, sin (a * ang k) := sum_congr rfl fun a ha => by
    have := mem_range.mp ha; rw [cyc_eq hk (by omega) (by omega)]; simp
  rw [e, eq_div_iff hs]
  change _ = co k - -co k at this
  linarith

/-- The form `∑∑ x a y b |sin((a-b)t)|`. -/
def circ (k : ℕ) (x y : ℤ → ℝ) : ℝ := ∑ a ∈ range k, ∑ b ∈ range k, x a * (y b * cyc k (a - b))

theorem row_sum (hk : 5 ≤ k) (a : ℤ) : ∑ b ∈ range k, cyc k (a - b) = co k / si k := by
  rw [sum_reflect (cyc_periodic hk), cyc_sum hk]

/-! ### The potential of a cyclic sequence -/

def pot (k : ℕ) (E : ℤ → ℝ) (a : ℤ) : ℝ := ∑ b ∈ range k, E b * cyc k (a - b)

variable {E : ℤ → ℝ}

theorem pot_periodic (hk : 5 ≤ k) (E : ℤ → ℝ) (u : ℤ) : pot k E (u + k) = pot k E u :=
  sum_congr rfl fun b _ => by rw [show u + k - b = u - b + k by ring, cyc_periodic hk]

theorem pot_sum (hk : 5 ≤ k) (E0 : ∑ a ∈ range k, E a = 0) : ∑ a ∈ range k, pot k E a = 0 := by
  simp only [pot]; rw [sum_comm]
  have (b : ℕ) : ∑ a ∈ range k, E b * cyc k (a - b) = E b * (co k / si k) := by
    have h := sum_periodic (cyc_periodic hk) (-b)
    rw [cyc_sum hk] at h
    rw [← mul_sum, ← h]
    exact congrArg (E b * ·) (sum_congr rfl fun a _ => by rw [neg_add_eq_sub])
  rw [sum_congr rfl fun b _ => this b, ← sum_mul, E0, zero_mul]

theorem pot_lap (hk : 5 ≤ k) (pE : ∀ u, E (u + k) = E u) (a : ℤ) :
    pot k E (a + 1) + pot k E (a - 1) - 2 * cos (ang k) * pot k E a = 2 * sin (ang k) * E a := by
  rw [← sum_pick (by omega : 0 < k) pE a (2 * sin (ang k))]
  simp only [pot, mul_sum]; rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← cyc_step hk, show a + 1 - (b : ℤ) = a - b + 1 by ring, show a - 1 - (b : ℤ) = a - b - 1 by ring]; ring

theorem pot_row (hk : 5 ≤ k) (pE : ∀ u, E (u + k) = E u) (a : ℤ) :
    ∑ b ∈ range k, (E (b + 1) - E b) * cyc k (a - b) = pot k E (a + 1) - pot k E a := by
  have h := sum_periodic (G := fun b => E b * cyc k (a + 1 - b)) (N := k)
    (fun u => by simp only [pE]; rw [show a + 1 - (u + k) = a + 1 - u + k * (-1) by ring, periodic_mod (cyc_periodic hk)]) 1
  simp only [pot]; rw [← h, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [show a + 1 - (1 + (b : ℤ)) = a - b by ring, add_comm (1 : ℤ)]; ring

theorem shift_mul {f g : ℤ → ℝ} (hf : ∀ u, f (u + k) = f u) (hg : ∀ u, g (u + k) = g u) :
    ∑ a ∈ range k, f (a + 1) * g (a + 1) = ∑ a ∈ range k, f a * g a := by
  rw [← sum_periodic (G := fun a => f a * g a) (N := k) (fun u => by simp only [hf, hg]) 1]
  exact sum_congr rfl fun a _ => by rw [add_comm (1 : ℤ)]

theorem shift_back {f g : ℤ → ℝ} (hf : ∀ u, f (u + k) = f u) (hg : ∀ u, g (u + k) = g u) :
    ∑ a ∈ range k, f (a + 1) * g a = ∑ a ∈ range k, f a * g (a - 1) := by
  rw [← shift_mul hf (g := fun a => g (a - 1)) fun u => by simp only [show u + k - 1 = u - 1 + k by ring, hg]]
  simp only [add_sub_cancel_right]

/-- `∑ f · (y₊ + y₋ - 2 cos t y) = 2 sin t ∑ f E`. -/
theorem pot_pair (hk : 5 ≤ k) (pE : ∀ u, E (u + k) = E u) (f : ℤ → ℝ) : 2 * sin (ang k) * ∑ a ∈ range k, f a * E a =
    ∑ a ∈ range k, f a * pot k E (a + 1) + ∑ a ∈ range k, f a * pot k E (a - 1) -
      2 * cos (ang k) * ∑ a ∈ range k, f a * pot k E a := by
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by linear_combination -f a * pot_lap hk pE a

theorem circ_pot (hk : 5 ≤ k) (pE : ∀ u, E (u + k) = E u) : circ k (fun a => E (a + 1) - E a) (fun a => E (a + 1) - E a) =
    2 * (1 - cos (ang k)) * ∑ a ∈ range k, E a * pot k E a - 2 * sin (ang k) * ∑ a ∈ range k, E a * E a := by
  have : circ k (fun a => E (a + 1) - E a) (fun a => E (a + 1) - E a) =
      ∑ a ∈ range k, E (a + 1) * pot k E (a + 1) - ∑ a ∈ range k, E (a + 1) * pot k E a -
        (∑ a ∈ range k, E a * pot k E (a + 1) - ∑ a ∈ range k, E a * pot k E a) := by
    rw [circ, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, pot_row hk pE]; ring
  rw [this, shift_mul pE (pot_periodic hk E), shift_back pE (pot_periodic hk E), pot_pair hk pE]
  ring

/-- The spectral bound, without eigenvalues: from Wirtinger and one square. -/
theorem pot_bound (hk : 5 ≤ k) (pE : ∀ u, E (u + k) = E u) (E0 : ∑ a ∈ range k, E a = 0) (hS : 0 < sin (ang k))
    (hC : 0 < cos (ang k)) : 0 ≤ (1 - cos (ang k)) * (1 + 2 * cos (ang k)) * ∑ a ∈ range k, E a * pot k E a +
      sin (ang k) * ∑ a ∈ range k, E a * E a := by
  have W := wirtinger (by omega : 0 < k) (pot_periodic hk E) (pot_sum hk E0)
  rw [cos_two_mul, show cos (π / k) = cos (ang k) from rfl] at W
  have e1 := pot_pair hk pE (pot k E)
  rw [← shift_back (pot_periodic hk E) (pot_periodic hk E),
    sum_congr rfl fun (a : ℕ) _ => mul_comm (pot k E (a + 1)) (pot k E a)] at e1
  have hC1 : cos (ang k) ≤ 1 := cos_le_one _
  have e2 (z : ℝ) : 0 ≤ 4 * sin (ang k) ^ 2 * ∑ a ∈ range k, E a * E a + 4 * z * (2 * sin (ang k) * ∑ a ∈ range k, pot k E a * E a) +
      4 * z ^ 2 * ∑ a ∈ range k, pot k E a ^ 2 := by
    have : 4 * sin (ang k) ^ 2 * ∑ a ∈ range k, E a * E a + 4 * z * (2 * sin (ang k) * ∑ a ∈ range k, pot k E a * E a) +
        4 * z ^ 2 * ∑ a ∈ range k, pot k E a ^ 2 = ∑ a ∈ range k, (2 * sin (ang k) * E a + 2 * z * pot k E a) ^ 2 := by
      rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [this]; exact sum_nonneg fun a _ => sq_nonneg _
  have e2 := e2 ((1 - cos (ang k)) * (1 + 2 * cos (ang k)))
  rw [sum_congr rfl fun (a : ℕ) _ => mul_comm (E a) (pot k E a)]
  have e3 : ∑ a ∈ range k, pot k E a * pot k E a = ∑ a ∈ range k, pot k E a ^ 2 := sum_congr rfl fun a _ => (sq _).symm
  rw [e3] at e1
  generalize ∑ a ∈ range k, pot k E a * E a = Ey at *
  generalize ∑ a ∈ range k, pot k E a ^ 2 = yy at *
  generalize ∑ a ∈ range k, E a * E a = EE at *
  generalize ∑ a ∈ range k, pot k E a * pot k E (a + 1) = y1 at *
  generalize cos (ang k) = c at *; generalize sin (ang k) = S at *
  have kn : 0 ≤ (1 - c) * (1 + 2 * c) := mul_nonneg (by linarith) (by linarith)
  have w' : 2 * S * Ey ≤ -(2 * ((1 - c) * (1 + 2 * c)) * yy) := by rw [e1]; linarith
  generalize (1 - c) * (1 + 2 * c) = z at *
  have : 0 ≤ S * (z * Ey + S * EE) := by nlinarith [mul_le_mul_of_nonneg_left w' kn]
  exact (mul_nonneg_iff_of_pos_left hS).mp this

theorem trig_pos (hk : 5 ≤ k) : 0 < sin (ang k) ∧ 0 < cos (ang k) ∧ 0 < co k ∧ 0 < si k ∧ si k < 1 / 3 ∧ 2 * co k ^ 2 = 1 + cos (ang k) := by
  have F := Chains.ang_facts hk
  have a := F.2.2.1; have b := F.2.2.2.1; have c := F.2.2.2.2.1
  refine ⟨?_, ?_, c, a, b, ?_⟩
  · rw [F.2.2.2.2.2.2.1]; positivity
  · rw [F.2.2.2.2.2.1]; nlinarith
  · rw [co, cos_sq]; ring_nf

theorem circ_bound (hk : 5 ≤ k) {D : ℤ → ℝ} (hD : ∀ u, D (u + k) = D u) :
    -(8 * co k ^ 2 * sin (ang k) / (1 + 2 * cos (ang k))) * ∑ a ∈ range k, D a ^ 2 ≤
      circ k (fun a => D (a + 1) - D a) (fun a => D (a + 1) - D a) := by
  obtain ⟨hS, hC, hc0, -, -, hc⟩ := trig_pos hk
  have hkr : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∑ a ∈ range k, D a = k * M := ⟨(∑ a ∈ range k, D a) / k, by field_simp⟩
  have pE : ∀ u, D (u + k) - M = D u - M := fun u => by rw [hD]
  have E0 : ∑ a ∈ range k, (D a - M) = 0 := by rw [sum_sub_distrib, hM]; simp
  have ED : ∑ a ∈ range k, (D a - M) * (D a - M) ≤ ∑ a ∈ range k, D a ^ 2 := by
    have : ∑ a ∈ range k, (D a - M) * (D a - M) = ∑ a ∈ range k, D a ^ 2 - 2 * M * ∑ a ∈ range k, D a + k * M ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul, ← card_range k, ← sum_const, card_range, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [this, hM]; nlinarith [mul_nonneg hkr.le (sq_nonneg M)]
  have main := pot_bound (E := fun a => D a - M) hk pE E0 hS hC
  have form := circ_pot (E := fun a => D a - M) hk pE
  simp only [sub_sub_sub_cancel_right] at form
  rw [form]
  generalize ∑ a ∈ range k, (D a - M) * (D a - M) = EE at *
  generalize ∑ a ∈ range k, (D a - M) * pot k (fun a => D a - M) a = Ey at *
  generalize ∑ a ∈ range k, D a ^ 2 = DD at *
  have p1 : 0 < 1 + 2 * cos (ang k) := by linarith
  have t1 : 0 ≤ 8 * co k ^ 2 * sin (ang k) / (1 + 2 * cos (ang k)) := by positivity
  refine (by nlinarith : _ ≤ -(8 * co k ^ 2 * sin (ang k) / (1 + 2 * cos (ang k))) * EE).trans ?_
  have : 2 * (1 - cos (ang k)) * Ey - 2 * sin (ang k) * EE - -(8 * co k ^ 2 * sin (ang k) / (1 + 2 * cos (ang k))) * EE =
      2 * ((1 - cos (ang k)) * (1 + 2 * cos (ang k)) * Ey + sin (ang k) * EE) / (1 + 2 * cos (ang k)) := by
    rw [show 8 * co k ^ 2 = 4 * (1 + cos (ang k)) by linarith]; field_simp; ring
  rw [← sub_nonneg, this]; positivity

end OddHulls.B
