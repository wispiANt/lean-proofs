module

public import OddHulls.B.Block

/-! Target `rounded`: the lower bound `lowerRounded`. Letters and base are rounded with `2n` equally spaced phases. The mean over
the phases interpolates every sine exactly, so there is no integral and no search for the best base. The base loses a little
against `(sin t/t) cot(D/2)`; `m (C - 1/c)` pays for it, letter by letter. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real Finset
open Chains (ang rad)

variable {k m : ℕ}

/-! ### Chords of the sine -/

/-- The chord of `x ↦ sin (x t)` between `p` and `p + 2`. -/
def chord (k : ℕ) (p : ℤ) (x : ℝ) : ℝ := sin (p * ang k) + (x - p) / 2 * (sin ((p + 2) * ang k) - sin (p * ang k))

theorem chord_eq (p : ℤ) (x : ℝ) : chord k p x = cos (ang k) * sin ((p + 1) * ang k) +
    (x - p - 1) * (sin (ang k) * cos ((p + 1) * ang k)) := by
  rw [chord, show ((p : ℝ) + 2) * ang k = (p + 1) * ang k + ang k by ring, show (p : ℝ) * ang k = (p + 1) * ang k - ang k by ring,
    sin_add, sin_sub]; ring

theorem sin_scaled {t : ℝ} (ht : 0 < t) (z : ℝ) : |z - sin (z * t) / t| ≤ |z| ^ 3 * t ^ 2 / 6 := by
  have h := abs_sub_sin_le (z * t)
  rw [show z - sin (z * t) / t = (z * t - sin (z * t)) / t by field_simp, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  rw [abs_mul, abs_of_pos ht] at h
  linarith [show |z| ^ 3 * t ^ 2 / 6 * t = (|z| * t) ^ 3 / 6 by ring]

theorem ang_small {n : ℕ} (hn : 0 < n) (hk : n ≤ k) : ang k ≤ 3.15 / n := by
  have : (n : ℝ) ≤ k := by exact_mod_cast hk
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ang]; exact div_le_div₀ (by norm_num) pi_lt_d2.le (by linarith) (by linarith)

theorem small_one {t q : ℝ} (ht : 0 < t) (h : t ≤ 0.35) (hq : t ^ 2 / 4 - t ^ 4 / 48 ≤ q) : 2 / 3 * t ^ 3 ≤ q := by
  have : 0 ≤ t ^ 2 * (1 / 4 - t ^ 2 / 48 - 2 / 3 * t) := mul_nonneg (sq_nonneg t) (by nlinarith)
  linarith

theorem small_three {t q u : ℝ} (ht : 0 < t) (h : t ≤ 0.2864) (hq : t ^ 2 / 4 - t ^ 4 / 48 ≤ q) (hu : u ≤ 0.15) :
    2 / 3 * t ^ 3 ≤ q * (1 - u) := by
  have a : t ^ 2 * 0.248 ≤ q := by
    have : 0 ≤ t ^ 2 * (1 / 4 - t ^ 2 / 48 - 0.248) := mul_nonneg (sq_nonneg t) (by nlinarith)
    linarith
  have b : t ^ 2 * 0.248 * 0.85 ≤ q * (1 - u) := mul_le_mul a (by linarith) (by norm_num) (le_trans (by positivity) a)
  have : 0 ≤ t ^ 2 * (0.248 * 0.85 - 2 / 3 * t) := mul_nonneg (sq_nonneg t) (by linarith)
  linarith

theorem small_rad {t c r S : ℝ} (ht : 0 < t) (h : t ≤ 0.2864) (hc : 1 - t ^ 2 / 2 ≤ c) (hr : 0 < r) (h1 : 2 * r * c = 1) (hS : S ≤ t) :
    r * S ≤ 0.15 := by
  have c0 : 0.958 ≤ c := by nlinarith
  have r0 : r ≤ 0.522 := by nlinarith
  exact (mul_le_mul_of_nonneg_left hS hr.le).trans ((mul_le_mul r0 h ht.le (by norm_num)).trans (by norm_num))

/-- What a step gains over `1/c` pays for the loss of the base. -/
theorem step_gain (hk : 9 ≤ k) (ho : Odd k) : sin (ang k) * (2 * rad k - 1 + ang k ^ 2 / 6) ≤ stepC k - 1 / co k := by
  have hk5 : 5 ≤ k := by omega
  obtain ⟨hS, hC, hc, hs, hs3, h2⟩ := trig_pos hk5
  have F := Chains.ang_facts hk5
  have hr : 0 < rad k := F.2.2.2.2.2.2.2.1
  have h1 : 2 * rad k * cos (ang k) = 1 := F.2.2.2.2.2.2.2.2
  have e2 : sin (ang k) = 2 * si k * co k := F.2.2.2.2.2.2.1
  have e3 : cos (ang k) = 1 - 2 * si k ^ 2 := F.2.2.2.2.2.1
  have ht : 0 < ang k := F.1
  have hC1 : cos (ang k) ≤ 1 := cos_le_one _
  have c1 : co k ≤ 1 := cos_le_one _
  have t9 := ang_small (by norm_num) hk
  have st : sin (ang k) ≤ ang k := sin_le ht.le
  have ct := one_sub_sq_div_two_le_cos (x := ang k)
  have s1 : ang k ^ 2 / 4 - ang k ^ 4 / 48 ≤ si k ^ 2 := by
    have h := sin_ge_sub_cube (x := ang k / 2) (by positivity)
    have h0 : 0 ≤ ang k / 2 - (ang k / 2) ^ 3 / 6 := by nlinarith [pow_pos ht 2]
    have := pow_le_pow_left₀ h0 h 2
    rw [si]; nlinarith [pow_pos ht 6]
  -- both sides divided by `2 r`
  have lhs : sin (ang k) * (2 * rad k - 1 + ang k ^ 2 / 6) ≤ 2 * rad k * (2 / 3 * ang k ^ 3) := by
    have e : sin (ang k) * (2 * rad k - 1 + ang k ^ 2 / 6) = 2 * rad k * (sin (ang k) * (1 - cos (ang k) + cos (ang k) * ang k ^ 2 / 6)) := by
      linear_combination -sin (ang k) * (-1 + ang k ^ 2 / 6) * h1
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have a1 : 1 - cos (ang k) + cos (ang k) * ang k ^ 2 / 6 ≤ 2 / 3 * ang k ^ 2 := by nlinarith [sq_nonneg (ang k)]
    have a2 : 0 ≤ 1 - cos (ang k) + cos (ang k) * ang k ^ 2 / 6 := add_nonneg (by linarith) (by positivity)
    calc _ ≤ ang k * (2 / 3 * ang k ^ 2) := mul_le_mul st a1 a2 ht.le
      _ = _ := by ring
  have g1 : 2 * rad k * si k ^ 2 ≤ 2 * rad k * co k - 1 / co k := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hc]
    have k1 : 2 * rad k * co k * co k = 1 + 2 * rad k * si k ^ 2 := by linear_combination rad k * h2 + h1 - rad k * e3
    nlinarith [mul_pos hr (pow_pos hs 2)]
  have d1 : rad k ^ 2 * sin (ang k) * (1 - cos (ang k)) = 2 * rad k * si k ^ 2 * (rad k * sin (ang k)) := by rw [e3]; ring
  refine lhs.trans ?_
  rw [stepC, d1]
  split_ifs with h
  · have : 2 / 3 * ang k ^ 3 ≤ si k ^ 2 := small_one ht (t9.trans (by norm_num)) s1
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * rad k)
    have : 0 ≤ 2 * rad k * si k ^ 2 * (rad k * sin (ang k)) := by positivity
    linarith
  · have h11 : 11 ≤ k := by obtain ⟨z, rfl⟩ := ho; omega
    have t11 := ang_small (by norm_num) h11
    have t11 := t11.trans (by norm_num : (3.15 : ℝ) / (11 : ℕ) ≤ 0.2864)
    have : 2 / 3 * ang k ^ 3 ≤ si k ^ 2 * (1 - rad k * sin (ang k)) := small_three ht t11 s1 (small_rad ht t11 ct hr h1 st)
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * rad k)
    linarith

theorem letter_gain (hk : 9 ≤ k) (ho : Odd k) {p : ℤ} (h0 : 0 ≤ p) (h1 : p + 1 ≤ k) {x : ℝ} (hx : p ≤ x) (hx2 : x ≤ p + 2) :
    sin (ang k) / ang k * sin (x * ang k) ≤ 2 * rad k * chord k p x + (stepC k - 1 / co k) := by
  have hk5 : 5 ≤ k := by omega
  have ht : 0 < ang k := (Chains.ang_facts hk5).1
  obtain ⟨hS, hC, -⟩ := trig_pos hk5
  have hr : 2 * rad k * cos (ang k) = 1 := (Chains.ang_facts hk5).2.2.2.2.2.2.2.2
  have hr1 : 0 ≤ 2 * rad k - 1 := by nlinarith [cos_le_one (ang k), (Chains.ang_facts hk5).2.2.2.2.2.2.2.1]
  have g := step_gain hk ho
  set z : ℝ := x - p - 1
  have hz : |z| ≤ 1 := abs_le.mpr ⟨by simp only [z]; linarith, by simp only [z]; linarith⟩
  have hM : 0 ≤ sin (((p : ℝ) + 1) * ang k) := by
    have := abs_nonneg (sin (((p + 1 : ℤ) : ℝ) * ang k)); have e := cyc_eq hk5 (n := p + 1) (by omega) h1
    rw [cyc] at e; rw [e] at this; push_cast at this; exact this
  have split : sin (x * ang k) = sin ((p + 1) * ang k) * cos (z * ang k) + cos ((p + 1) * ang k) * sin (z * ang k) := by
    rw [← sin_add]; congr 1; simp only [z]; ring
  have mu : sin (ang k) / ang k ≤ 1 := (div_le_one ht).mpr (sin_le ht.le)
  have mu0 : 0 < sin (ang k) / ang k := by positivity
  have e1 : 0 ≤ sin ((p + 1) * ang k) * (1 - sin (ang k) / ang k * cos (z * ang k)) :=
    mul_nonneg hM (by nlinarith [cos_le_one (z * ang k)])
  have e2 : |2 * rad k * z - sin (z * ang k) / ang k| ≤ 2 * rad k - 1 + ang k ^ 2 / 6 := by
    rw [show 2 * rad k * z - sin (z * ang k) / ang k = (2 * rad k - 1) * z + (z - sin (z * ang k) / ang k) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((sin_scaled ht z).trans ?_))
    · rw [abs_mul, abs_of_nonneg hr1]; nlinarith
    · have : |z| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz
      nlinarith [sq_nonneg (ang k)]
  have e3 : -(2 * rad k - 1 + ang k ^ 2 / 6) ≤ cos ((p + 1) * ang k) * (2 * rad k * z - sin (z * ang k) / ang k) := by
    refine (neg_le_neg e2).trans ((neg_le_neg ?_).trans (neg_abs_le _))
    rw [abs_mul]; nlinarith [abs_cos_le_one ((p + 1) * ang k), abs_nonneg (2 * rad k * z - sin (z * ang k) / ang k)]
  have e4 := mul_le_mul_of_nonneg_left e3 hS.le
  rw [chord_eq, split]
  have : 2 * rad k * (cos (ang k) * sin ((p + 1) * ang k) + z * (sin (ang k) * cos ((p + 1) * ang k))) -
      sin (ang k) / ang k * (sin ((p + 1) * ang k) * cos (z * ang k) + cos ((p + 1) * ang k) * sin (z * ang k)) =
      sin ((p + 1) * ang k) * (1 - sin (ang k) / ang k * cos (z * ang k)) +
        sin (ang k) * (cos ((p + 1) * ang k) * (2 * rad k * z - sin (z * ang k) / ang k)) := by
    linear_combination sin ((p + 1) * ang k) * hr
  linarith

/-! ### Rounding to a parity -/

/-- `X/n` rounded to an integer of the parity of `p`, with phase `w`. -/
def rd (n : ℕ) (p X w : ℤ) : ℤ := p + 2 * ((X - p * n + w) / (2 * n : ℕ))

theorem rd_bounds {n : ℕ} (hn : 0 < n) (p X w : ℤ) : n * rd n p X w ≤ X + w ∧ X + w < n * rd n p X w + 2 * n := by
  have h := Int.mul_ediv_add_emod (X - p * n + w) (2 * n : ℕ)
  have h0 := Int.emod_nonneg (X - p * n + w) (by omega : ((2 * n : ℕ) : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos (X - p * n + w) (by omega : (0 : ℤ) < (2 * n : ℕ))
  rw [rd]; push_cast at *
  generalize (X - p * n + w) / (2 * n) = A at *
  constructor <;> nlinarith

theorem rd_parity (n : ℕ) (p X w : ℤ) : (rd n p X w - p) % 2 = 0 := by rw [rd]; omega

/-- The least value of a difference of two rounded numbers. -/
def low (n : ℕ) (d Y : ℤ) : ℤ := d + 2 * ((Y - d * n) / (2 * n : ℕ))

theorem low_bounds {n : ℕ} (hn : 0 < n) (d Y : ℤ) : n * low n d Y ≤ Y ∧ Y < n * low n d Y + 2 * n := by
  have := rd_bounds hn d Y 0; rwa [rd, add_zero, add_zero] at this

theorem sum_rd {n : ℕ} (hn : 0 < n) (p X p' X' : ℤ) : ∑ w ∈ range (2 * n), sin (((rd n p' X' w : ℤ) - (rd n p X w : ℤ) : ℝ) * ang k) =
    (2 * n : ℕ) * chord k (low n (p' - p) (X' - X)) (((X' - X : ℤ) : ℝ) / n) := by
  have h := sum_two (N := 2 * n) (by omega) (fun e => sin (((p' - p + 2 * e : ℤ) : ℝ) * ang k)) (X - p * n) (X' - p' * n)
  rw [show X' - p' * n - (X - p * n) = X' - X - (p' - p) * n by ring] at h
  rw [sum_congr rfl fun (w : ℕ) _ => show sin (((rd n p' X' w : ℤ) - (rd n p X w : ℤ) : ℝ) * ang k) =
    sin (((p' - p + 2 * ((X' - p' * n + w) / (2 * n : ℕ) - (X - p * n + w) / (2 * n : ℕ)) : ℤ) : ℝ) * ang k) by
      rw [rd, rd]; congr 1; push_cast; ring, h, chord, low]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  generalize (X' - X - (p' - p) * n) / ((2 * n : ℕ) : ℤ) = g
  rw [show ((p' - p + 2 * (g + 1) : ℤ) : ℝ) = ((p' - p + 2 * g : ℤ) : ℝ) + 2 by push_cast; ring]
  push_cast; field_simp; ring

theorem interp_chord (hk : 0 < k) (d : ℕ) :
    interp k d (d * (π / (m + 1))) = chord k (low (m + 1) d (d * k)) (((d * k : ℤ) : ℝ) / (m + 1 : ℕ)) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hx : d * (π / (m + 1)) / ang k = ((d * k : ℤ) : ℝ) / (m + 1 : ℕ) := by rw [ang]; push_cast; field_simp
  have hf : ⌊(((d * k : ℤ) : ℝ) / (m + 1 : ℕ) - d) / 2⌋ = (d * k - d * (m + 1 : ℕ)) / (2 * (m + 1) : ℕ) := by
    rw [← Int.floor_intCast (R := ℝ) (d * k - d * (m + 1 : ℕ)), ← Int.floor_div_natCast]; congr 1; push_cast; field_simp
  have ha : ang k ≠ 0 := by rw [ang]; positivity
  rw [interp, hx, hf, chord, low]
  generalize ((d : ℤ) * k - d * (m + 1 : ℕ)) / ((2 * (m + 1) : ℕ) : ℤ) = g
  rw [show (d : ℝ) * (π / (m + 1)) = ((d * k : ℤ) : ℝ) / (m + 1 : ℕ) * ang k by rw [← hx]; field_simp]
  field_simp

/-! ### The words -/

theorem sum_sin {x : ℝ} (hx : sin (x / 2) ≠ 0) (N : ℕ) (hN : N * x = π) : ∑ a ∈ range N, sin (a * x) = cos (x / 2) / sin (x / 2) := by
  have tel (n : ℕ) : 2 * sin (x / 2) * ∑ a ∈ range n, sin (a * x) = cos (x / 2) - cos (n * x - x / 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, show ((n + 1 : ℕ) : ℝ) * x - x / 2 = n * x + x / 2 by push_cast; ring, cos_sub, cos_add]; ring
  have := tel N
  rw [hN, cos_pi_sub] at this
  rw [eq_div_iff hx]; linarith

theorem sum_gaps (F : ℕ → ℝ) (m : ℕ) : ∑ j ∈ range m, ∑ i ∈ range j, F (j - i) = ∑ d ∈ Ico 1 m, ((m : ℝ) - d) * F d := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : ∑ i ∈ range m, F (m - i) = ∑ d ∈ Ico 1 (m + 1), F d := by
      rw [← sum_range_reflect, sum_Ico_eq_sum_range]
      exact sum_congr rfl fun i hi => by have := mem_range.mp hi; congr 1; omega
    rw [sum_range_succ, ih, h]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), ← add_assoc, ← sum_add_distrib]
      refine congrArg₂ (· + ·) (sum_congr rfl fun d _ => ?_) ?_ <;> push_cast <;> ring

/-- The word and base of phase `w`: position `i` has the ideal direction `i k/n`, the base has `m k/n`. -/
def letterAt (k m : ℕ) (w : ℤ) (i : ℕ) : ℤ := rd (m + 1) i (i * k) w

def baseAt (k m : ℕ) (β w : ℤ) : ℤ := rd (m + 1) β (m * k) w

theorem phase_reaches (hk : 5 ≤ k) (ho : Odd k) (hm : 1 ≤ m) (hmk : m + 1 ≤ k) (w : ℤ) :
    Reaches k m (pathValue k m (letterAt k m w) (baseAt k m 1 w) (baseAt k m ((m + 1) % 2 : ℕ) w)) := by
  have hn : 0 < m + 1 := by omega
  have hmk' : (m : ℤ) + 1 ≤ k := by exact_mod_cast hmk
  have B (i : ℕ) := rd_bounds hn i (i * k) w
  have Bb (β : ℤ) := rd_bounds hn β (m * k) w
  have hn' : (0 : ℤ) < m + 1 := by omega
  push_cast at B Bb
  have pos {z y : ℤ} (h : ((m : ℤ) + 1) * z < (m + 1) * y) : z < y := lt_of_mul_lt_mul_left h hn'.le
  have gap {i j : ℕ} (hij : i < j) : (i : ℤ) * k + k ≤ j * k := by
    have : (i : ℤ) + 1 ≤ j := by exact_mod_cast hij
    nlinarith
  obtain ⟨L, hL, hv⟩ := path_polygon (h := letterAt k m w) (a := baseAt k m 1 w) (b := baseAt k m ((m + 1) % 2 : ℕ) w) hk ho hm
    (fun i _ => rd_parity _ _ _ _)
    (fun i j hij hj => by
      have := gap hij; have b1 := B i; have b2 := B j
      have : letterAt k m w i < letterAt k m w j + 1 + 1 := pos (by simp only [letterAt]; linarith)
      omega)
    (by have a := rd_parity (m + 1) 1 (m * k) w; have b := rd_parity (m + 1) (0 : ℕ) ((0 : ℕ) * k) w
        simp only [baseAt, letterAt]; omega)
    (by have a := rd_parity (m + 1) ((m + 1) % 2 : ℕ) (m * k) w; have b := rd_parity (m + 1) (m - 1 : ℕ) ((m - 1 : ℕ) * k) w
        simp only [baseAt, letterAt]; omega)
    (by
      have b1 := Bb 1; have b2 := Bb ((m + 1) % 2 : ℕ)
      have l1 : baseAt k m 1 w < baseAt k m ((m + 1) % 2 : ℕ) w + 2 := pos (by simp only [baseAt]; linarith)
      have l2 : baseAt k m ((m + 1) % 2 : ℕ) w < baseAt k m 1 w + 2 := pos (by simp only [baseAt]; linarith)
      exact abs_le.mpr ⟨by omega, by omega⟩)
    (fun i hi => by
      have b0 := B i; have b1 := Bb 1; have b2 := Bb ((m + 1) % 2 : ℕ); have := gap hi
      have i0 : (0 : ℤ) ≤ i * k := by positivity
      have l1 : baseAt k m 1 w < letterAt k m w i + k + 1 := pos (by simp only [baseAt, letterAt]; nlinarith)
      have l2 : letterAt k m w i < baseAt k m ((m + 1) % 2 : ℕ) w + 1 := pos (by simp only [baseAt, letterAt]; linarith)
      omega)
  exact ⟨_, L, hL, hv⟩

/-- The two halves of the base, letter by letter. -/
theorem base_gain (hk : 9 ≤ k) (ho : Odd k) (hmk : m + 1 ≤ k) {i : ℕ} (hi : i < m) (d : ℤ) :
    sin (ang k) / ang k * sin (((m - i : ℕ) : ℝ) * (π / (m + 1))) ≤
      2 * rad k * chord k (low (m + 1) d (m * k - i * k)) (((m * k - i * k : ℤ) : ℝ) / (m + 1 : ℕ)) + (stepC k - 1 / co k) := by
  obtain ⟨b1, b2⟩ := low_bounds (by omega : 0 < m + 1) d (m * k - i * k)
  have hmk' : (m : ℤ) + 1 ≤ k := by exact_mod_cast hmk
  have hi' : (i : ℤ) + 1 ≤ m := by exact_mod_cast hi
  have hn' : (0 : ℤ) < m + 1 := by omega
  have hnr : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hk0 : (k : ℝ) ≠ 0 := by have : 0 < k := by omega
                               positivity
  have e : ((m - i : ℕ) : ℝ) * (π / (m + 1)) = ((m * k - i * k : ℤ) : ℝ) / (m + 1 : ℕ) * ang k := by
    rw [ang, Nat.cast_sub hi.le]; push_cast; field_simp
  rw [e]
  generalize low (m + 1) d (m * k - i * k) = p at *
  refine letter_gain hk ho ?_ ?_ ?_ ?_
  · push_cast at b2
    have : ((m : ℤ) + 1) * (-1) < (m + 1) * p := by nlinarith
    have := lt_of_mul_lt_mul_left this hn'.le
    omega
  · push_cast at b1
    have i0 : (0 : ℤ) ≤ i * k := by positivity
    have : ((m : ℤ) + 1) * p < (m + 1) * k := by nlinarith
    have := lt_of_mul_lt_mul_left this hn'.le
    omega
  · rw [le_div_iff₀ hnr, mul_comm]; exact_mod_cast b1
  · rw [div_le_iff₀ hnr]
    have : ((m * k - i * k : ℤ) : ℝ) ≤ (m + 1 : ℕ) * (p : ℝ) + 2 * (m + 1 : ℕ) := by exact_mod_cast b2.le
    linarith

/-- The correction for `a ≠ b` has mean 0. -/
theorem sum_corr (k m : ℕ) : ∑ w ∈ range (2 * (m + 1)), (sin (((baseAt k m 1 w : ℤ) - (baseAt k m ((m + 1) % 2 : ℕ) w : ℤ) : ℝ) * ang k) -
    ((baseAt k m 1 w : ℤ) - (baseAt k m ((m + 1) % 2 : ℕ) w : ℤ) : ℝ) / 2 * sin (2 * ang k)) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h
  · set f : ℤ → ℝ := fun e => sin (((1 + 2 * e : ℤ) : ℝ) * ang k) - ((1 + 2 * e : ℤ) : ℝ) / 2 * sin (2 * ang k) with hf
    have s := sum_two (N := 2 * (m + 1)) (by omega) f (m * k - (0 : ℕ) * (m + 1 : ℕ)) (m * k - 1 * (m + 1 : ℕ))
    have g : ((m : ℤ) * k - 1 * (m + 1 : ℕ) - (m * k - (0 : ℕ) * (m + 1 : ℕ))) / ((2 * (m + 1) : ℕ) : ℤ) = -1 := by
      rw [show (m : ℤ) * k - 1 * (m + 1 : ℕ) - (m * k - (0 : ℕ) * (m + 1 : ℕ)) = -((m : ℤ) + 1) by push_cast; ring,
        Int.ediv_eq_iff_of_pos (by push_cast; omega)]
      push_cast; constructor <;> omega
    rw [g] at s
    rw [h, sum_congr rfl fun (w : ℕ) _ => show _ = f ((m * k - 1 * (m + 1 : ℕ) + w) / (2 * (m + 1) : ℕ) -
      (m * k - (0 : ℕ) * (m + 1 : ℕ) + w) / (2 * (m + 1) : ℕ)) by
        simp only [hf, baseAt, rd]; push_cast; ring_nf, s]
    simp only [hf]; push_cast
    rw [neg_one_mul, sin_neg, one_mul]
    ring_nf
  · rw [h]; exact sum_eq_zero fun w _ => by simp

theorem rounded : Target.rounded := by
  intro k m hk ho hm hmk
  have hk5 : 5 ≤ k := by omega
  have hn : 0 < m + 1 := by omega
  obtain ⟨c1, -, -⟩ := block_const hk5
  have hr : 0 < rad k := (Chains.ang_facts hk5).2.2.2.2.2.2.2.1
  set N : ℕ := 2 * (m + 1) with hN
  have hNr : (0 : ℝ) < N := by positivity
  set β : ℤ := (((m + 1) % 2 : ℕ) : ℤ)
  set V : ℕ → ℝ := fun w => pathValue k m (letterAt k m w) (baseAt k m 1 w) (baseAt k m β w) with hV
  have hpairs : ∑ w ∈ range N, pairs k m (letterAt k m w) = N * ∑ d ∈ Ico 1 m, ((m : ℝ) - d) * interp k d (d * (π / (m + 1))) := by
    rw [← sum_gaps (fun d => interp k d (d * (π / (m + 1)))), mul_sum]
    simp only [pairs]; rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [interp_chord (by omega)]
    simp only [letterAt]; rw [sum_rd hn, ← hN, Nat.cast_sub this.le, sub_mul]
  have hbase (d : ℤ) : ∑ w ∈ range N, baseSum k m (letterAt k m w) (baseAt k m d w) =
      N * ∑ i ∈ range m, chord k (low (m + 1) (d - i) (m * k - i * k)) (((m * k - i * k : ℤ) : ℝ) / (m + 1 : ℕ)) := by
    simp only [baseSum]; rw [sum_comm, mul_sum]
    exact sum_congr rfl fun i _ => by simp only [letterAt, baseAt]; rw [sum_rd hn, ← hN]
  have hcot : ∑ i ∈ range m, sin (((m - i : ℕ) : ℝ) * (π / (m + 1))) = cos (π / (m + 1) / 2) / sin (π / (m + 1) / 2) := by
    have hs : sin (π / (m + 1) / 2) ≠ 0 := by
      refine (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      rw [div_div, div_lt_iff₀ (by positivity)]; have := pi_pos; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
    rw [← sum_sin hs (m + 1) (by push_cast; field_simp), sum_range_succ', ← sum_range_reflect]
    simp only [Nat.cast_zero, zero_mul, sin_zero, add_zero]
    exact sum_congr rfl fun i hi => by have := mem_range.mp hi; rw [show m - (m - 1 - i) = i + 1 by omega]
  have hgain := sum_le_sum fun i (hi : i ∈ range m) => add_le_add (base_gain hk ho hmk (mem_range.mp hi) (1 - i))
    (base_gain hk ho hmk (mem_range.mp hi) (β - i))
  simp only [sum_add_distrib, ← mul_sum, hcot, sum_const, card_range, nsmul_eq_mul] at hgain
  have hsum : N * lowerRounded k m ≤ ∑ w ∈ range N, V w := by
    have e : ∑ w ∈ range N, V w = N * (cell2 k + m * stepC k) + ∑ w ∈ range N, pairs k m (letterAt k m w) +
        (∑ w ∈ range N, (descents m (letterAt k m w) : ℝ)) * xi k +
        rad k * (∑ w ∈ range N, baseSum k m (letterAt k m w) (baseAt k m 1 w) + ∑ w ∈ range N, baseSum k m (letterAt k m w) (baseAt k m β w)) +
        rad k ^ 2 * 0 := by
      rw [← sum_corr k m]
      simp only [hV, pathValue_form, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_mul, mul_add]
      rfl
    have dn : 0 ≤ (∑ w ∈ range N, (descents m (letterAt k m w) : ℝ)) * xi k := mul_nonneg (by positivity) (xi_pos hk5 ho).1.le
    rw [e, hpairs, hbase, hbase, lowerRounded]
    have := mul_le_mul_of_nonneg_left c1 hNr.le
    have := mul_le_mul_of_nonneg_left hgain hNr.le
    have e2 : (m : ℝ) / co k = m * (1 / co k) := by ring
    rw [e2]
    linarith
  obtain ⟨w, -, h⟩ := exists_le_of_sum_le (s := range N) (f := fun _ => lowerRounded k m) (g := V) ⟨0, mem_range.mpr (by omega)⟩
    (by rwa [sum_const, card_range, nsmul_eq_mul])
  obtain ⟨h', L, hL, hv⟩ := phase_reaches hk5 ho (by omega) hmk w
  exact ⟨h', L, hL, h.trans hv⟩

end OddHulls.B
