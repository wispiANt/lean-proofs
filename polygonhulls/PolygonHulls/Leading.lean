module

public import PolygonHulls.OddFormula

/-! The leading coefficient for odd `k`. Upper bound: two neighbouring letters form a pair, the sum of their two
directions is a multiple of `unit ((j + 1/2) t)` of length at most `2 cos (t/2)`, and `OddHulls.C.energy_le` bounds
the sum over all pairs. Lower bound: the words of `OddHulls.B.block` for `k ≥ 7` and `OddHulls.B.words_five`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PolygonHulls
open Real Finset
open Chains (ang rad)
open OddHulls (cell2 pathValue co si alpha Reaches lowerBlock five)
open OddHulls.B (Adm pairs stepC)
open OddHulls.C (ker)

variable {k : ℕ}

/-! ### Upper bound: pairs of letters -/

/-- Two letters of different parity never have a sum of directions longer than `2 cos (t/2)`. -/
theorem cos_half (hk : 5 ≤ k) {z : ℤ} (hz : z % 2 = 1) : |cos (z * ang k / 2)| ≤ co k := by
  refine abs_le_of_sq_le_sq ?_ (OddHulls.C.co_pos hk).le
  rw [co, cos_sq, cos_sq, mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero]
  rcases OddHulls.A.cos_multiple hk z with ⟨h, -⟩ | h
  · obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h
    have ht := OddHulls.C.ang_pos hk
    rw [← Chains.k_ang hk] at hn
    have : (n : ℝ) * (2 * k) = z := mul_right_cancel₀ ht.ne' (by linarith)
    have : n * (2 * k) = z := by exact_mod_cast this
    have : z = 2 * (n * k) := by rw [← this]; ring
    omega
  · linarith

/-- Number of the direction of a pair of letters: `(x + y) / 2 = mid + 1/2`. -/
def mid (x y : ℤ) : ℤ := (x + y - 1) / 2

/-- The four terms of two pairs of letters. -/
theorem four_sines (hk : 5 ≤ k) {x y x' y' : ℤ} (h : (y - x) % 2 = 1) (h' : (y' - x') % 2 = 1) :
    sin ((x' - x) * ang k) + sin ((x' - y) * ang k) + (sin ((y' - x) * ang k) + sin ((y' - y) * ang k)) ≤
      4 * co k ^ 2 * ker k ((mid x' y' - mid x y : ℤ) : ZMod k) := by
  have e : (x : ℝ) + y = 2 * mid x y + 1 := by exact_mod_cast (by unfold mid; omega : x + y = 2 * mid x y + 1)
  have e' : (x' : ℝ) + y' = 2 * mid x' y' + 1 := by
    exact_mod_cast (by unfold mid; omega : x' + y' = 2 * mid x' y' + 1)
  rw [OddHulls.C.ker_int hk]
  have hc := (OddHulls.C.co_pos hk).le
  have c1 := cos_half hk h
  have c2 := cos_half hk h'
  push_cast at c1 c2 ⊢
  set A := ((y : ℝ) - x) * ang k / 2 with hA
  set B := ((y' : ℝ) - x') * ang k / 2 with hB
  set D := ((mid x' y' : ℝ) - mid x y) * ang k with hD
  rw [show ((x' : ℝ) - x) * ang k = D - B + A by linear_combination (ang k / 2) * (e' - e),
    show ((x' : ℝ) - y) * ang k = D - B - A by linear_combination (ang k / 2) * (e' - e),
    show ((y' : ℝ) - x) * ang k = D + B + A by linear_combination (ang k / 2) * (e' - e),
    show ((y' : ℝ) - y) * ang k = D + B - A by linear_combination (ang k / 2) * (e' - e)]
  calc _ = 4 * (cos A * cos B) * sin D := by simp only [sin_add, sin_sub, cos_add, cos_sub]; ring
    _ ≤ |4 * (cos A * cos B) * sin D| := le_abs_self _
    _ = 4 * (|cos A| * |cos B|) * |sin D| := by rw [abs_mul, abs_mul, abs_mul, abs_of_pos (four_pos : (0 : ℝ) < 4)]
    _ ≤ 4 * (co k * co k) * |sin D| := by gcongr
    _ = _ := by ring

theorem sum_two (f : ℕ → ℝ) (p : ℕ) : ∑ i ∈ range (2 * p), f i = ∑ q ∈ range p, (f (2 * q) + f (2 * q + 1)) := by
  induction p with
  | zero => simp
  | succ p ih => rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

theorem pairs_succ (k m : ℕ) (h : ℕ → ℤ) :
    pairs k (m + 1) h = pairs k m h + ∑ i ∈ range m, sin ((h m - h i) * ang k) := sum_range_succ _ _

/-- `mid` of the letters `2 q` and `2 q + 1`. -/
def dir (h : ℕ → ℤ) (q : ℕ) : ℤ := mid (h (2 * q)) (h (2 * q + 1))

theorem pairs_even (hk : 5 ≤ k) {h : ℕ → ℤ} (p : ℕ) (hw : ∀ i < 2 * p, (h i - i) % 2 = 0) : pairs k (2 * p) h ≤
    4 * co k ^ 2 * ∑ j ∈ range p, ∑ i ∈ range j, ker k ((dir h j - dir h i : ℤ) : ZMod k) + p := by
  induction p with
  | zero => simp [pairs]
  | succ p ih =>
    have ih := ih fun i hi => hw i (by omega)
    have odd (q : ℕ) (hq : q ≤ p) : (h (2 * q + 1) - h (2 * q)) % 2 = 1 := by
      have := hw (2 * q) (by omega); have := hw (2 * q + 1) (by omega); push_cast at *; omega
    have key := sum_le_sum fun q (hq : q ∈ range p) =>
      four_sines hk (odd q (mem_range.1 hq).le) (odd p le_rfl)
    rw [sum_add_distrib, ← sum_two (fun i => sin ((h (2 * p) - h i) * ang k)),
      ← sum_two (fun i => sin ((h (2 * p + 1) - h i) * ang k)), ← mul_sum] at key
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, pairs_succ, pairs_succ, sum_range_succ _ (2 * p),
      sum_range_succ _ p, mul_add, Nat.cast_succ]
    have := sin_le_one ((h (2 * p + 1) - h (2 * p)) * ang k)
    unfold dir at *
    linarith

/-- The kernel summed over a list of directions. -/
theorem ker_double (hk : 5 ≤ k) (u : ℕ → ℤ) (p : ℕ) :
    ∑ j ∈ range p, ∑ i ∈ range j, ker k ((u j - u i : ℤ) : ZMod k) ≤ alpha k * p ^ 2 := by
  have : NeZero k := ⟨by omega⟩
  let v (i : ℕ) : ZMod k := u i
  let y (d : ZMod k) : ℝ := ∑ i ∈ range p, if v i = d then 1 else 0
  have fib (F : ZMod k → ℝ) : ∑ d, y d * F d = ∑ i ∈ range p, F (v i) := by
    simp only [y, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]; simp
  have full : 2 * ∑ j ∈ range p, ∑ i ∈ range j, ker k (v j - v i) ≤
      ∑ i ∈ range p, ∑ j ∈ range p, ker k (v i - v j) := by
    clear_value y
    clear fib y
    induction p with
    | zero => simp
    | succ p ih =>
      simp only [sum_range_succ, sum_add_distrib]
      have : ∑ i ∈ range p, ker k (v i - v p) = ∑ i ∈ range p, ker k (v p - v i) :=
        sum_congr rfl fun i _ => by rw [← OddHulls.C.ker_neg hk, neg_sub]
      have := OddHulls.C.ker_nonneg (v p - v p)
      linarith
  have E := OddHulls.C.energy_le hk y
  have e1 : ∑ d, y d = p := by simpa using fib fun _ => 1
  have e2 : ∑ i, ∑ j, y i * y j * ker k (i - j) = ∑ i ∈ range p, ∑ j ∈ range p, ker k (v i - v j) := by
    simp only [mul_assoc, ← mul_sum, fib fun j => ker k (_ - j)]
    exact fib fun i => ∑ j ∈ range p, ker k (i - v j)
  rw [e1, e2] at E
  have e3 : co k / si k / k * (p : ℝ) ^ 2 = 2 * (alpha k * p ^ 2) := by rw [alpha]; ring
  push_cast
  linarith

/-- All pairs of letters together. -/
theorem pairs_le (hk : 5 ≤ k) {m : ℕ} {h : ℕ → ℤ} (hw : ∀ i < m, (h i - i) % 2 = 0) :
    pairs k m h ≤ co k ^ 2 * alpha k * m ^ 2 + 2 * m := by
  have hc := OddHulls.C.co_pos hk
  have ha : 0 < alpha k := by have := OddHulls.C.si_pos hk; have : (0 : ℝ) < k := by positivity
                              unfold alpha; positivity
  have even (p : ℕ) (hw : ∀ i < 2 * p, (h i - i) % 2 = 0) :
      pairs k (2 * p) h ≤ co k ^ 2 * alpha k * (2 * p) ^ 2 + p := by
    have := mul_le_mul_of_nonneg_left (ker_double hk (dir h) p) (by positivity : 0 ≤ 4 * co k ^ 2)
    linarith [pairs_even hk p hw]
  obtain ⟨p, rfl | rfl⟩ : ∃ p, m = 2 * p ∨ m = 2 * p + 1 := ⟨m / 2, by omega⟩
  · have := even p hw
    push_cast; have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; linarith
  · have h1 := even p fun i hi => hw i (by omega)
    have h2 := sum_le_sum fun i (_ : i ∈ range (2 * p)) => sin_le_one ((h (2 * p) - h i) * ang k)
    rw [sum_const, card_range, nsmul_eq_mul, mul_one] at h2
    rw [pairs_succ]
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have : 0 ≤ co k ^ 2 * alpha k * (4 * p + 1) := by positivity
    push_cast at *; linarith

theorem baseSum_le (k m : ℕ) (h : ℕ → ℤ) (a : ℤ) : OddHulls.B.baseSum k m h a ≤ m := by
  have := sum_le_sum fun i (_ : i ∈ range m) => sin_le_one ((a - h i) * ang k)
  simpa [OddHulls.B.baseSum] using this

/-- The value of a word is at most `c² α n²` up to a multiple of `n = m + 1`. -/
theorem pathValue_le (hk : 5 ≤ k) (ho : Odd k) : ∃ K : ℝ, ∀ (m : ℕ) (h : ℕ → ℤ) (a b : ℤ), Adm k m h a b →
    pathValue k m h a b ≤ co k ^ 2 * alpha k * (m + 1 : ℕ) ^ 2 + K * (m + 1 : ℕ) := by
  refine ⟨cell2 k + |stepC k| + 3 + 2 * rad k + 2 * rad k ^ 2, fun m h a b A => ?_⟩
  have hc := OddHulls.C.co_pos hk
  have hs := OddHulls.C.si_pos hk
  have hr : 0 < rad k := (Chains.ang_facts hk).2.2.2.2.2.2.2.1
  have hk0 : (0 : ℝ) < k := by positivity
  have ha : 0 < alpha k := by unfold alpha; positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨x0, x1⟩ := OddHulls.B.xi_pos hk ho
  have h1 := pairs_le hk A.word
  have h2 : (OddHulls.B.descents m h : ℝ) * OddHulls.B.xi k ≤ m := by
    have : OddHulls.B.descents m h ≤ m := (card_filter_le _ _).trans (by simp)
    have : (OddHulls.B.descents m h : ℝ) ≤ m := by exact_mod_cast this
    nlinarith [sin_le_one (ang k)]
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (baseSum_le k m h a) (baseSum_le k m h b)) hr.le
  have h4 := mul_le_mul_of_nonneg_left (le_abs_self (stepC k)) hm
  have h5 : sin ((a - b) * ang k) - (a - b) / 2 * sin (2 * ang k) ≤ 2 := by
    have b0 : |(a : ℝ) - b| ≤ 2 := by exact_mod_cast A.base
    have b1 : |((a : ℝ) - b) / 2 * sin (2 * ang k)| ≤ 1 := by
      rw [abs_mul, abs_div, abs_two]
      exact (mul_le_mul (by linarith) (abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    linarith [sin_le_one ((a - b) * ang k), neg_le_of_abs_le b1]
  have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (rad k))
  have h7 : 0 ≤ co k ^ 2 * alpha k * (2 * m + 1) := by positivity
  have h8 : 0 ≤ (cell2 k + 2 * rad k ^ 2) * m := by have := cell2_pos hk; positivity
  have h9 := abs_nonneg (stepC k)
  rw [OddHulls.B.pathValue_form]
  push_cast
  linarith

/-! ### Lower bound -/

theorem block_low (hk : 5 ≤ k) (f q : ℕ) (hf : 1 ≤ f) : co k ^ 2 * alpha k * (2 * q) ^ 2 -
    4 * co k ^ 4 * k * sin (ang k) / (3 * (1 + 2 * cos (ang k))) ≤ lowerBlock k f q := by
  obtain ⟨hS, hC, hc, hs, -, -⟩ := OddHulls.B.trig_pos hk
  have hf : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hk0 : (0 : ℝ) < k := by positivity
  have h1 : 0 < k * tan (ang k / 2) := by
    rw [show tan (ang k / 2) = si k / co k from tan_eq_sin_div_cos _]; positivity
  have h2 : 0 ≤ ((k : ℝ) + f - 1) / co k := div_nonneg (by linarith) hc.le
  have h3 : (if q = 0 then 0 else 4 * co k ^ 4 * k * sin (ang k) / (3 * (1 + 2 * cos (ang k)))) ≤
      4 * co k ^ 4 * k * sin (ang k) / (3 * (1 + 2 * cos (ang k))) := by
    split_ifs
    · positivity
    · exact le_rfl
  have h4 : 0 ≤ (k / 2 + f) * co k / si k + 2 * co k * q / si k + 2 * f * co k * q / (k * si k) + 2 * co k * q := by
    positivity
  simp only [lowerBlock]
  linarith

/-- `cos² (π/10) α = 3/20 sin (π/5) + 1/5 sin (2π/5)` at `k = 5`. -/
theorem five_const : co 5 ^ 2 * alpha 5 = 15 / 100 * sin (ang 5) + 20 / 100 * sin (2 * ang 5) := by
  have hs := OddHulls.C.si_pos (le_refl 5)
  have e1 : 4 * cos (ang 5) ^ 2 = 2 * cos (ang 5) + 1 := by
    rw [show ang 5 = π / 5 by simp [Chains.ang], cos_pi_div_five]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num); linear_combination this / 4
  have e2 := OddHulls.C.cos_ang (k := 5)
  have e3 := OddHulls.C.si_co (k := 5)
  rw [e2] at e1
  have key : co 5 ^ 2 = si 5 ^ 2 * (3 + 8 * (1 - 2 * si 5 ^ 2)) := by linear_combination e3 + e1
  rw [alpha, sin_two_mul, OddHulls.C.sin_ang, e2]
  nth_rw 1 [key]
  field_simp
  push_cast
  ring

theorem five_low {n : ℕ} (hn : 15 ≤ n) : co 5 ^ 2 * alpha 5 * ((n : ℝ) ^ 2 - 48 * n) ≤ five n := by
  obtain ⟨r, hr, h1, h2⟩ : ∃ r ∈ OddHulls.D.table, r.1 = 15 + (n - 15) % 10 ∧ r.1 ≤ 24 := by
    have : ∀ e < 10, ∃ r ∈ OddHulls.D.table, r.1 = 15 + e ∧ r.1 ≤ 24 := by decide
    exact this _ (Nat.mod_lt _ (by norm_num))
  obtain ⟨w, rfl⟩ : ∃ w, n = r.1 + 10 * w := ⟨(n - 15) / 10, by omega⟩
  have s1 : 0 < sin (ang 5) := (OddHulls.B.trig_pos (le_refl 5)).1
  have s2 : 0 < sin (2 * ang 5) := by
    rw [sin_two_mul]; have := (OddHulls.B.trig_pos (le_refl 5)).2.1; positivity
  have h2 : (r.1 : ℝ) ≤ 24 := by exact_mod_cast h2
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have h0 : (0 : ℝ) ≤ r.1 := Nat.cast_nonneg _
  have h3 : ((r.1 + 10 * w : ℕ) : ℝ) ^ 2 - 48 * (r.1 + 10 * w : ℕ) ≤ 100 * w ^ 2 := by push_cast; nlinarith
  rw [OddHulls.D.five_table hr, five_const]
  have a1 : 0 ≤ (r.2.1 + r.2.2.2.1 * w : ℝ) * sin (ang 5) := by positivity
  have a2 : 0 ≤ (r.2.2.1 + r.2.2.2.2 * w : ℝ) * sin (2 * ang 5) := by positivity
  have := mul_le_mul_of_nonneg_left h3
    (by positivity : 0 ≤ 15 / 100 * sin (ang 5) + 20 / 100 * sin (2 * ang 5))
  linarith

/-- The best word has at least the value `c² α n²` up to a multiple of `n = m + 1`. -/
theorem le_best (hk : 5 ≤ k) (ho : Odd k) : ∃ K : ℝ, ∀ (m : ℕ) (V : ℝ), 0 ≤ V → (∀ X, Reaches k m X → X ≤ V) →
    co k ^ 2 * alpha k * (m + 1 : ℕ) ^ 2 - K * (m + 1 : ℕ) ≤ V := by
  obtain ⟨hS, hC, hc, hs, -, -⟩ := OddHulls.B.trig_pos hk
  have hk0 : (0 : ℝ) < k := by positivity
  have ha : 0 < co k ^ 2 * alpha k := by unfold alpha; positivity
  set L := co k ^ 2 * alpha k
  -- small `n`
  have small {n N : ℕ} {V : ℝ} (hV : 0 ≤ V) (h : n ≤ N) : L * (n : ℝ) ^ 2 - L * N * n ≤ V := by
    have h : (n : ℝ) ≤ N := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ L * n)
    linarith
  rcases eq_or_ne k 5 with rfl | hne
  · refine ⟨L * (48 : ℕ), fun m V hV H => ?_⟩
    rcases le_total (m + 1) 48 with h | h
    · exact small hV h
    · refine le_trans (le_of_eq ?_) ((five_low (by omega)).trans (H _ (OddHulls.B.words_five m (by omega))))
      push_cast; ring
  · have h7 : 7 ≤ k := by obtain ⟨j, rfl⟩ := ho; omega
    set E := 4 * co k ^ 4 * k * sin (ang k) / (3 * (1 + 2 * cos (ang k))) with hE
    have hE0 : 0 ≤ E := by positivity
    have large (f q : ℕ) (hf : f ≤ 2) :
        L * ((k + f + 2 * q : ℕ) : ℝ) ^ 2 - (L * (2 * k + 4 : ℕ) + E) * (k + f + 2 * q : ℕ) ≤ L * (2 * q) ^ 2 - E := by
      have hf : (f : ℝ) ≤ 2 := by exact_mod_cast hf
      have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
      have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have hk1 : (5 : ℝ) ≤ k := by exact_mod_cast hk
      have e1 : ((k : ℝ) + f + 2 * q) ^ 2 - (2 * k + 4) * (k + f + 2 * q) ≤ (2 * q) ^ 2 := by nlinarith
      have e2 := mul_le_mul_of_nonneg_left e1 ha.le
      have e3 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ k + f + 2 * q) hE0
      push_cast; linarith
    refine ⟨L * (2 * k + 4 : ℕ) + E, fun m V hV H => ?_⟩
    rcases le_total (m + 1) (2 * k + 4) with h | h
    · have := small hV h
      have : 0 ≤ E * (m + 1 : ℕ) := by positivity
      linarith
    · obtain ⟨q, rfl | rfl⟩ : ∃ q, m = k + 2 * q ∨ m = k + 1 + 2 * q := ⟨(m - k) / 2, by omega⟩
      · have := large 1 q (by norm_num)
        rw [show k + 2 * q + 1 = k + 1 + 2 * q by ring]
        exact this.trans ((block_low hk 1 q le_rfl).trans (H _ (OddHulls.B.block k q h7 ho).1))
      · have := large 2 q le_rfl
        rw [show k + 1 + 2 * q + 1 = k + 2 + 2 * q by ring]
        exact this.trans ((block_low hk 2 q (by norm_num)).trans (H _ (OddHulls.B.block k q h7 ho).2))

/-! ### The theorems -/

theorem leading_eq (hk : 5 ≤ k) : co k ^ 2 * alpha k = leading k * cell2 k := by
  have hs := OddHulls.C.si_pos hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have ht : tan (ang k) ≠ 0 := fun h => (cell2_pos hk).ne' (by rw [cell2, h, mul_zero])
  change co k ^ 2 * alpha k = co k ^ 3 / (k ^ 2 * si k * tan (ang k)) * cell2 k
  rw [alpha, cell2]
  field_simp

/-- **Leading coefficient for odd `k ≥ 5`**, with an error of order `n`. -/
theorem leading_error (hk : 5 ≤ k) (ho : Odd k) : ∃ B : ℝ, ∀ (n : ℕ) (q : ℝ), 1 ≤ n →
    IsGreatest (values k n) q → |q - leading k * n ^ 2| ≤ B * n := by
  obtain ⟨K, hK⟩ := pathValue_le hk ho
  obtain ⟨K', hK'⟩ := le_best hk ho
  have hc := cell2_pos hk
  refine ⟨(|K| + |K'|) / cell2 k + |sSup (values k 1) - leading k|, fun n q hn hq => ?_⟩
  have hB : 0 ≤ (|K| + |K'|) / cell2 k := by positivity
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [← hq.csSup_eq]; simpa using hB
  obtain ⟨h, a, b, T⟩ := OddHulls.B.exists_top hk ho hm
  have G := top_greatest hk ho hm T
  obtain rfl := hq.unique G
  have hV : 0 ≤ pathValue k m h a b := by
    obtain ⟨_, _, _, _, -, he⟩ := G.1
    have : 0 ≤ pathValue k m h a b / cell2 k := by rw [he]; positivity
    simpa [hc.ne'] using mul_nonneg this hc.le
  have up := hK m h a b T.adm
  have lo := hK' m _ hV fun X ⟨h', L, hL, hX⟩ => hX.trans (T.best h' L hL)
  rw [leading_eq hk] at up lo
  set n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have e : pathValue k m h a b / cell2 k - leading k * n ^ 2 =
      (pathValue k m h a b - leading k * cell2 k * n ^ 2) / cell2 k := by field_simp
  have key : |pathValue k m h a b - leading k * cell2 k * n ^ 2| ≤ (|K| + |K'|) * n := by
    have := mul_le_mul_of_nonneg_right (le_abs_self K) hn
    have := mul_le_mul_of_nonneg_right (le_abs_self K') hn
    have := mul_nonneg (abs_nonneg K) hn
    have := mul_nonneg (abs_nonneg K') hn
    rw [abs_le]; constructor <;> linarith
  rw [e, abs_div, abs_of_pos hc, add_mul, div_mul_eq_mul_div]
  have := mul_nonneg (abs_nonneg (sSup (values k 1) - leading k)) hn
  linarith [div_le_div_of_nonneg_right key hc.le]

/-- The same as a limit. -/
theorem leading_limit (hk : 5 ≤ k) (ho : Odd k) :
    Filter.Tendsto (fun n : ℕ => sSup (values k n) / (n : ℝ) ^ 2) Filter.atTop (nhds (leading k)) := by
  obtain ⟨B, hB⟩ := leading_error hk ho
  have h0 : Filter.Tendsto (fun n : ℕ => B / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat B
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨q, -, hq⟩ := OddHulls.maximum k n hk ho hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := hB n q hn hq
  rw [show sSup (values k n) = q from hq.csSup_eq, Real.norm_eq_abs,
    show q / (n : ℝ) ^ 2 - leading k = (q - leading k * n ^ 2) / n ^ 2 by field_simp, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2), div_le_div_iff₀ (by positivity) hn0]
  nlinarith

end PolygonHulls
