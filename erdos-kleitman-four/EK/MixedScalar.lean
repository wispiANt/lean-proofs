module

public import Mathlib.Tactic

@[expose] public section


/-! Scalar part of the corrected mixed-layer estimate. The denominator of each
factor in the signed multiplier uses the complement of the *upper* layer. -/
noncomputable section
namespace EK.MixedScalar

open Finset

def q (N L : ℝ) := L / (N - L)
def q₂ (N L : ℝ) := q N L * ((L - 1) / (N - L - 1))
def shift (N L : ℝ) := (q N L - q₂ N L) / 2
def radius (N L : ℝ) := (q N L + q₂ N L) / 2
def bound (N l L : ℝ) := radius N L * Real.sqrt (l * (N - L) / (L * (N - l)))

def ratio (N L : ℝ) (i : ℕ) :=
  ∏ j ∈ range i, (-((L - j) / (N - L - j)))

theorem ratio_bounds {N L : ℝ} (hL : 1 ≤ L) (hN : 2 * L < N)
    {i : ℕ} (hi : 1 ≤ i) (hiL : (i : ℝ) ≤ L) :
    -q N L ≤ ratio N L i ∧ ratio N L i ≤ q₂ N L := by
  have hq : 0 ≤ q N L := div_nonneg (by linarith) (by linarith)
  have h₂ : 0 ≤ q₂ N L := mul_nonneg hq (div_nonneg (by linarith) (by linarith))
  induction i, hi using Nat.le_induction with
  | base =>
    have e : ratio N L 1 = -q N L := by simp [ratio, q]
    rw [e]
    exact ⟨le_rfl, by linarith⟩
  | succ i hi ih =>
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hi'' : (i : ℝ) ≤ L := by push_cast at hiL; linarith
    obtain ⟨lo, up⟩ := ih hi''
    let f := (L - i) / (N - L - i)
    have hf : 0 ≤ f := div_nonneg (by linarith) (by linarith)
    have hf' : f ≤ (L - 1) / (N - L - 1) := by
      apply (div_le_div_iff₀ (by linarith : 0 < N - L - (i : ℝ)) (by linarith)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hi') (sub_nonneg.mpr hN.le)]
    have hc : (L - 1) / (N - L - 1) ≤ 1 := by
      exact (div_le_one (by linarith)).2 (by linarith)
    have h₂' : q₂ N L ≤ q N L := mul_le_of_le_one_right hq hc
    rw [show ratio N L (i + 1) = ratio N L i * -f from prod_range_succ _ _]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right (up.trans h₂') hf,
        mul_le_of_le_one_right hq (hf'.trans hc)]
    · unfold q₂
      nlinarith [mul_le_mul_of_nonneg_right lo hf, mul_le_mul_of_nonneg_left hf' hq]

theorem shifted_ratio {N L : ℝ} (hL : 1 ≤ L) (hN : 2 * L < N)
    {i : ℕ} (hi : 1 ≤ i) (hiL : (i : ℝ) ≤ L) :
    |ratio N L i + shift N L| ≤ radius N L := by
  obtain ⟨lo, up⟩ := ratio_bounds hL hN hi hiL
  unfold shift radius
  rw [abs_le]
  constructor <;> linarith

/-- Squared norm of a step from level j to level j+1 on degree i. -/
def stepSq (N i j : ℝ) := (j + 1 - i) / (j + 1) * ((N - j - i) / (N - j))

theorem inclusion_sq {N l i : ℝ} (hi : 1 ≤ i) (hil : i ≤ l)
    (d : ℕ) (hN : 2 * (l + d) < N) :
    (∏ j ∈ range d, stepSq N i (l + j)) ≤
      l * (N - (l + d)) / ((l + d) * (N - l)) := by
  have hl : 0 < l := by linarith
  have hNl : 0 < N - l := by linarith [Nat.cast_nonneg (α := ℝ) d]
  induction d with
  | zero => simp [div_self (mul_pos hl hNl).ne']
  | succ d ih =>
    push_cast at hN ⊢
    let j := l + (d : ℝ)
    have hj : l ≤ j := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hj' : 2 * (j + 1) < N := by unfold j; linarith
    have hj0 : 0 < j := by linarith
    have hNj : 0 < N - j := by linarith
    have hs : 0 ≤ stepSq N i j :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) hNj.le)
    have hs' : stepSq N i j ≤ stepSq N 1 j :=
      mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by linarith))
        (div_le_div_of_nonneg_right (by linarith) hNj.le)
        (div_nonneg (by linarith) hNj.le) (div_nonneg (by linarith) (by linarith))
    rw [prod_range_succ, ← add_assoc l (d : ℝ) 1]
    refine (mul_le_mul (ih (by linarith)) hs' hs
      (div_nonneg (mul_nonneg hl.le hNj.le) (mul_nonneg hj0.le hNl.le))).trans ?_
    change l * (N - j) / (j * (N - l)) * stepSq N 1 j ≤
      l * (N - (j + 1)) / ((j + 1) * (N - l))
    apply le_of_eq
    unfold stepSq
    field_simp
    ring

theorem mixed_degree {N l : ℝ} {i : ℕ} (hi : 1 ≤ i) (hil : (i : ℝ) ≤ l)
    (d : ℕ) (hN : 2 * (l + d) < N) :
    |ratio N (l + d) i + shift N (l + d)| *
      Real.sqrt (∏ j ∈ range d, stepSq N i (l + j)) ≤ bound N l (l + d) := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hiL := hil.trans (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) d))
  have hr := shifted_ratio (hi'.trans hiL) hN hi hiL
  exact mul_le_mul hr (Real.sqrt_le_sqrt (inclusion_sq hi' hil d hN))
    (Real.sqrt_nonneg _) ((abs_nonneg _).trans hr)

theorem gap_three {k : ℝ} (hk : 4 ≤ k) :
    shift (4*k+1) (k+1) ≤ 1/6 ∧ bound (4*k+1) (k-2) (k+1) ≤ 2/9 := by
  have hk0 : 0 < k := by linarith
  have h1 : 0 < 3*k - 1 := by linarith
  have h2 : 0 < k - 2 := by linarith
  have h3 : 0 < 3*k + 3 := by linarith
  have h4 : 0 < k*3 - 1 := by linarith
  unfold shift bound radius q₂ q
  rw [show 4*k+1-(k+1) = 3*k by ring, show k+1-1 = k by ring,
      show 4*k+1-(k-2) = 3*k+3 by ring]
  constructor
  · field_simp
    nlinarith [mul_nonneg hk0.le (sub_nonneg.mpr hk)]
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ = (4*k-1)^2 * (k-2) / (36*k*(3*k-1)^2) := by field_simp; ring
      _ ≤ (2/9 : ℝ)^2 := by
        field_simp
        nlinarith [mul_nonneg hk0.le (sub_nonneg.mpr hk)]

/-- The scalar consequence of pairing the centered estimate with the
indicator of the lower family. -/
theorem gap_test {k h b : ℝ} (hk : 4 ≤ k) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (ht : h * (1/3 - (1 + shift (4*k+1) (k+1)) * b) ≤
      bound (4*k+1) (k-2) (k+1) * Real.sqrt (h*b)) :
    h * (1/3 - 7/6*b) ≤ 2/9 * Real.sqrt (h*b) := by
  obtain ⟨ha, hc⟩ := gap_three hk
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hh)
    (ht.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)))
  nlinarith [mul_le_mul_of_nonneg_right ha hb]

theorem density_loss {h b cap loss : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hc : b ≤ cap)
    (hp : 0 < 1/3 - 7/6*cap)
    (hs : (2/9)^2 < loss * (1/3 - 7/6*cap)^2)
    (ht : h * (1/3 - 7/6*b) ≤ 2/9 * Real.sqrt (h*b)) :
    h = 0 ∨ h < loss*b := by
  rcases hh.eq_or_lt with he | hh'
  · exact Or.inl he.symm
  right
  have ht' : h * (1/3 - 7/6*cap) ≤ 2/9 * Real.sqrt (h*b) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hh) ht
  have hs' := pow_le_pow_left₀ (mul_nonneg hh hp.le) ht' 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hh hb)] at hs'
  have hcancel : h * (1/3 - 7/6*cap)^2 ≤ (2/9)^2 * b := by
    apply le_of_mul_le_mul_left _ hh'
    linarith
  have hb' : 0 < b := by
    by_contra! hn
    exact (mul_pos hh' (pow_pos hp 2)).not_ge
      (hcancel.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn))
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (1/3 - 7/6*cap))
  exact hcancel.trans_lt ((mul_lt_mul_of_pos_right hs hb').trans_eq (by ring))

theorem density_large {h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hc : b ≤ 1/20)
    (ht : h * (1/3 - 7/6*b) ≤ 2/9 * Real.sqrt (h*b)) :
    h = 0 ∨ h < 67/100*b :=
  density_loss hh hb hc (by norm_num) (by norm_num) ht

theorem density_aux {h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hc : b ≤ 62/1000)
    (ht : h * (1/3 - 7/6*b) ≤ 2/9 * Real.sqrt (h*b)) :
    h = 0 ∨ h < 3/4*b :=
  density_loss hh hb hc (by norm_num) (by norm_num) ht

/-- Identify the signed multiplier with the falling-factorial ratio. -/
theorem ratio_eq {N L i : ℕ} (hi : i ≤ L) (hN : 2 * L ≤ N) :
    ratio N L i =
      (-1 : ℝ)^i * (L.descFactorial i : ℝ) / ((N-L).descFactorial i : ℝ) := by
  induction i with
  | zero => simp [ratio]
  | succ i ih =>
    rw [show ratio N L (i + 1) = ratio N L i * -(((L : ℝ) - i) / (N - (L : ℝ) - i))
          by simp only [ratio, prod_range_succ],
        ih (by omega), pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : i ≤ L),
        Nat.cast_sub (by omega : i ≤ N - L), Nat.cast_sub (by omega : L ≤ N)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- Pass from an estimate on the centered pairing to the simplified density
test. Here p is the uncentered pairing, bounded below by the partition count. -/
theorem centered_test {k h b p : ℝ} (hk : 4 ≤ k) (hh : 0 ≤ h)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hp : h/3 ≤ p)
    (ht : |p - (1 + shift (4*k+1) (k+1))*h*b| ≤
      bound (4*k+1) (k-2) (k+1) * Real.sqrt (h*(1-h)*(b*(1-b)))) :
    h * (1/3 - 7/6*b) ≤ 2/9 * Real.sqrt (h*b) := by
  obtain ⟨ha, hc⟩ := gap_three hk
  have hv : h*(1-h)*(b*(1-b)) ≤ h*b := by
    exact mul_le_mul (mul_le_of_le_one_right hh (by linarith))
      (mul_le_of_le_one_right hb (by linarith)) (mul_nonneg hb (by linarith)) hh
  have hs := mul_le_mul hc (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _) (by norm_num)
  refine le_trans ?_ (((le_abs_self _).trans ht).trans hs)
  linarith [mul_le_mul_of_nonneg_right ha (mul_nonneg hh hb)]

/-- Combine independent degree estimates. The operator proof must supply a
decomposition into orthogonal components of lengths x and y, together with
the one-step inclusion formula encoded by hstep. -/
theorem mixed_sum_sq {N l : ℝ} (d : ℕ) (hN : 2 * (l + d) < N)
    (s : Finset ℕ) (hs : ∀ i ∈ s, 1 ≤ i ∧ (i : ℝ) ≤ l)
    (x y : ℕ → ℝ)
    (hstep : ∀ i ∈ s, |y i| ≤
      Real.sqrt (∏ j ∈ range d, stepSq N i (l + j)) * |x i|) :
    ∑ i ∈ s, ((ratio N (l+d) i + shift N (l+d)) * y i)^2 ≤
      (bound N l (l+d))^2 * ∑ i ∈ s, (x i)^2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hlo, hup⟩ := hs i hi
  have hm := mul_le_mul_of_nonneg_right (mixed_degree hlo hup d hN) (abs_nonneg (x i))
  rw [mul_assoc] at hm
  have h := (mul_le_mul_of_nonneg_left (hstep i hi)
    (abs_nonneg (ratio N (l+d) i + shift N (l+d)))).trans hm
  rw [← abs_mul] at h
  simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

end EK.MixedScalar
