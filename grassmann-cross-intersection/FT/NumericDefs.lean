module

public import FT.Basic

@[expose] public section

/-! Rectangular projection parameters. -/

noncomputable section
namespace FT.Numeric
open Real

def density (q : ℝ) (n d : ℕ) := qnum q (n-d)/qnum q n
def odds (q : ℝ) (n d : ℕ) := qnum q d / (qnum q n - qnum q d)
def lambdaSq (q : ℝ) (n a b : ℕ) := odds q n a * odds q n b
def baseline (q : ℝ) (n a b : ℕ) := 1 - density q (n-a) b / density q n b
def loss (q : ℝ) (n a b : ℕ) (s δ : ℝ) :=
  √(lambdaSq q n a b * (1-s) * (1-δ) / (s*δ))

theorem density_pos {q : ℝ} {n d : ℕ} (hq : 2 ≤ q) (hd : d < n) :
    0 < density q n d :=
  div_pos (qnum_pos (by linarith) (by omega)) (qnum_pos (by linarith) (by omega))

theorem density_lt {q : ℝ} {n d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (hn : d < n) :
    density q n d < 1/q^d := by
  have hq' : 1 < q := by linarith
  have ht := qnum_add hq' d (n-d)
  rw [Nat.add_sub_of_le hn.le] at ht
  have hp : 0 < q := by linarith
  unfold density
  rw [div_lt_div_iff₀ (qnum_pos hq' (by omega)) (by positivity)]
  linarith [qnum_pos hq' hd]

theorem odds_pos {q : ℝ} {n d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (hn : d < n) :
    0 < odds q n d :=
  div_pos (qnum_pos (by linarith) hd) (sub_pos.mpr (qnum_strictMono (by linarith) hn))

theorem density_half {q : ℝ} {n d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (hn : d < n) :
    density q n d ≤ 1/2 := by
  apply (density_lt hq hd hn).le.trans
  exact one_div_le_one_div_of_le (by norm_num) (hq.trans (le_self_pow₀ (by linarith) (by omega)))

private theorem factor {D Q : ℝ} (hd : 2 ≤ D) (hh : 2 ≤ Q) :
    (D-1)*D*Q^2 ≤ (D*Q-1)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ D*Q by nlinarith) (show 0 ≤ Q-2 by linarith)]

private theorem strong_factor {D Q u : ℝ} (hd : 2 ≤ D) (hh : 4 ≤ Q)
    (hu : u ≤ 1/D) : (D-1)*D*Q^2 ≤ (1-u/2)*(D*Q-1)^2 := by
  have he : 1-u/2 ≥ 1-(1/D)/2 := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  have hd' : 0 < D := by linarith
  have hQ : 0 < Q := by linarith
  field_simp
  linarith only [mul_nonneg (show 0 ≤ D^2*Q by positivity) (show 0 ≤ Q-4 by linarith),
    mul_pos hd' hQ, hd]

private theorem factor_bound {q t : ℝ} {n a b h : ℕ} (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hh : 1 ≤ h) (hn : n = a+b+h)
    (hf : (q^a-1)*q^a*(q^h)^2 ≤ t*(q^a*q^h-1)^2) :
    lambdaSq q n a b * q^(2*h) ≤ t * density q n a * density q n b := by
  let D := q^a
  let E := q^b
  let Q := q^h
  have hp {k : ℕ} (hk : 1 ≤ k) : 2 ≤ q^k :=
    hq.trans (le_self_pow₀ (by linarith) (by omega))
  have hd : 2 ≤ D := hp ha
  have he : 2 ≤ E := hp hb
  have hw : 2 ≤ Q := hp hh
  have hd' : 0 < D := by linarith
  have he' : 0 < E := by linarith
  have hw' : 0 < Q := by linarith
  have hw1 : 0 < D*Q-1 := by nlinarith
  have hw2 : 0 < E*Q-1 := by nlinarith
  have hN : 0 < D*E*Q-1 := by nlinarith [mul_pos he' hw1]
  have ho (k : ℕ) : odds q n k = (q^k-1)/(q^n-q^k) := by
    unfold odds qnum
    rw [← sub_div, sub_sub_sub_cancel_right, div_div_div_cancel_right₀ (by linarith)]
  have hu (k : ℕ) : density q n k = (q^(n-k)-1)/(q^n-1) := by
    unfold density qnum
    rw [div_div_div_cancel_right₀ (by linarith)]
  rw [lambdaSq, ho, ho, hu, hu, show n-a = b+h by omega, show n-b = a+h by omega,
    show q^n = D*E*Q by rw [hn, pow_add, pow_add],
    pow_add, pow_add, mul_comm 2 h, pow_mul]
  change (D-1)/(D*E*Q-D) * ((E-1)/(D*E*Q-E)) * Q^2 ≤
    t * ((E*Q-1)/(D*E*Q-1)) * ((D*Q-1)/(D*E*Q-1))
  rw [show D*E*Q-D = D*(E*Q-1) by ring, show D*E*Q-E = E*(D*Q-1) by ring]
  change (D-1)*D*Q^2 ≤ t*(D*Q-1)^2 at hf
  have hf' := factor he hw
  have hs := mul_le_mul hf hf' (by have : 0 < E-1 := (by linarith); positivity)
    (le_trans (by have : 0 < D-1 := (by linarith); positivity) hf)
  have hstep : (D*E*Q-1)^2 ≤ (D*E*Q)^2 := by nlinarith
  have hstep' := mul_le_mul_of_nonneg_left hstep
    (show 0 ≤ (D-1)*(E-1)*Q^2 by
      have : 0 < D-1 := by linarith
      have : 0 < E-1 := by linarith
      positivity)
  field_simp
  linarith only [hstep', mul_le_mul_of_nonneg_right hs (mul_pos hd' he').le]

/-- Rectangular estimate (4), with at least one dimension to spare. -/
theorem lambdaSq_bound {q : ℝ} {n a b h : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hh : 1 ≤ h) (hn : n = a+b+h) :
    (qnum q a / (qnum q n - qnum q a) * (qnum q b / (qnum q n - qnum q b))) * q^(2*h)
      ≤ (qnum q (n-a)/qnum q n)*(qnum q (n-b)/qnum q n) := by
  simpa only [one_mul] using! factor_bound (t := 1) hq ha hb hh hn
    (by
      rw [one_mul]
      exact factor (hq.trans (le_self_pow₀ (by linarith) (by omega))) (hq.trans (le_self_pow₀ (by linarith) (by omega))))

theorem strong_lambda {q : ℝ} {n a b h : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hh : 2 ≤ h) (hn : n = a+b+h) :
    lambdaSq q n a b * (q^h)^2 ≤ (1-density q n a/2) * density q n a * density q n b := by
  rw [← pow_mul, mul_comm h 2]
  apply factor_bound hq ha hb (by omega) hn
  refine strong_factor (hq.trans (le_self_pow₀ (by linarith) (by omega))) ?_
    (density_lt hq ha (by omega)).le
  calc
    (4:ℝ) = 2^2 := by norm_num
    _ ≤ 2^h := pow_le_pow_right₀ (by norm_num) hh
    _ ≤ q^h := pow_le_pow_left₀ (by norm_num) hq _

theorem density_compl {q : ℝ} {n d : ℕ} (hq : 2 ≤ q) (hd : d < n) :
    1 - density q n d = q^(n-d) * qnum q d / qnum q n := by
  have h := qnum_add (by linarith : 1 < q) (n-d) d
  rw [Nat.sub_add_cancel hd.le] at h
  rw [density, one_sub_div (qnum_pos (by linarith : 1 < q) (by omega : 0 < n)).ne']
  congr 1
  linarith

theorem odds_eq {q : ℝ} {n d : ℕ} (hq : 2 ≤ q) (hd : d ≤ n) :
    odds q n d = qnum q d / (q^d * qnum q (n-d)) := by
  have h := qnum_add (by linarith : 1 < q) d (n-d)
  rw [Nat.add_sub_of_le hd] at h
  unfold odds
  congr 1
  linarith

theorem baseline_eq {q : ℝ} {n a b h : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hh : 1 ≤ h) (hn : n = a+b+h) :
    baseline q n a b = q^h * qnum q a * qnum q b / (qnum q (n-a)*qnum q (n-b)) := by
  have hq' : 1 < q := by linarith
  have h1 := qnum_pos hq' (by omega : 0 < n-a)
  have h2 := qnum_pos hq' (by omega : 0 < n-b)
  have h3 := qnum_pos hq' (by omega : 0 < n)
  rw [baseline, density, density, show n-a-b=h by omega]
  field_simp
  rw [show n-a=b+h by omega, show n-b=a+h by omega]
  unfold qnum
  rw [hn, pow_add, pow_add, pow_add, pow_add]
  have : q-1 ≠ 0 := by linarith
  field_simp
  ring

theorem baseline_pos {q : ℝ} {n a b h : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hh : 1 ≤ h) (hn : n = a+b+h) : 0 < baseline q n a b := by
  have hq' : 1 < q := by linarith
  rw [baseline_eq hq ha hb hh hn]
  exact div_pos (mul_pos (mul_pos (pow_pos (by linarith) _) (qnum_pos hq' ha)) (qnum_pos hq' hb))
    (mul_pos (qnum_pos hq' (by omega)) (qnum_pos hq' (by omega)))

theorem baseline_lt {q : ℝ} {n a b : ℕ} (hq : 2 ≤ q) (hn : a+b < n) :
    baseline q n a b < 1 :=
  sub_lt_self _ (div_pos (density_pos hq (by omega)) (density_pos hq (by omega)))

theorem baseline_sq {q : ℝ} {n a b h : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hh : 1 ≤ h) (hn : n = a+b+h) :
    baseline q n a b ^ 2 * (density q n a * density q n b) =
    lambdaSq q n a b * (1-density q n a)*(1-density q n b) := by
  have hq' : 1 < q := by linarith
  have h1 := qnum_pos hq' (by omega : 0 < n-a)
  have h2 := qnum_pos hq' (by omega : 0 < n-b)
  have h3 := qnum_pos hq' (by omega : 0 < n)
  have h4 : 0 < q := by linarith
  rw [baseline_eq hq ha hb hh hn, lambdaSq, odds_eq hq (by omega), odds_eq hq (by omega),
    density_compl hq (by omega), density_compl hq (by omega), density, density]
  field_simp
  rw [show n-a=b+h by omega, show n-b=a+h by omega, pow_add, pow_add]
  ring

theorem baseline_rel {q : ℝ} {n a b h : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hh : 1 ≤ h) (hn : n = a+b+h) :
    baseline q n a b * (q^h-1) < (1-baseline q n a b)*(1-density q n a) := by
  have hq' : 1 < q := by linarith
  have h1 := qnum_pos hq' (by omega : 0 < n-a)
  have h2 := qnum_pos hq' (by omega : 0 < n-b)
  have h3 := qnum_pos hq' (by omega : 0 < n)
  have h4 : 0 < q := by linarith
  have h5 := qnum_pos hq' ha
  have h6 := qnum_pos hq' hh
  rw [baseline_eq hq ha hb hh hn, density_compl hq (by omega),
    ← baseline_eq hq ha hb hh hn, show 1-baseline q n a b = density q (n-a) b / density q n b from sub_sub_cancel 1 _]
  rw [baseline_eq hq ha hb hh hn, density, density, show n-a-b=h by omega]
  field_simp
  rw [show n-a=b+h by omega, pow_add]
  have he : qnum q b * (q^h - 1) = (q^b-1)*qnum q h := by unfold qnum; ring
  linarith only [congrArg (· * q^h) he, mul_pos h6 (pow_pos h4 h)]

theorem baseline_mul {q : ℝ} {n a b : ℕ} (hq : 2 ≤ q) (hn : b < n) :
    density q n b * (1-baseline q n a b) = density q (n-a) b := by
  rw [baseline, sub_sub_cancel, mul_div_cancel₀ _ (density_pos hq hn).ne']

theorem loss_sq {q s δ : ℝ} {n a b : ℕ} (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : a+b < n)
    (hs : 0 < s ∧ s < 1) (hd : 0 < δ ∧ δ ≤ 1) :
    (loss q n a b s δ)^2 = lambdaSq q n a b * (1-s) * (1-δ) / (s*δ) := by
  have h := mul_pos (odds_pos hq ha (by omega : a < n)) (odds_pos hq hb (by omega : b < n))
  exact sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg h.le (sub_nonneg.mpr hs.2.le))
    (sub_nonneg.mpr hd.2)) (mul_pos hs.1 hd.1).le)

theorem loss_var {q s δ : ℝ} {n a b : ℕ} (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : a+b < n)
    (hs : 0 < s ∧ s < 1) (hd : 0 < δ ∧ δ ≤ 1) :
    (δ * loss q n a b s δ)^2 * s / (1-s) = lambdaSq q n a b * δ * (1-δ) := by
  have h1 := hs.1
  have h2 := hd.1
  have h3 := sub_pos.mpr hs.2
  rw [mul_pow, loss_sq hq ha hb hn hs hd]
  field_simp

end FT.Numeric
