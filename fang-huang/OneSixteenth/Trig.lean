module
public import Mathlib

@[expose] public section


/-! Kernel-checked upper bounds for `|cos (k π a / 3)|` on a grid of `a`, by rounded rotations. -/
namespace FangHuang
open Real

def fN {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

theorem fN_eq {α : Type} (n : ℕ) (f : ℕ → α) : fN n f = f n := by cases n <;> rfl

def fZ {α : Type} (z : ℤ) (f : ℤ → α) : α :=
  match z with
  | .ofNat n => fN n fun n => f (.ofNat n)
  | .negSucc n => fN n fun n => f (.negSucc n)

theorem fZ_eq {α : Type} (z : ℤ) (f : ℤ → α) : fZ z f = f z := by
  cases z <;> simp only [fZ, fN_eq]

/-- Rounded rotation at scale `10^12`. -/
def rx (c s x y : ℤ) : ℤ := (x*c - y*s) / 1000000000000
def ry (c s x y : ℤ) : ℤ := (x*s + y*c) / 1000000000000

/-- `x, y` approximate `cos θ, sin θ` within `ε`. -/
def Near2 (x y : ℤ) (θ ε : ℝ) : Prop :=
  ‖(⟨(x:ℝ)/10^12, (y:ℝ)/10^12⟩ : ℂ) - Complex.exp (θ * Complex.I)‖ ≤ ε

theorem near2_re {x y : ℤ} {θ ε : ℝ} (h : Near2 x y θ ε) : |(x:ℝ)/10^12 - cos θ| ≤ ε := by
  have := Complex.abs_re_le_norm ((⟨(x:ℝ)/10^12, (y:ℝ)/10^12⟩ : ℂ) - Complex.exp (θ * Complex.I))
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re] at this
  exact this.trans h

theorem near2_zero : Near2 1000000000000 0 0 0 := by
  unfold Near2
  have : (⟨((1000000000000:ℤ):ℝ)/10^12, ((0:ℤ):ℝ)/10^12⟩ : ℂ) = 1 := by
    apply Complex.ext <;> norm_num
  rw [this]; simp

theorem norm_le_two {z : ℂ} {a : ℝ} (h1 : |z.re| ≤ a) (h2 : |z.im| ≤ a) : ‖z‖ ≤ 2*a :=
  (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)

theorem div_err (a : ℤ) : |((a / 1000000000000 : ℤ) : ℝ) - (a:ℝ)/10^12| ≤ 1 := by
  have h1 := Int.ediv_mul_le a (show (1000000000000:ℤ) ≠ 0 by norm_num)
  have h2 := Int.lt_ediv_add_one_mul_self a (show (0:ℤ) < 1000000000000 by norm_num)
  have h1' : ((a / 1000000000000 : ℤ) : ℝ) * 1000000000000 ≤ a := by exact_mod_cast h1
  have h2' : (a:ℝ) < (((a / 1000000000000 : ℤ) : ℝ) + 1) * 1000000000000 := by exact_mod_cast h2
  have e : (10:ℝ)^12 = 1000000000000 := by norm_num
  have k1 : (a:ℝ)/10^12 < ((a / 1000000000000 : ℤ) : ℝ) + 1 := by rw [e, div_lt_iff₀ (by norm_num)]; linarith
  have k2 : ((a / 1000000000000 : ℤ) : ℝ) ≤ (a:ℝ)/10^12 := by rw [e, le_div_iff₀ (by norm_num)]; linarith
  rw [abs_le]; constructor <;> linarith

theorem near2_step {c s x y : ℤ} {θ φ ε : ℝ} (hε : ε ≤ 1) (h : Near2 x y θ ε)
    (hc : |(c:ℝ)/10^12 - cos φ| ≤ 16/10^12) (hs : |(s:ℝ)/10^12 - sin φ| ≤ 16/10^12) :
    Near2 (rx c s x y) (ry c s x y) (θ + φ) (ε + 66/10^12) := by
  unfold Near2 at *
  set z : ℂ := ⟨(x:ℝ)/10^12, (y:ℝ)/10^12⟩ with hz
  set r : ℂ := ⟨(c:ℝ)/10^12, (s:ℝ)/10^12⟩ with hr
  have e1 : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have e2 : ‖Complex.exp (φ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hz2 : ‖z‖ ≤ 2 := by
    calc ‖z‖ = ‖(z - Complex.exp (θ * Complex.I)) + Complex.exp (θ * Complex.I)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ 2 := by rw [e1]; linarith
  have hrr : ‖r - Complex.exp (φ * Complex.I)‖ ≤ 2*(16/10^12) := by
    apply norm_le_two
    · rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re]; exact hc
    · rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im]; exact hs
  have hfl : ‖(⟨(rx c s x y:ℝ)/10^12, (ry c s x y:ℝ)/10^12⟩ : ℂ) - z*r‖ ≤ 2*(1/10^12) := by
    apply norm_le_two
    · have := div_err (x*c - y*s)
      rw [Complex.sub_re, Complex.mul_re]
      simp only [hz, hr, rx]
      push_cast at this ⊢
      have e : ((((x:ℤ)*c - y*s) / 1000000000000 : ℤ):ℝ)/10^12 - ((x:ℝ)/10^12*((c:ℝ)/10^12) - (y:ℝ)/10^12*((s:ℝ)/10^12))
        = (((((x:ℤ)*c - y*s) / 1000000000000 : ℤ):ℝ) - ((x:ℝ)*c - y*s)/10^12)/10^12 := by ring
      rw [e, abs_div, abs_of_pos (show (0:ℝ) < 10^12 by norm_num)]
      exact div_le_div_of_nonneg_right this (by norm_num)
    · have := div_err (x*s + y*c)
      rw [Complex.sub_im, Complex.mul_im]
      simp only [hz, hr, ry]
      push_cast at this ⊢
      have e : ((((x:ℤ)*s + y*c) / 1000000000000 : ℤ):ℝ)/10^12 - ((x:ℝ)/10^12*((s:ℝ)/10^12) + (y:ℝ)/10^12*((c:ℝ)/10^12))
        = (((((x:ℤ)*s + y*c) / 1000000000000 : ℤ):ℝ) - ((x:ℝ)*s + y*c)/10^12)/10^12 := by ring
      rw [e, abs_div, abs_of_pos (show (0:ℝ) < 10^12 by norm_num)]
      exact div_le_div_of_nonneg_right this (by norm_num)
  have hexp : Complex.exp (((θ + φ : ℝ):ℂ) * Complex.I) =
      Complex.exp (θ * Complex.I) * Complex.exp (φ * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  have split : (⟨(rx c s x y:ℝ)/10^12, (ry c s x y:ℝ)/10^12⟩ : ℂ) - Complex.exp (θ * Complex.I) * Complex.exp (φ * Complex.I)
      = ((⟨(rx c s x y:ℝ)/10^12, (ry c s x y:ℝ)/10^12⟩ : ℂ) - z*r) + z*(r - Complex.exp (φ * Complex.I))
        + (z - Complex.exp (θ * Complex.I)) * Complex.exp (φ * Complex.I) := by ring
  rw [split]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, e2, mul_one]
  have := mul_le_mul hz2 hrr (norm_nonneg _) (by norm_num)
  linarith

theorem cos_le_quartic (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : cos x ≤ 1 - x^2/2 + x^4/24 := by
  have e : cos x = 1 - 2 * sin (x/2)^2 := by
    have h := cos_two_mul (x/2)
    have h2 := sin_sq_add_cos_sq (x/2)
    rw [show 2 * (x/2) = x by ring] at h
    linarith
  have s1 := sin_ge_sub_cube (show 0 ≤ x/2 by linarith)
  have s0 : 0 ≤ x/2 - (x/2)^3/6 := by
    have : x^2 ≤ 1 := by nlinarith
    nlinarith
  have s2 : (x/2 - (x/2)^3/6)^2 ≤ sin (x/2)^2 := pow_le_pow_left₀ s0 s1 2
  rw [e]
  nlinarith [pow_nonneg h0 6]

/-- The rotation angle for frequency `k`. -/
noncomputable def ang (k : ℕ) : ℝ := k * π / 4608

def cosC : ℕ → ℤ
  | 1 => 999999767595 | 2 => 999999070382 | 3 => 999997908359
  | 4 => 999996281528 | 5 => 999994189889 | _ => 999991633444
def sinC : ℕ → ℤ
  | 1 => 681769186 | 2 => 1363538056 | 3 => 2045306291
  | 4 => 2727073576 | 5 => 3408839593 | _ => 4090604026

theorem const_ok (k : ℕ) (h1 : 1 ≤ k) (h6 : k ≤ 6) :
    |(cosC k:ℝ)/10^12 - cos (ang k)| ≤ 16/10^12 ∧ |(sinC k:ℝ)/10^12 - sin (ang k)| ≤ 16/10^12 := by
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  have hx : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → |ang k| ≤ 1 ∧ |ang k|^4 * (5/96) ≤ 15/10^12 ∧ |ang k|^5 / 100 ≤ 15/10^12 := by
    intro k h1 h6
    have h1' : (1:ℝ) ≤ k := by exact_mod_cast h1
    have h6' : (k:ℝ) ≤ 6 := by exact_mod_cast h6
    have a0 : 0 ≤ ang k := by unfold ang; positivity
    have a1 : ang k ≤ 41/10000 := by
      unfold ang
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    rw [abs_of_nonneg a0]
    refine ⟨by linarith, ?_, ?_⟩
    · have := pow_le_pow_left₀ a0 a1 4
      norm_num at this ⊢; linarith
    · have := pow_le_pow_left₀ a0 a1 5
      norm_num at this ⊢; linarith
  obtain ⟨a, b, b'⟩ := hx k h1 h6
  have c2 := (Real.sin_bound a).trans b'
  rw [abs_le] at c2
  have a0 : 0 ≤ ang k := by unfold ang; positivity
  have cl := one_sub_sq_div_two_le_cos (x := ang k)
  have cu := cos_le_quartic (ang k) a0 (by rw [abs_of_nonneg a0] at a; exact a)
  have a4 : ang k ^ 4 / 24 ≤ 12/10^12 := by
    have := b; rw [abs_of_nonneg a0] at this; nlinarith
  have key : (-(1/10^12) ≤ (cosC k:ℝ)/10^12 - (1 - ang k^2/2) ∧ (cosC k:ℝ)/10^12 - (1 - ang k^2/2) ≤ 13/10^12) ∧ |(sinC k:ℝ)/10^12 - (ang k - ang k^3/6)| ≤ 1/10^12 := by
    set d : ℝ := π - 3.14159265358979323846 with hd
    have d0 : 0 ≤ d := by rw [hd]; linarith
    have d1 : d ≤ 1/10^20 := by rw [hd]; norm_num at p2 ⊢; linarith
    have hpi : π = 3.14159265358979323846 + d := by rw [hd]; ring
    have d2 : d^2 ≤ 1/10^20 := by nlinarith
    have d3 : d^3 ≤ 1/10^20 := by nlinarith [pow_nonneg d0 2]
    have d20 : 0 ≤ d^2 := by positivity
    have d30 : 0 ≤ d^3 := by positivity
    unfold ang
    rw [hpi]
    interval_cases k <;> simp only [cosC, sinC] <;> push_cast <;>
      refine ⟨⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> ring_nf <;> norm_num <;> linarith
  obtain ⟨k1, k2⟩ := key
  rw [abs_le] at k2
  constructor <;> rw [abs_le] <;> constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, c2.1, c2.2]

/-- Between two close angles the cosine is controlled by the endpoint values. -/
theorem cos_between {s t θ A : ℝ} (hs : s ≤ θ) (ht : θ ≤ t) (hst : t - s ≤ 1/200) (h0 : s < t)
    (hA : |cos s| ≤ A) (hB : |cos t| ≤ A) : |cos θ| ≤ A * (1 + 5/10^6) := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hp := pi_gt_three
  have id : sin (t - s) * cos θ = sin (t-θ) * cos s + sin (θ-s) * cos t := by
    simp only [sin_sub]
    have := sin_sq_add_cos_sq θ
    ring_nf
  have s1 : 0 ≤ sin (t-θ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s2 : 0 ≤ sin (θ-s) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s3 : 0 < sin (t-s) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have b : |sin (t-s) * cos θ| ≤ (sin (t-θ) + sin (θ-s)) * A := by
    rw [id]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg s1, abs_of_nonneg s2, add_mul]
    gcongr
  rw [abs_mul, abs_of_pos s3] at b
  have c : sin (t-θ) + sin (θ-s) ≤ t - s := by linarith [sin_le (show 0 ≤ t-θ by linarith), sin_le (show 0 ≤ θ-s by linarith)]
  have d : (t-s) * (1 - 1/240000) ≤ sin (t-s) := by
    have := sin_gt_sub_cube (show 0 < t-s by linarith)
    refine le_trans ?_ this.le
    have h2 : (t-s)^2 ≤ (1/200)^2 := pow_le_pow_left₀ (by linarith) hst 2
    have : (t-s)*(t-s)^2 ≤ (t-s)*(1/200)^2 := mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith
  have f : (t-s) * |cos θ| ≤ (t-s) * (A * (1+5/10^6)) := by
    have g1 : (t-s) * (1 - 1/240000) * |cos θ| ≤ (t-s) * A :=
      (mul_le_mul_of_nonneg_right d (abs_nonneg _)).trans (b.trans (mul_le_mul_of_nonneg_right c A0))
    have g2 : 0 ≤ (t-s) * |cos θ| := mul_nonneg (by linarith) (abs_nonneg _)
    have g3 : |cos θ| ≤ 1 := abs_cos_le_one θ
    nlinarith
  exact le_of_mul_le_mul_left f (by linarith)

end FangHuang
