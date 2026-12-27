module
public import OneSixteenth.Trig

@[expose] public section

/-! Compose twelve small rotations once, then step directly between samples.
The rounding bound follows the argument of near2_step in Trig. -/
namespace FangHuang
open Real

theorem near2_stride {c s x y : ℤ} {θ φ ε : ℝ} (hε : ε ≤ 1/1000) (h : Near2 x y θ ε)
    (hr0 : Near2 c s φ (792/10^12)) :
    Near2 (rx c s x y) (ry c s x y) (θ + φ) (ε + 795/10^12) := by
  unfold Near2 at *
  set z : ℂ := ⟨(x:ℝ)/10^12, (y:ℝ)/10^12⟩ with hz
  set r : ℂ := ⟨(c:ℝ)/10^12, (s:ℝ)/10^12⟩ with hr
  have e1 : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have e2 : ‖Complex.exp (φ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hz2 : ‖z‖ ≤ 1001/1000 := by
    calc ‖z‖ = ‖(z - Complex.exp (θ * Complex.I)) + Complex.exp (θ * Complex.I)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1001/1000 := by rw [e1]; linarith
  have hrr : ‖r - Complex.exp (φ * Complex.I)‖ ≤ 792/10^12 := hr0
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

def rotate (k : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1000000000000, 0)
  | n+1 =>
    let p := rotate k n
    (rx (cosC k) (sinC k) p.1 p.2, ry (cosC k) (sinC k) p.1 p.2)

theorem rotate_spec (k : ℕ) (h1 : 1 ≤ k) (h6 : k ≤ 6) (n : ℕ) (hn : n ≤ 12) :
    Near2 (rotate k n).1 (rotate k n).2 (n * ang k) (n * (66/10^12)) := by
  induction n with
  | zero => simpa [rotate] using near2_zero
  | succ n ih =>
    have hm : (n:ℝ) ≤ 12 := by exact_mod_cast (show n ≤ 12 by omega)
    have h := near2_step (by nlinarith) (ih (by omega)) (const_ok k h1 h6).1 (const_ok k h1 h6).2
    simp only [rotate, Nat.cast_succ, add_mul, one_mul]
    exact h

def jumps (c s : ℤ) : ℕ → ℤ → ℤ → List ℤ
  | 0, _, _ => []
  | n+1, x, y => x :: fZ (rx c s x y) fun x' => fZ (ry c s x y) fun y' => jumps c s n x' y'

theorem jumps_spec (c s : ℤ) (φ : ℝ) (hr : Near2 c s φ (792/10^12)) :
    ∀ (n m : ℕ) (x y : ℤ), m + n ≤ 385 → Near2 x y (m * φ) (m * (795/10^12)) →
      ∀ (i : ℕ) (z : ℤ), (jumps c s n x y)[i]? = some z →
        |(z:ℝ)/10^12 - cos (((m:ℝ) + i) * φ)| ≤ 31/10^8 := by
  intro n
  induction n with
  | zero => intro m x y _ _ i z h; simp [jumps] at h
  | succ n ih =>
    intro m x y hm hN i z h
    have hmr : (m:ℝ) ≤ 384 := by exact_mod_cast (show m ≤ 384 by omega)
    rw [jumps] at h
    simp only [fZ_eq] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst z
      simp only [Nat.cast_zero, add_zero]
      exact (near2_re hN).trans (by nlinarith)
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      have hN' := near2_stride (by nlinarith) hN hr
      have hstep : Near2 (rx c s x y) (ry c s x y) (((m+1:ℕ):ℝ)*φ)
          (((m+1:ℕ):ℝ)*(795/10^12)) := by
        simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hN'
      have e := ih (m+1) _ _ (by omega) hstep i z h
      push_cast at e ⊢
      rwa [show (m:ℝ) + (i+1) = m + 1 + i by ring]

def cosGrid (k : ℕ) : List ℤ :=
  let p := rotate k 12
  jumps p.1 p.2 385 1000000000000 0

theorem cosGrid_spec (k : ℕ) (h1 : 1 ≤ k) (h6 : k ≤ 6) (i : ℕ) (z : ℤ) (h : (cosGrid k)[i]? = some z) :
    |(z:ℝ)/10^12 - cos (k * π * (i/128) / 3)| ≤ 31/10^8 := by
  have hr : Near2 (rotate k 12).1 (rotate k 12).2 (12 * ang k) (792/10^12) := by
    convert rotate_spec k h1 h6 12 (by omega) using 1; norm_num
  have e := jumps_spec _ _ _ hr 385 0 _ _ (by norm_num) (by simpa using near2_zero) i z h
  rw [show (((0:ℕ):ℝ) + i) * (12 * ang k) = k * π * (i/128) / 3 by unfold ang; push_cast; ring] at e
  exact e

end FangHuang
