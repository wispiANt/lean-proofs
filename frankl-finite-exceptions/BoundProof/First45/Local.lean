module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset
namespace First45

/-- `log C(M, a)` -/
noncomputable def lc (M a : ℕ) : ℝ := Real.log (M.choose a)

theorem exp_lc {M a : ℕ} (h : a ≤ M) : Real.exp (lc M a) = M.choose a :=
  Real.exp_log (by exact_mod_cast Nat.choose_pos h)

theorem lc_up {M a : ℕ} (h : a ≤ M) : lc (M+1) a - lc M a = Real.log ((M+1)/(M+1-a)) := by
  have h1 : (0:ℝ) < M.choose a := by exact_mod_cast Nat.choose_pos h
  have h2 : (0:ℝ) < (M+1).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have h3 := Nat.choose_mul_succ_eq M a
  have h4 : (M.choose a : ℝ) * (M+1) = (M+1).choose a * (M+1-a) := by
    have : ((M.choose a * (M+1) : ℕ) : ℝ) = (((M+1).choose a * (M+1-a) : ℕ) : ℝ) := by rw [h3]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this; push_cast at this; exact this
  have h5' : (a:ℝ) ≤ M := by exact_mod_cast h
  have h5 : (0:ℝ) < M + 1 - a := by linarith
  unfold lc
  rw [← Real.log_div h2.ne' h1.ne']
  congr 1
  rw [div_eq_div_iff h1.ne' h5.ne']; linarith

theorem lc_right {M a : ℕ} (h : a + 1 ≤ M) : lc M (a+1) - lc M a = Real.log ((M-a)/(a+1)) := by
  have h1 : (0:ℝ) < M.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have h2 : (0:ℝ) < M.choose (a+1) := by exact_mod_cast Nat.choose_pos h
  have h3 := Nat.choose_succ_right_eq M a
  have h4 : (M.choose (a+1) : ℝ) * (a+1) = M.choose a * (M-a) := by
    have : ((M.choose (a+1) * (a+1) : ℕ) : ℝ) = ((M.choose a * (M-a) : ℕ) : ℝ) := by rw [h3]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this; push_cast at this; exact this
  unfold lc
  rw [← Real.log_div h2.ne' h1.ne']
  congr 1
  rw [div_eq_div_iff h1.ne' (by positivity)]; linarith

/-- almost constant steps -/
theorem steps {f : ℕ → ℝ} {s ε : ℝ} {lo hi : ℕ} (h : ∀ k, lo ≤ k → k < hi → |f (k+1) - f k - s| ≤ ε) (p q : ℕ)
    (hp : lo ≤ p) (hpq : p ≤ q) (hq : q ≤ hi) : |f q - f p - (q-p)*s| ≤ (q-p)*ε := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    have h1 := ih (by omega)
    have h2 := h q (by omega) (by omega)
    have h3 := abs_add_le (f q - f p - (q-p)*s) (f (q+1) - f q - s)
    push_cast
    rw [show f (q+1) - f p - ((q:ℝ)+1-p)*s = (f q - f p - (q-p)*s) + (f (q+1) - f q - s) by ring]
    linarith

theorem steps' {f : ℕ → ℝ} {s ε : ℝ} {lo hi : ℕ} (h : ∀ k, lo ≤ k → k < hi → |f (k+1) - f k - s| ≤ ε) (p q : ℕ)
    (hp : lo ≤ p) (hp' : p ≤ hi) (hq : lo ≤ q) (hq' : q ≤ hi) : |f q - f p - (q-p)*s| ≤ |(q:ℝ)-p| * ε := by
  rcases le_total p q with hc | hc
  · have := steps h p q hp hc hq'
    rwa [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hc : (p:ℝ) ≤ q))]
  · have := steps h q p hq hc hp'
    rw [abs_sub_comm (q:ℝ), abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hc : (q:ℝ) ≤ p)), ← abs_neg]
    convert this using 2; ring

theorem abs_log_le {x ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/2) (h : |x - 1| ≤ ε) : |Real.log x| ≤ 2*ε := by
  obtain ⟨h2, h3⟩ := abs_le.mp h
  have hx : 0 < x := by linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h4 := Real.one_sub_inv_le_log_of_pos hx
    have h5 : x⁻¹ ≤ 1 + 2*ε := by rw [inv_le_iff_one_le_mul₀ hx]; nlinarith
    linarith
  · have := Real.log_le_sub_one_of_pos hx; linarith

/-- one step in the size of the ground set -/
theorem up_step {M M₁ a : ℕ} {y : ℝ} (ha : 1 ≤ a) (hy : |(M₁:ℝ) - M| ≤ y) (hM : y + a + 1 ≤ M/2) :
    |lc (M₁+1) a - lc M₁ a - a/M| ≤ 2*a*(y+a+1)/M^2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  have hy0 := (abs_nonneg _).trans hy
  have ha0 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hM0 : (0:ℝ) < M := by linarith
  have hd : (M:ℝ)/2 ≤ M₁ + 1 - a := by linarith
  have hd0 : (0:ℝ) < M₁ + 1 - a := by linarith
  rw [lc_up (by have : (a:ℝ) ≤ M₁ := by linarith
                exact_mod_cast this)]
  have hx : (0:ℝ) < (M₁+1)/(M₁+1-a) := by positivity
  have h3 := Real.log_le_sub_one_of_pos hx
  have h4 := Real.one_sub_inv_le_log_of_pos hx
  have e1 : ((M₁:ℝ)+1)/(M₁+1-a) - 1 = a/(M₁+1-a) := by field_simp; ring
  have e2 : 1 - (((M₁:ℝ)+1)/(M₁+1-a))⁻¹ = a/(M₁+1) := by rw [inv_div]; field_simp; ring
  rw [e1] at h3; rw [e2] at h4
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h5 : (a:ℝ)/M - 2*a*(y+a+1)/M^2 ≤ a/(M₁+1) := by
      have h6 : (a:ℝ)/M - a/(M₁+1) = a*(M₁+1-M)/(M*(M₁+1)) := by field_simp
      have h7 : (a:ℝ)*(M₁+1-M)/(M*(M₁+1)) ≤ a*(y+a+1)/(M*(M/2)) := by
        rcases le_total ((M₁:ℝ)+1-M) 0 with hc | hc
        · refine (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc) (by positivity)).trans (by positivity)
        · gcongr <;> linarith
      have h8 : (a:ℝ)*(y+a+1)/(M*(M/2)) = 2*a*(y+a+1)/M^2 := by field_simp
      linarith
    linarith
  · have h5 : (a:ℝ)/(M₁+1-a) ≤ a/M + 2*a*(y+a+1)/M^2 := by
      have h6 : (a:ℝ)/(M₁+1-a) - a/M = a*(M-M₁-1+a)/(M*(M₁+1-a)) := by field_simp; ring
      have h7 : (a:ℝ)*(M-M₁-1+a)/(M*(M₁+1-a)) ≤ a*(y+a+1)/(M*(M/2)) := by
        rcases le_total ((M:ℝ)-M₁-1+a) 0 with hc | hc
        · refine (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc) (by positivity)).trans (by positivity)
        · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
            (mul_le_mul_of_nonneg_left hd (by positivity))
      have h8 : (a:ℝ)*(y+a+1)/(M*(M/2)) = 2*a*(y+a+1)/M^2 := by field_simp
      linarith
    linarith

/-- one step in the size of the subset -/
theorem right_step {M M₁ a a₁ : ℕ} {y i : ℝ} (hy : |(M₁:ℝ) - M| ≤ y) (hi : |(a₁:ℝ) - a| ≤ i) (ha : 8*(i+1) ≤ a)
    (hM : 8*(y+a+i+1) ≤ M) :
    |lc M₁ (a₁+1) - lc M₁ a₁ - Real.log (M/a)| ≤ 4*((y+a+i+1)/M + (i+1)/a) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  obtain ⟨h3, h4⟩ := abs_le.mp hi
  have hy0 := (abs_nonneg _).trans hy
  have hi0 := (abs_nonneg _).trans hi
  have ha0 : (0:ℝ) < a := by linarith
  have hM0 : (0:ℝ) < M := by linarith
  have ha1 : (0:ℝ) < a₁ + 1 := by linarith
  have hd : (0:ℝ) < M₁ - a₁ := by linarith
  rw [lc_right (by have : (a₁:ℝ)+1 ≤ M₁ := by linarith
                   exact_mod_cast this)]
  rw [← Real.log_div (by positivity) (by positivity)]
  have e : ((M₁:ℝ)-a₁)/(a₁+1)/(M/a) = ((M₁-a₁)/M) * (a/(a₁+1)) := by field_simp
  rw [e, Real.log_mul (by positivity) (by positivity)]
  have hu0 : 0 ≤ (y+a+i+1)/M := by positivity
  have hu : (y+a+i+1)/M ≤ 1/8 := by rw [div_le_iff₀ hM0]; linarith
  have hv0 : 0 ≤ (i+1)/a := by positivity
  have hv : (i+1)/a ≤ 1/8 := by rw [div_le_iff₀ ha0]; linarith
  have h5 : |Real.log ((M₁-a₁)/M)| ≤ 2*((y+a+i+1)/M) := by
    refine abs_log_le hu0 (by linarith) ?_
    rw [div_sub_one hM0.ne', abs_div, abs_of_pos hM0]
    gcongr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h6 : |Real.log ((a:ℝ)/(a₁+1))| ≤ 2*(2*((i+1)/a)) := by
    refine abs_log_le (by positivity) (by linarith) ?_
    rw [div_sub_one ha1.ne', abs_div, abs_of_pos ha1, div_le_iff₀ ha1]
    have h7 : (a:ℝ)/2 ≤ a₁+1 := by linarith
    calc |(a:ℝ) - (a₁+1)| ≤ i+1 := abs_le.mpr ⟨by linarith, by linarith⟩
      _ = 2*((i+1)/a) * (a/2) := by field_simp
      _ ≤ _ := by gcongr
  have := abs_add_le (Real.log ((M₁-a₁)/M)) (Real.log ((a:ℝ)/(a₁+1)))
  linarith

/-- binomial coefficients near `(M, a)`, explicit error -/
theorem near_err {M M' a a' : ℕ} {y i : ℝ} (hy : |(M':ℝ) - M| ≤ y) (hi : |(a':ℝ) - a| ≤ i) (ha : 8*(i+1) ≤ a)
    (hM : 8*(y+a+i+1) ≤ M) :
    |lc M' a' - lc M a - (a'-a)*Real.log (M/a) - (M'-M)*(a/M)| ≤
      y*(2*a*(y+a+1)/M^2) + i*(4*((y+a+i+1)/M + (i+1)/a)) := by
  have hy0 := (abs_nonneg _).trans hy
  have hi0 := (abs_nonneg _).trans hi
  have ha0 : (0:ℝ) < a := by linarith
  have hM0 : (0:ℝ) < M := by linarith
  have h1 : |lc M' a - lc M a - (M'-M)*(a/M)| ≤ |(M':ℝ)-M| * (2*a*(y+a+1)/M^2) := by
    refine steps' (f := fun k => lc k a) (lo := min M M') (hi := max M M') (fun k h1 h2 => ?_) M M' (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
    refine up_step (by have : (1:ℝ) ≤ a := by linarith
                       exact_mod_cast this) ?_ (by linarith)
    obtain ⟨h3, h4⟩ := abs_le.mp hy
    rcases le_total M M' with hc | hc
    · rw [min_eq_left hc] at h1; rw [max_eq_right hc] at h2
      have h1 : (M:ℝ) ≤ k := by exact_mod_cast h1
      have h2 : (k:ℝ) ≤ M' := by exact_mod_cast h2.le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [min_eq_right hc] at h1; rw [max_eq_left hc] at h2
      have h1 : (M':ℝ) ≤ k := by exact_mod_cast h1
      have h2 : (k:ℝ) ≤ M := by exact_mod_cast h2.le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |lc M' a' - lc M' a - (a'-a)*Real.log (M/a)| ≤ |(a':ℝ)-a| * (4*((y+a+i+1)/M + (i+1)/a)) := by
    refine steps' (f := fun k => lc M' k) (lo := min a a') (hi := max a a') (fun k h1 h2 => ?_) a a' (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
    refine right_step hy ?_ ha hM
    obtain ⟨h3, h4⟩ := abs_le.mp hi
    rcases le_total a a' with hc | hc
    · rw [min_eq_left hc] at h1; rw [max_eq_right hc] at h2
      have h1 : (a:ℝ) ≤ k := by exact_mod_cast h1
      have h2 : (k:ℝ) ≤ a' := by exact_mod_cast h2.le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [min_eq_right hc] at h1; rw [max_eq_left hc] at h2
      have h1 : (a':ℝ) ≤ k := by exact_mod_cast h1
      have h2 : (k:ℝ) ≤ a := by exact_mod_cast h2.le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h3 := abs_add_le (lc M' a' - lc M' a - (a'-a)*Real.log (M/a)) (lc M' a - lc M a - (M'-M)*(a/M))
  rw [show lc M' a' - lc M a - (a'-a)*Real.log (M/a) - (M'-M)*(a/M) =
    (lc M' a' - lc M' a - (a'-a)*Real.log (M/a)) + (lc M' a - lc M a - (M'-M)*(a/M)) by ring]
  have h4 : |(M':ℝ)-M| * (2*a*(y+a+1)/M^2) ≤ y * (2*a*(y+a+1)/M^2) := by gcongr
  have h5 : |(a':ℝ)-a| * (4*((y+a+i+1)/M + (i+1)/a)) ≤ i * (4*((y+a+i+1)/M + (i+1)/a)) := by gcongr
  linarith

/-- **Local form of the binomial coefficients.** For `r` and `a` large, `r a ≤ b M`, `|M' - M| ≤ Y r`, `|a' - a| ≤ I`:
`log C(M', a') = log C(M, a) + (a' - a) log (M / a) + (M' - M) a / M ± δ`. -/
theorem near (b Y : ℝ) (I : ℕ) (hb : 0 < b) (hY : 0 ≤ Y) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℕ, ∀ r M a M' a' : ℕ,
    C ≤ r → C ≤ a → (r:ℝ)*a ≤ b*M → |(M':ℝ) - M| ≤ Y*r → |(a':ℝ) - a| ≤ I →
    a ≤ M ∧ a' ≤ M' ∧ |lc M' a' - lc M a - (a'-a)*Real.log (M/a) - (M'-M)*(a/M)| ≤ δ := by
  -- `x` is a small number that bounds all relative errors
  obtain ⟨C, hC⟩ := exists_nat_ge ((8*(Y+I+2)*(b+1)) + (2*Y*b^2*(Y+2) + 4*I*((Y+I+2)*b+(I+1)) + 1)/δ + 8*(I+1) + 1)
  refine ⟨C, fun r M a M' a' hr ha hA hM hI => ?_⟩
  have hr' : (C:ℝ) ≤ r := by exact_mod_cast hr
  have ha' : (C:ℝ) ≤ a := by exact_mod_cast ha
  have hI0 : (0:ℝ) ≤ I := Nat.cast_nonneg _
  set c := min (r:ℝ) a with hc
  have k0 : 0 ≤ (2*Y*b^2*(Y+2) + 4*I*((Y+I+2)*b+(I+1)) + 1)/δ := by positivity
  have k1 : (0:ℝ) ≤ 8*(Y+I+2)*(b+1) := by positivity
  have hcC : (C:ℝ) ≤ c := le_min hr' ha'
  have hc1 : 1 ≤ c := by linarith
  have hcr : c ≤ r := min_le_left _ _
  have hca : c ≤ a := min_le_right _ _
  have r0 : (0:ℝ) < r := by linarith
  have a0 : (0:ℝ) < a := by linarith
  have hM1 : (r:ℝ)*a/b ≤ M := by rw [div_le_iff₀ hb]; linarith
  have M0 : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hM1
  -- everything of size `Y r + a + I + 1` is small compared with `M`
  have hs : (Y*r + a + I + 1) ≤ (Y+I+2)*b/c * M := by
    have e : (Y*r + a + I + 1) ≤ (Y+I+2) * (r*a/c) := by
      have x1 : (r:ℝ) ≤ r*a/c := by rw [le_div_iff₀ (by linarith)]; gcongr
      have x2 : (a:ℝ) ≤ r*a/c := by rw [le_div_iff₀ (by linarith), mul_comm]; gcongr
      have x3 : (1:ℝ) ≤ r*a/c := by linarith
      nlinarith
    calc _ ≤ (Y+I+2) * (r*a/c) := e
      _ = (Y+I+2)*b/c * (r*a/b) := by field_simp
      _ ≤ _ := by gcongr
  have hb1 : (Y+I+2)*b/c ≤ 1/8 := by
    rw [div_le_iff₀ (by linarith)]
    have : (Y+I+2)*b ≤ (Y+I+2)*(b+1) := by gcongr; linarith
    linarith
  have hM8 : 8*(Y*r + a + I + 1) ≤ M := by nlinarith
  have ha8 : 8*((I:ℝ)+1) ≤ a := by linarith
  have hYr : (0:ℝ) ≤ Y*r := by positivity
  refine ⟨by exact_mod_cast (show (a:ℝ) ≤ M by linarith), ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.mp hM; obtain ⟨h3, h4⟩ := abs_le.mp hI
    exact_mod_cast (show (a':ℝ) ≤ M' by linarith)
  refine (near_err hM hI ha8 hM8).trans ?_
  have e1 : Y*r*(2*a*(Y*r+a+1)/M^2) ≤ 2*Y*b^2*(Y+2)/c := by
    have x1 : (Y*r+a+1) ≤ (Y+2)*(r*a/c) := by
      have x1 : (r:ℝ) ≤ r*a/c := by rw [le_div_iff₀ (by linarith)]; gcongr
      have x2 : (a:ℝ) ≤ r*a/c := by rw [le_div_iff₀ (by linarith), mul_comm]; gcongr
      have x3 : (1:ℝ) ≤ r*a/c := by linarith
      nlinarith
    calc _ ≤ Y*r*(2*a*((Y+2)*(r*a/c))/(r*a/b)^2) := by gcongr
      _ = _ := by field_simp
  have e2 : (I:ℝ)*(4*((Y*r+a+I+1)/M + (I+1)/a)) ≤ 4*I*((Y+I+2)*b+(I+1))/c := by
    have x1 : (Y*r+a+I+1)/M ≤ (Y+I+2)*b/c := by rw [div_le_iff₀ M0]; exact hs
    have x2 : ((I:ℝ)+1)/a ≤ (I+1)/c := by gcongr
    calc _ ≤ (I:ℝ)*(4*((Y+I+2)*b/c + (I+1)/c)) := by gcongr
      _ = _ := by ring
  have e3 : 2*Y*b^2*(Y+2)/c + 4*I*((Y+I+2)*b+(I+1))/c ≤ δ := by
    rw [← add_div, div_le_iff₀ (by linarith)]
    have : (2*Y*b^2*(Y+2) + 4*I*((Y+I+2)*b+(I+1)) + 1)/δ ≤ c := by linarith
    rw [div_le_iff₀ hδ] at this; linarith
  linarith

end First45
