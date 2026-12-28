module

public import BoundProof.First45.Rare

@[expose] public section

open Finset LastStretch One31
namespace First45

theorem choose_shrink (a M b : ℕ) (h : b ≤ M) :
    ((M-b).choose a : ℝ) ≤ Real.exp (-((a:ℝ)*b/M)) * M.choose a := by
  induction b with
  | zero => simp
  | succ b ih =>
    obtain ⟨m, hm⟩ : ∃ m, M - b = m + 1 := ⟨M - b - 1, by omega⟩
    have h1 := ih (by omega)
    rw [hm] at h1
    rw [show M - (b+1) = m by omega]
    have h2 := Nat.choose_mul_succ_eq m a
    have hM : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hmM : ((m:ℝ)+1) ≤ M := by exact_mod_cast (by omega : m + 1 ≤ M)
    have h3 : (m.choose a : ℝ) ≤ Real.exp (-(a/M)) * (m+1).choose a := by
      by_cases ha : a ≤ m + 1
      · have h4 : (m.choose a : ℝ) * (m+1) = (m+1).choose a * (m+1-a) := by
          have : ((m.choose a * (m+1) : ℕ) : ℝ) = (((m+1).choose a * (m+1-a) : ℕ) : ℝ) := by rw [h2]
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha] at this; push_cast at this; exact this
        have h5 : (m.choose a : ℝ) = (1 - a/(m+1)) * (m+1).choose a := by
          field_simp; linarith
        rw [h5]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have h6 := Real.add_one_le_exp (-((a:ℝ)/M))
        have h7 : (a:ℝ)/M ≤ a/(m+1) := by gcongr
        linarith
      · rw [Nat.choose_eq_zero_of_lt (by omega : m < a)]; simp; positivity
    calc _ ≤ Real.exp (-(a/M)) * (m+1).choose a := h3
      _ ≤ Real.exp (-(a/M)) * (Real.exp (-((a:ℝ)*b/M)) * M.choose a) := by gcongr
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; field_simp; ring

/-- one step of the exterior factor -/
theorem out_step {T : ℝ} {r M e : ℕ} (hr : 3 ≤ r) (hM : r ≤ M) (T1 : 1 ≤ T) (h : T * M ≤ r * (e+1:ℕ)) :
    ((M-r).choose e : ℝ) ≤ Real.exp 2 * (T/r) * Real.exp (-T) * M.choose (e+1) := by
  by_cases he : M < e + 1
  · rw [Nat.choose_eq_zero_of_lt (by omega : M - r < e)]; push_cast; positivity
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M-1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r-1, by omega⟩
  have h1 := choose_shrink e m q (by omega)
  rw [show m + 1 - (q+1) = m - q by omega]
  have h2 : ((m+1:ℕ):ℝ) * m.choose e = (m+1).choose (e+1) * (e+1:ℕ) := by exact_mod_cast Nat.add_one_mul_choose_eq m e
  have hm : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0:ℝ) < (m+1:ℕ) := by positivity
  have hq1 : (0:ℝ) < (q+1:ℕ) := by positivity
  have h3 : (m.choose e : ℝ) = (e+1:ℕ)/(m+1:ℕ) * (m+1).choose (e+1) := by field_simp; linarith
  set x : ℝ := (q+1:ℕ)*(e+1:ℕ)/(m+1:ℕ) with hx
  have hxT : T ≤ x := by rw [hx, le_div_iff₀ hm1]; exact h
  have h4 : x - 2 ≤ (e:ℝ)*q/m := by
    have a1 : (e:ℝ)*q/(m+1:ℕ) ≤ (e:ℝ)*q/m := by gcongr; push_cast; linarith
    refine le_trans ?_ a1
    rw [hx, div_sub' hm1.ne', div_le_div_iff_of_pos_right hm1]
    have a2 : (e:ℝ) ≤ m := by exact_mod_cast (by omega : e ≤ m)
    have a3 : (q:ℝ) ≤ m := by exact_mod_cast (by omega : q ≤ m)
    push_cast; nlinarith
  have h5 : x * Real.exp (-x) ≤ T * Real.exp (-T) := by
    have b1 := Real.add_one_le_exp (x - T)
    have b2 : x ≤ T * Real.exp (x - T) := by nlinarith
    calc _ ≤ T * Real.exp (x - T) * Real.exp (-x) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  calc _ ≤ Real.exp (-((e:ℝ)*q/m)) * m.choose e := h1
    _ ≤ Real.exp (2 - x) * m.choose e := by gcongr; linarith
    _ = Real.exp 2 * (x * Real.exp (-x)) / (q+1:ℕ) * (m+1).choose (e+1) := by
        rw [h3, sub_eq_add_neg, Real.exp_add, hx]; field_simp
    _ ≤ Real.exp 2 * (T * Real.exp (-T)) / (q+1:ℕ) * (m+1).choose (e+1) := by gcongr
    _ = _ := by ring

namespace Par
variable {w T : ℝ} {r t n N d : ℕ} (H : Par w T r t n N d)
include H

theorem out_pow (j : ℕ) : r*j ≤ N → j ≤ d →
    ((N-r*j).choose (d-j) : ℝ) ≤ (Real.exp 2 * (T/r) * Real.exp (-T))^j * N.choose d := by
  induction j with
  | zero => intro _ _; simp
  | succ j ih =>
    intro h1 h2
    have T5 := H.T5
    rw [Nat.mul_succ] at h1
    obtain ⟨e, he⟩ : ∃ e, d - j = e + 1 := ⟨d-j-1, by omega⟩
    have h3 := ih (by omega) (by omega)
    have hd := H.dens (j := j)
    have h4 := out_step (T := T) (r := r) (M := N - r*j) (e := e) H.hr (by omega) (by linarith) (by
      rw [← he, Nat.cast_sub (by omega : r*j ≤ N), Nat.cast_sub (by omega : j ≤ d)]; push_cast; exact hd)
    rw [show N - r*(j+1) = N - r*j - r by rw [Nat.mul_succ]; omega, show d - (j+1) = e by omega]
    rw [he] at h3
    refine h4.trans ?_
    rw [pow_succ', mul_assoc _ _ ((N.choose d : ℕ) : ℝ)]
    gcongr

theorem rank_card {j : ℕ} (h1 : r*j ≤ N) (h2 : j ≤ d) :
    (rk n d (N-r*j) j).card = (t+r*j).choose j * (N-r*j).choose (d-j) := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le h2
  have := H.hN
  rw [card_rk (by omega), show n - (N - r*j) = t + r*j by omega, Nat.add_sub_cancel_left]

/-- the classes with many labels in the block are small -/
theorem rank_small {j : ℕ} (h1 : r*j ≤ N) (h2 : j ≤ d) (h3 : (t:ℝ)*Real.exp (-(T/2)) < r*j) :
    ((rk n d (N-r*j) j).card : ℝ) ≤ w^j * (rk n d N 0).card := by
  have w0 := H.w0
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by have := H.hr; omega : 0 < r)
  have hj : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exfalso
      have : (0:ℝ) ≤ t * Real.exp (-(T/2)) := by positivity
      simp at h3; linarith
    · exact h
  have hjR : (0:ℝ) < j := by exact_mod_cast hj
  have h0 : (rk n d N 0).card = N.choose d := by
    have := H.rank_card (j := 0) (by simp) (Nat.zero_le _)
    simpa using this
  rw [H.rank_card h1 h2, h0]; push_cast
  have h4 : ((t+r*j).choose j : ℝ) ≤ (Real.exp 1 * (2*r*Real.exp (T/2)))^j := by
    have a1 := Nat.choose_le_pow_div (α := ℝ) j (t+r*j)
    refine a1.trans (le_trans ?_ (pow_div_fac _ (by positivity) j))
    gcongr
    push_cast
    have a2 : (t:ℝ) ≤ r*j*Real.exp (T/2) := by
      have : (t:ℝ) = t * Real.exp (-(T/2)) * Real.exp (T/2) := by rw [mul_assoc, ← Real.exp_add]; simp
      rw [this]; gcongr
    have a3 : 1 ≤ Real.exp (T/2) := Real.one_le_exp (by have := H.T5; linarith)
    have a4 : (r:ℝ)*j ≤ r*j*Real.exp (T/2) := le_mul_of_one_le_right (by positivity) a3
    linarith
  have h5 := H.out_pow j h1 h2
  calc _ ≤ (Real.exp 1 * (2*r*Real.exp (T/2)))^j * ((Real.exp 2 * (T/r) * Real.exp (-T))^j * N.choose d) := by gcongr
    _ = (2 * Real.exp 3 * T * Real.exp (-(T/2)))^j * N.choose d := by
        rw [← mul_assoc, ← mul_pow]; congr 2
        rw [show (3:ℝ) = 1 + 2 by norm_num, Real.exp_add, show -(T/2) = T/2 + -T by ring, Real.exp_add (T/2)]
        field_simp
    _ ≤ _ := by have := H.c3; have := H.T5; gcongr

end Par
end First45
