module

public import BoundProof.First45.Local
public import BoundProof.First45.Ranks

@[expose] public section

open Finset
namespace First45

/-- the range of Section 7 with one threshold `C` for `r` and `t / r`; `N = n - t`, `τ ≤ r d / N ≤ T₁` -/
structure Reg (τ T₁ : ℝ) (C r t n N d : ℕ) : Prop where
  hr : C ≤ r
  ht : C * r ≤ t
  r3 : 3 ≤ r
  hN : N + t = n
  N0 : 0 < N
  lo : τ * N ≤ r * d
  hi : (r:ℝ) * d ≤ T₁ * N
  d2 : 2*d < N
  hn : n ≤ r*d

/-- the number of `d`-sets of rank `j` for the `j`-th block -/
noncomputable def Wt (r t N d j : ℕ) : ℝ := ((t+r*j).choose j : ℝ) * (N-r*j).choose (d-j)

variable {τ T₁ : ℝ} {C C' r t n N d j : ℕ}

namespace Reg
theorem mono (H : Reg τ T₁ C r t n N d) (h : C' ≤ C) : Reg τ T₁ C' r t n N d :=
  { H with hr := h.trans H.hr, ht := (Nat.mul_le_mul_right r h).trans H.ht }

variable (H : Reg τ T₁ C r t n N d)
include H

theorem r0 : (0:ℝ) < r := by exact_mod_cast (by have := H.r3; omega : 0 < r)
theorem NR : (0:ℝ) < N := by exact_mod_cast H.N0

theorem dC : C ≤ d := by
  have h1 := H.ht; have h2 := H.hN; have h3 := H.hn
  have h4 : r*C ≤ r*d := by have := mul_comm r C; omega
  exact Nat.le_of_mul_le_mul_left h4 (by have := H.r3; omega)

theorem tN : (t:ℝ) ≤ T₁ * N := by
  refine le_trans ?_ H.hi
  have h2 := H.hN; have h3 := H.hn
  exact_mod_cast (by omega : t ≤ r*d)

/-- the ground sets are much larger than `r` -/
theorem Nbig : (r:ℝ) * C ≤ T₁ * N :=
  (mul_le_mul_of_nonneg_left (by exact_mod_cast H.dC) H.r0.le).trans H.hi

theorem card_rank (h1 : r*j ≤ N) (h2 : j ≤ d) : ((rk n d (N-r*j) j).card : ℝ) = Wt r t N d j := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le h2
  have := H.hN
  rw [card_rk (by omega), show n - (N - r*j) = t + r*j by omega, Wt, Nat.add_sub_cancel_left]; push_cast; rfl

end Reg

theorem Wt_nonneg : 0 ≤ Wt r t N d j := by unfold Wt; positivity

theorem in_steps {m j r : ℕ} (hr : 2 ≤ r) (h : r*j ≤ m) (k : ℕ) :
    ((m+k).choose j : ℝ) ≤ Real.exp (k/((r:ℝ)-1)) * m.choose j := by
  have r1 : (0:ℝ) < (r:ℝ)-1 := by have : (2:ℝ) ≤ r := by exact_mod_cast hr
                                  linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := Nat.choose_mul_succ_eq (m+k) j
    have hj : j ≤ m := (Nat.le_mul_of_pos_left j (by omega)).trans h
    have h2 : ((m+k).choose j : ℝ) * (m+k+1) = (m+k+1).choose j * (m+k+1-j) := by
      have : (((m+k).choose j * (m+k+1) : ℕ) : ℝ) = (((m+k+1).choose j * (m+k+1-j) : ℕ) : ℝ) := by rw [h1]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this; push_cast at this; exact this
    have h3 : (r:ℝ)*j ≤ m := by exact_mod_cast h
    have hj' : (0:ℝ) ≤ j := Nat.cast_nonneg _
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
    have hd : (0:ℝ) < m+k+1-j := by nlinarith
    have h4 : ((m+k+1).choose j : ℝ) = (m+k+1)/(m+k+1-j) * (m+k).choose j := by field_simp; linarith
    have h5 : ((m:ℝ)+k+1)/(m+k+1-j) ≤ Real.exp (1/((r:ℝ)-1)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [div_le_iff₀ hd]
      have : (j:ℝ) ≤ 1/((r:ℝ)-1) * (m+k+1-j) := by rw [div_mul_eq_mul_div, le_div_iff₀ r1]; nlinarith
      linarith
    rw [show m + (k+1) = m+k+1 by ring, h4]
    calc _ ≤ Real.exp (1/((r:ℝ)-1)) * (Real.exp (k/((r:ℝ)-1)) * m.choose j) := by gcongr
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- the inner factor of a ratio, upper bound -/
theorem in_ratio {m j r : ℕ} (hr : 2 ≤ r) (h : r*j ≤ m) :
    ((m+r).choose (j+1) : ℝ) ≤ (m+r)/(j+1) * Real.exp 1 * m.choose j := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r-1, by omega⟩
  have hq : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 := in_steps hr h q
  have h2 : ((m:ℝ)+q+1) * (m+q).choose j = (m+q+1).choose (j+1) * (j+1) := by exact_mod_cast Nat.add_one_mul_choose_eq (m+q) j
  have h3 : ((m+q+1).choose (j+1) : ℝ) = (m+q+1)/(j+1) * (m+q).choose j := by field_simp; linarith
  rw [show ((q+1:ℕ):ℝ) - 1 = q by push_cast; ring, div_self hq.ne'] at h1
  rw [← add_assoc, h3]; push_cast
  rw [mul_assoc, ← add_assoc]
  gcongr

/-- the outer factor of a ratio, upper bound -/
theorem out_ratio {r M e : ℕ} (hr : 3 ≤ r) (hM : r ≤ M) (x : ℝ) (hx : x = r*(e+1:ℕ)/M) :
    ((M-r).choose e : ℝ) ≤ x/r * Real.exp (-x + (r/M + (e+1:ℕ)/M)) * M.choose (e+1) := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  by_cases he : M < e + 1
  · rw [Nat.choose_eq_zero_of_lt (by omega : M - r < e), hx]; push_cast; positivity
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M-1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r-1, by omega⟩
  have h1 := choose_shrink e m q (by omega)
  rw [show m + 1 - (q+1) = m - q by omega]
  have h2 : ((m+1:ℕ):ℝ) * m.choose e = (m+1).choose (e+1) * (e+1:ℕ) := by exact_mod_cast Nat.add_one_mul_choose_eq m e
  have hm : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h3 : (m.choose e : ℝ) = (e+1:ℕ)/(m+1:ℕ) * (m+1).choose (e+1) := by field_simp; linarith
  have h4 : x - ((q+1:ℕ)/(m+1:ℕ) + (e+1:ℕ)/(m+1:ℕ)) ≤ (e:ℝ)*q/m := by
    have a1 : (e:ℝ)*q/(m+1:ℕ) ≤ (e:ℝ)*q/m := by gcongr; push_cast; linarith
    refine le_trans ?_ a1
    rw [hx, ← add_div, ← sub_div, div_le_div_iff_of_pos_right hM0]
    push_cast; nlinarith
  calc _ ≤ Real.exp (-((e:ℝ)*q/m)) * m.choose e := h1
    _ ≤ Real.exp (-x + ((q+1:ℕ)/(m+1:ℕ) + (e+1:ℕ)/(m+1:ℕ))) * m.choose e := by gcongr; linarith
    _ = _ := by rw [h3, hx]; field_simp

/-- **the ratio of consecutive ranks**, upper bound -/
theorem ratio_le (hr : 3 ≤ r) (h1 : r*(j+1) ≤ N) (h2 : j+1 ≤ d) (x : ℝ) (hx : x = r*((d:ℝ)-j)/(N-r*j)) :
    Wt r t N d (j+1) ≤ (t+r*(j+1))/(r*(j+1)) * (x * Real.exp (1 - x + (r/(N-r*j) + (d-j)/(N-r*j)))) * Wt r t N d j := by
  obtain ⟨e, he⟩ : ∃ e, d - j = e + 1 := ⟨d-j-1, by omega⟩
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [Nat.mul_succ] at h1
  have e1 : ((N - r*j : ℕ):ℝ) = N - r*j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((e+1:ℕ):ℝ) = d - j := by rw [← he, Nat.cast_sub (by omega)]
  have a1 := in_ratio (m := t+r*j) (j := j) (r := r) (by omega) (by omega)
  have a2 := out_ratio (r := r) (M := N-r*j) (e := e) hr (by omega) x (by rw [e1, e2]; exact hx)
  rw [e1, e2] at a2
  unfold Wt
  rw [show t + r*(j+1) = t+r*j+r by ring, show N - r*(j+1) = N - r*j - r by rw [Nat.mul_succ]; omega, show d-(j+1) = e by omega, he]
  have hM : (0:ℝ) < N - r*j := by rw [← e1]; exact_mod_cast (by omega : 0 < N - r*j)
  have hx0 : 0 ≤ x := by rw [hx, ← e2]; positivity
  refine (mul_le_mul a1 a2 (by positivity) (by positivity)).trans_eq ?_
  rw [show 1 - x + ((r:ℝ)/(N-r*j) + (d-j)/(N-r*j)) = 1 + (-x + (r/(N-r*j) + (d-j)/(N-r*j))) by ring, Real.exp_add 1]
  push_cast; field_simp; ring

theorem xexp_anti {a x : ℝ} (h1 : 1 ≤ a) (h : a ≤ x) : x * Real.exp (1-x) ≤ a * Real.exp (1-a) := by
  have b1 := Real.add_one_le_exp (x - a)
  have b2 : x ≤ a * Real.exp (x - a) := by nlinarith
  calc _ ≤ a * Real.exp (x - a) * Real.exp (1-x) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem xexp_small {c : ℝ} (hc : 0 < c) : ∃ X : ℝ, 1 ≤ X ∧ ∀ x, X ≤ x → x * Real.exp (1-x) ≤ c := by
  refine ⟨max 1 (8/c + 1), le_max_left _ _, fun x hx => ?_⟩
  have h1 := (le_max_left _ _).trans hx; have h2 := (le_max_right _ _).trans hx
  -- `exp (x - 1) ≥ ((x-1)/2+1)^2`
  have h3 := Real.add_one_le_exp ((x-1)/2)
  have h4 : Real.exp (x-1) = Real.exp ((x-1)/2) * Real.exp ((x-1)/2) := by rw [← Real.exp_add]; congr 1; ring
  have h5 : ((x-1)/2+1)*((x-1)/2+1) ≤ Real.exp (x-1) := by rw [h4]; gcongr <;> linarith
  have h6 : x * Real.exp (1-x) = x / Real.exp (x-1) := by rw [show 1 - x = -(x-1) by ring, Real.exp_neg]; rfl
  rw [h6, div_le_iff₀ (Real.exp_pos _)]
  have h7 : 8 ≤ c*(x-1) := by
    have : 8/c ≤ x - 1 := by linarith
    rwa [div_le_iff₀ hc, mul_comm] at this
  nlinarith

end First45
