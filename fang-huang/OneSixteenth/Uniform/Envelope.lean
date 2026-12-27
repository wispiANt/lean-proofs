module
public import OneSixteenth.CertCore

@[expose] public section


/-! # The Krawtchouk envelope

For `N = n-2`, `q = t-1` and `2 ≤ l ≤ N-2`, the normalized Krawtchouk value
`K_l(q) = kr l (N-l) q / C(N,q)` (so that `lam n t (l+2) = C(N,q) K_l(q)`) satisfies
`|K_l| ≤ max(|K_2|, |K_3|, 1/(N-1))`.

The proof uses reciprocity, the reflections, the three term recurrence and the cubic estimate
for `K_3`. -/
namespace FangHuang
open Finset

/-- Explicit sum for `kr`. -/
theorem kr_sum (j e m : ℕ) :
    kr j e m = ∑ i ∈ range (m+1), (-1:ℤ)^i * j.choose i * e.choose (m-i) := by
  induction j generalizing m with
  | zero =>
    rw [kr_zero_left, sum_range_succ']
    simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, zero_mul, sum_const_zero,
      zero_add, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  | succ j ih =>
    rcases m with _ | m
    · simp
    rw [kr_succ_left, ih, ih]
    rw [sum_range_succ' (fun i => (-1:ℤ)^i * ((j+1).choose i : ℤ) * (e.choose (m+1-i) : ℤ)),
      sum_range_succ' (fun i => (-1:ℤ)^i * (j.choose i : ℤ) * (e.choose (m+1-i) : ℤ))]
    have h1 : ∀ i ∈ range (m+1), (-1:ℤ)^(i+1) * (((j+1).choose (i+1) : ℕ) : ℤ) *
        ((e.choose (m+1-(i+1)) : ℕ) : ℤ) = (-1:ℤ)^(i+1) * ((j.choose (i+1) : ℕ) : ℤ) *
        ((e.choose (m+1-(i+1)) : ℕ) : ℤ) - (-1:ℤ)^i * ((j.choose i : ℕ) : ℤ) *
        ((e.choose (m-i) : ℕ) : ℤ) := by
      intro i _
      rw [Nat.choose_succ_succ', show m+1-(i+1) = m-i by omega]; push_cast; ring
    rw [sum_congr rfl h1, sum_sub_distrib]
    simp; ring

theorem choose_tri (M a b : ℕ) (ha : a ≤ M) :
    M.choose a * (M-a).choose b = M.choose b * (M-b).choose a := by
  rcases le_or_gt (a+b) M with h | h
  · have e1 := Nat.choose_mul (n := M) (k := a+b) (s := a) (by omega)
    have e2 := Nat.choose_mul (n := M) (k := a+b) (s := b) (by omega)
    rw [show a+b-a = b by omega] at e1
    rw [show a+b-b = a by omega] at e2
    rw [← e1, ← e2, Nat.choose_symm_add]
  · rw [Nat.choose_eq_zero_of_lt (show M-a < b by omega)]
    rcases le_or_gt b M with hb | hb
    · rw [Nat.choose_eq_zero_of_lt (show M-b < a by omega)]; simp
    · rw [Nat.choose_eq_zero_of_lt hb]; simp

/-- Reciprocity `C(N,l) K_l(q) = C(N,q) K_q(l)` in unnormalized form. -/
theorem kr_recip (N l q : ℕ) (hl : l ≤ N) (hq : q ≤ N) :
    kr l (N-l) q * N.choose l = kr q (N-q) l * N.choose q := by
  rw [kr_sum, kr_sum, sum_mul, sum_mul]
  have key : ∀ i, i ≤ l → i ≤ q → (-1:ℤ)^i * l.choose i * (N-l).choose (q-i) * N.choose l =
      (-1:ℤ)^i * q.choose i * (N-q).choose (l-i) * N.choose q := by
    intro i hil hiq
    have c1 := Nat.choose_mul (n := N) (k := l) (s := i) hil
    have c2 := Nat.choose_mul (n := N) (k := q) (s := i) hiq
    have c3 := choose_tri (N-i) (l-i) (q-i) (by omega)
    rw [show N-i-(l-i) = N-l by omega, show N-i-(q-i) = N-q by omega] at c3
    have : N.choose l * l.choose i * (N-l).choose (q-i) =
        N.choose q * q.choose i * (N-q).choose (l-i) := by
      rw [c1, c2, mul_assoc, c3, mul_assoc]
    have h' : ((N.choose l * l.choose i * (N-l).choose (q-i) : ℕ) : ℤ) =
        ((N.choose q * q.choose i * (N-q).choose (l-i) : ℕ) : ℤ) := by rw [this]
    push_cast at h'
    linear_combination (-1:ℤ)^i * h'
  have red : ∀ (a b : ℕ), a ≤ N → b ≤ N → ∑ i ∈ range (b+1),
      (-1:ℤ)^i * a.choose i * (N-a).choose (b-i) * N.choose a =
      ∑ i ∈ range (min a b + 1), (-1:ℤ)^i * a.choose i * (N-a).choose (b-i) * N.choose a := by
    intro a b _ _
    symm
    refine sum_subset (fun i hi => ?_) (fun i hi hi' => ?_)
    · simp only [mem_range] at hi ⊢; omega
    · simp only [mem_range] at hi hi'
      rw [Nat.choose_eq_zero_of_lt (show a < i by omega)]; simp
  rw [red l q hl hq, red q l hq hl, min_comm]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  exact key i (by omega) (by omega)

/-- Swapping the two exponents. -/
theorem kr_swap (d e m : ℕ) : kr e d m = (-1)^m * kr d e m := by
  rw [kr_sum, kr_sum, mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  rw [show m + 1 - 1 - i = m - i by omega, show m - (m-i) = i by omega]
  have : (-1:ℤ)^m = (-1)^(m-i) * (-1)^i := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [this]
  have : (-1:ℤ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
  linear_combination (-((-1:ℤ)^(m-i) * (e.choose (m-i)) * d.choose i)) * this

/-! ### Normalized values -/

/-- `K_l(q)` for the population size `N`. -/
noncomputable def KK (N q l : ℕ) : ℝ := (kr l (N-l) q : ℝ) / N.choose q

/-- The population mean `y = 1 - 2q/N`. -/
noncomputable def yv (N q : ℕ) : ℝ := ((N:ℝ) - 2*q) / N

theorem choose_pos' {N q : ℕ} (h : q ≤ N) : (0:ℝ) < N.choose q := by
  exact_mod_cast Nat.choose_pos h

theorem KK_rec (N q l : ℕ) (h1 : 1 ≤ l) (h2 : l + 1 ≤ N) :
    ((N:ℝ) - l) * KK N q (l+1) = ((N:ℝ) - 2*q) * KK N q l - l * KK N q (l-1) := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j+1 := ⟨l-1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, N = j+e+2 := ⟨N-j-2, by omega⟩
  have r := kr_rec j e q
  rw [show j+e+2 = N by omega] at r
  have r' : ((e:ℝ)+1) * kr (j+2) e q = ((N:ℝ) - 2*q) * kr (j+1) (e+1) q - (j+1) * kr j (e+2) q := by
    exact_mod_cast r
  simp only [KK]
  rw [show N - (j+1+1) = e by omega, show N - (j+1) = e+1 by omega, show j+1-1 = j by omega,
    show N - j = e+2 by omega]
  have hN : ((N:ℝ)) = j+e+2 := by exact_mod_cast he
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  push_cast
  linear_combination ((N.choose q : ℝ))⁻¹ * r' + ((kr (j+1+1) e q : ℝ)) * ((N.choose q : ℝ))⁻¹ * hN

theorem KK_zero (N q : ℕ) (hq : q ≤ N) : KK N q 0 = 1 := by
  simp only [KK, Nat.sub_zero, kr_zero_left]
  exact div_self (choose_pos' hq).ne'

theorem KK_one (N q : ℕ) (hq : q ≤ N) (hN : 1 ≤ N) : KK N q 1 = yv N q := by
  have h := kr_one (N-1) q
  rw [show ((N-1:ℕ):ℤ)+1 = N by omega, show N-1+1 = N by omega] at h
  have h' : (kr 1 (N-1) q : ℝ) * N = ((N:ℝ) - 2*q) * N.choose q := by exact_mod_cast h
  have hC := choose_pos' hq
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  simp only [KK, yv]
  field_simp
  linarith

theorem KK_two (N q : ℕ) (hq : q ≤ N) (hN : 2 ≤ N) :
    ((N:ℝ) - 1) * KK N q 2 = N * yv N q ^ 2 - 1 := by
  have r := KK_rec N q 1 le_rfl hN
  rw [KK_one N q hq (by omega), show 1 - 1 = 0 by rfl, KK_zero N q hq] at r
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have : ((N:ℝ) - 2*q) = N * yv N q := by simp only [yv]; field_simp
  simp only [show (1:ℕ)+1 = 2 from rfl, Nat.cast_one] at r
  rw [r, this]; ring

theorem KK_three (N q : ℕ) (hq : q ≤ N) (hN : 3 ≤ N) :
    ((N:ℝ) - 2) * KK N q 3 = N * yv N q * KK N q 2 - 2 * yv N q := by
  have r := KK_rec N q 2 (by norm_num) hN
  rw [show 2 - 1 = 1 by rfl, KK_one N q hq (by omega)] at r
  have h3 : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have : ((N:ℝ) - 2*q) = N * yv N q := by simp only [yv]; field_simp
  simp only [show (2:ℕ)+1 = 3 from rfl, Nat.cast_ofNat] at r
  rw [r, this]

/-- Reflection in the level. -/
theorem KK_refl_l (N q l : ℕ) (hl : l ≤ N) : |KK N q (N-l)| = |KK N q l| := by
  simp only [KK]
  rw [show N - (N-l) = l by omega]
  have := kr_swap l (N-l) q
  rw [this]
  push_cast
  rw [abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Reflection in the population. -/
theorem KK_refl_q (N q l : ℕ) (hl : l ≤ N) (hq : q ≤ N) : |KK N (N-q) l| = |KK N q l| := by
  simp only [KK]
  rw [kr_reflect l (N-l) (N-q) q (by omega), Nat.choose_symm hq]
  push_cast
  rw [abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem KK_recip (N q l : ℕ) (hl : l ≤ N) (hq : q ≤ N) : KK N q l = KK N l q := by
  have h := kr_recip N l q hl hq
  have h' : (kr l (N-l) q : ℝ) * N.choose l = kr q (N-q) l * N.choose q := by exact_mod_cast h
  simp only [KK]
  rw [div_eq_div_iff (choose_pos' hq).ne' (choose_pos' hl).ne']
  linarith

/-- The induction along the recurrence, for `l ≤ q+1` and `2q ≤ N`. -/
theorem KK_step (N q : ℕ) (hq : 2*q ≤ N) (l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ q+1) (hN : 4 ≤ N) :
    |KK N q l| ≤ max |KK N q 2| |KK N q 3| := by
  set M := max |KK N q 2| |KK N q 3|
  have P : ∀ k, 2 ≤ k → k ≤ q → |KK N q k| ≤ M ∧ |KK N q (k+1)| ≤ M := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkq
      rcases (show k+1 = 2 ∨ 3 ≤ k+1 by omega) with h | h
      · rw [h]; exact ⟨le_max_left _ _, le_max_right _ _⟩
      · have ⟨a, b⟩ := ih (by omega) (by omega)
        refine ⟨b, ?_⟩
        have r := KK_rec N q (k+1) (by omega) (by omega)
        rw [show k+1-1 = k by omega] at r
        have hNl : (0:ℝ) < (N:ℝ) - (k+1:ℕ) := by
          have : ((k+1:ℕ):ℝ) + 1 ≤ N := by exact_mod_cast (show k+1+1 ≤ N by omega)
          linarith
        have hc : (0:ℝ) ≤ (N:ℝ) - 2*q := by
          have : ((2*q:ℕ):ℝ) ≤ N := by exact_mod_cast hq
          push_cast at this; linarith
        have hkq' : ((k+1:ℕ):ℝ) ≤ q := by exact_mod_cast hkq
        have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
        have e : ((N:ℝ) - (k+1:ℕ)) * |KK N q (k+1+1)| =
            |((N:ℝ) - 2*q) * KK N q (k+1) - (k+1:ℕ) * KK N q k| := by
          rw [← r, abs_mul, abs_of_pos hNl]
        have : ((N:ℝ) - (k+1:ℕ)) * |KK N q (k+1+1)| ≤ ((N:ℝ) - (k+1:ℕ)) * M := by
          rw [e]
          calc |((N:ℝ) - 2*q) * KK N q (k+1) - (k+1:ℕ) * KK N q k|
              ≤ ((N:ℝ) - 2*q) * |KK N q (k+1)| + (k+1:ℕ) * |KK N q k| := by
                refine (abs_sub _ _).trans ?_
                rw [abs_mul, abs_mul, abs_of_nonneg hc, Nat.abs_cast]
            _ ≤ ((N:ℝ) - 2*q) * M + (k+1:ℕ) * M := by
                gcongr
            _ ≤ ((N:ℝ) - (k+1:ℕ)) * M := by nlinarith
        exact le_of_mul_le_mul_left this hNl
  rcases (show l = 2 ∨ 3 ≤ l by omega) with h | h
  · rw [h]; exact le_max_left _ _
  · exact (P (l-1) (by omega) (by omega)).2.trans_eq' (by rw [Nat.sub_add_cancel (by omega)])

/-- The envelope constant `Z = max(|K_2|, |K_3|, 1/(N-1))`. -/
noncomputable def Zv (N q : ℕ) : ℝ := max (max |KK N q 2| |KK N q 3|) (1 / ((N:ℝ) - 1))

/-- Bounds for `K_2(l)` and `K_3(l)` when `q ≤ l ≤ N/2`. -/
theorem KK23_mono (N q l : ℕ) (hN : 32 ≤ N) (hql : q ≤ l) (hl : 2*l ≤ N) :
    |KK N l 2| ≤ Zv N q ∧ |KK N l 3| ≤ Zv N q := by
  have hN' : (32:ℝ) ≤ N := by exact_mod_cast hN
  have hq : q ≤ N := by omega
  have hlN : l ≤ N := by omega
  have e2l := KK_two N l hlN (by omega)
  have e2q := KK_two N q hq (by omega)
  have e3l := KK_three N l hlN (by omega)
  set yl := yv N l
  set yq := yv N q
  have hyl0 : 0 ≤ yl := by
    simp only [yl, yv]
    have : ((2*l:ℕ):ℝ) ≤ N := by exact_mod_cast hl
    push_cast at this
    apply div_nonneg <;> linarith
  have hylq : yl ≤ yq := by
    simp only [yl, yq, yv]
    have : (q:ℝ) ≤ l := by exact_mod_cast hql
    apply div_le_div_of_nonneg_right _ (by linarith); linarith
  have hyl1 : yl ≤ 1 := by
    simp only [yl, yv]; rw [div_le_one (by linarith)]; have : (0:ℝ) ≤ l := by positivity
    linarith
  have hN1 : (0:ℝ) < (N:ℝ) - 1 := by linarith
  set k2 := KK N l 2
  set k3 := KK N l 3
  have hk2q : k2 ≤ KK N q 2 := by
    have : ((N:ℝ) - 1) * k2 ≤ ((N:ℝ) - 1) * KK N q 2 := by
      rw [e2l, e2q]
      have := pow_le_pow_left₀ hyl0 hylq 2
      have : (0:ℝ) ≤ N := by linarith
      nlinarith
    exact le_of_mul_le_mul_left this hN1
  have hk2lo : -(1/((N:ℝ)-1)) ≤ k2 := by
    rw [neg_le, ← sub_nonneg]
    have : ((N:ℝ) - 1) * (-k2 - 1/((N:ℝ)-1)) ≤ 0 := by
      rw [mul_sub, mul_one_div_cancel hN1.ne']; nlinarith
    nlinarith
  have hZ1 : 1/((N:ℝ)-1) ≤ Zv N q := le_max_right _ _
  have hZ2 : |KK N q 2| ≤ Zv N q := (le_max_left _ _).trans (le_max_left _ _)
  have k2b : |k2| ≤ Zv N q := by
    rw [abs_le]; constructor
    · linarith
    · exact hk2q.trans ((le_abs_self _).trans hZ2)
  refine ⟨k2b, ?_⟩
  have hN2 : (0:ℝ) < (N:ℝ) - 2 := by linarith
  -- (N-2) k3 = yl (N k2 - 2) and (N-1)(N k2 - 2) = N² yl² - 3N + 2
  have e3' : ((N:ℝ) - 2) * k3 = yl * (N * k2 - 2) := by rw [e3l]; ring
  rcases le_or_gt 0 (N * k2 - 2) with hp | hp
  · -- 0 ≤ k3 ≤ (N k2 - 2)/(N-2) ≤ k2
    have hk3 : 0 ≤ k3 := by
      have : 0 ≤ ((N:ℝ) - 2) * k3 := by rw [e3']; positivity
      nlinarith
    have hk2le1 : k2 ≤ 1 := by
      have : ((N:ℝ) - 1) * k2 ≤ ((N:ℝ) - 1) * 1 := by
        rw [e2l]
        have : yl^2 ≤ 1 := by nlinarith
        nlinarith
      exact le_of_mul_le_mul_left this hN1
    have : ((N:ℝ) - 2) * k3 ≤ ((N:ℝ) - 2) * k2 := by
      rw [e3']; nlinarith
    have := le_of_mul_le_mul_left this hN2
    rw [abs_of_nonneg hk3]
    exact this.trans (k2b.trans' (le_abs_self _))
  · -- the cubic estimate: |k3| ≤ 1/(N-1)
    have hP : ((N:ℝ) - 1) * (N * k2 - 2) = N^2 * yl^2 - 3*N + 2 := by
      have : ((N:ℝ) - 1) * (N * k2 - 2) = N * (((N:ℝ) - 1) * k2) - 2 * (N - 1) := by ring
      rw [this, e2l]; ring
    have hPn : (N:ℝ)^2 * yl^2 - 3*N + 2 < 0 := by rw [← hP]; exact mul_neg_of_pos_of_neg hN1 hp
    have hsq : (N:ℝ) * yl^2 ≤ 3 := by
      have hN0 : (0:ℝ) < N := by linarith
      have : (N:ℝ) * (N * yl^2) ≤ N * 3 := by nlinarith
      exact le_of_mul_le_mul_left this hN0
    have hval : ((N:ℝ) - 1) * ((N:ℝ) - 2) * k3 = yl * (N^2 * yl^2 - 3*N + 2) := by
      rw [mul_assoc, e3', ← hP]; ring
    have hneg : k3 ≤ 0 := by
      have : ((N:ℝ) - 2) * k3 ≤ 0 := by rw [e3']; exact mul_nonpos_of_nonneg_of_nonpos hyl0 hp.le
      by_contra hc; rw [not_le] at hc; have := mul_pos hN2 hc; linarith
    have hb : yl * (3*N - 2 - N^2 * yl^2) ≤ (N:ℝ) - 2 := by
      have h0 : (0:ℝ) ≤ N^2 * yl^2 := by positivity
      have h1 : 0 ≤ 3*N - 2 - N^2 * yl^2 := by linarith
      have h2 : 3*N - 2 - N^2 * yl^2 ≤ 3*(N:ℝ) := by linarith
      have h3 : (yl * (3*N - 2 - N^2 * yl^2))^2 ≤ ((N:ℝ) - 2)^2 := by
        have : (yl * (3*N - 2 - N^2 * yl^2))^2 ≤ yl^2 * (3*N)^2 := by
          rw [mul_pow]; gcongr
        have e : yl^2 * (3*(N:ℝ))^2 = 9*N*(N*yl^2) := by ring
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ 9*N)
        nlinarith
      have h4 : 0 ≤ yl * (3*N - 2 - N^2 * yl^2) := by positivity
      by_contra hc; rw [not_le] at hc
      nlinarith [mul_self_lt_mul_self (by linarith : (0:ℝ) ≤ N-2) hc]
    rw [abs_of_nonpos hneg]
    refine le_trans ?_ hZ1
    have : ((N:ℝ) - 1) * ((N:ℝ) - 2) * (-k3) ≤ ((N:ℝ) - 1) * ((N:ℝ) - 2) * (1/((N:ℝ)-1)) := by
      rw [show ((N:ℝ) - 1) * ((N:ℝ) - 2) * (1/((N:ℝ)-1)) = (N:ℝ) - 2 by field_simp]
      have e : ((N:ℝ)-1)*((N:ℝ)-2)*(-k3) = yl * (3*N - 2 - N^2*yl^2) := by
        linear_combination -hval
      rw [e]; exact hb
    exact le_of_mul_le_mul_left this (by positivity)

theorem Zv_refl (N q : ℕ) (hq : q ≤ N) (hN : 3 ≤ N) : Zv N (N-q) = Zv N q := by
  simp only [Zv]
  rw [KK_refl_q N q 2 (by omega) hq, KK_refl_q N q 3 hN hq]

/-- **The envelope.** For `2 ≤ q ≤ N-2` and `2 ≤ l ≤ N-2`, `|K_l(q)| ≤ Z`. -/
theorem envelope (N q l : ℕ) (hN : 32 ≤ N) (hq1 : 2 ≤ q) (hq2 : q + 2 ≤ N)
    (hl1 : 2 ≤ l) (hl2 : l + 2 ≤ N) : |KK N q l| ≤ Zv N q := by
  -- reduce to 2q ≤ N
  wlog hq : 2*q ≤ N generalizing q
  · have := this (N-q) (by omega) (by omega) (by omega)
    rw [Zv_refl N q (by omega) (by omega), KK_refl_q N q l (by omega) (by omega)] at this
    exact this
  -- reduce to 2l ≤ N
  wlog hl : 2*l ≤ N generalizing l
  · have := this (N-l) (by omega) (by omega) (by omega)
    rwa [KK_refl_l N q l (by omega)] at this
  rcases le_or_gt l (q+1) with h | h
  · exact (KK_step N q hq l hl1 h (by omega)).trans (le_max_left _ _)
  · rw [KK_recip N q l (by omega) (by omega)]
    have s := KK_step N l hl q hq1 (by omega) (by omega)
    have ⟨a, b⟩ := KK23_mono N q l hN (by omega) hl
    exact s.trans (max_le a b)

end FangHuang
