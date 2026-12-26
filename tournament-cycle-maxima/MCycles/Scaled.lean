module

public import MCycles.Walk
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Scaled matrices

`bB = A / n`, `wW = (J + A) / n`, `xX = σ / n³`, `yY = e / n⁴`. The powers of `wW` applied to the
all-ones vector stay within `O(|bB 1|)` of it, which describes the diagonals of the powers.
-/

namespace SavchenkoEight
open Finset Matrix

set_option linter.unusedSectionVars false

variable {n : ℕ}

noncomputable def bB (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => A i j / n
noncomputable def wW (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (1 + A i j) / n
noncomputable def xX (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := sig A / (n : ℝ) ^ 3
noncomputable def yY (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ee A / (n : ℝ) ^ 4

/-- Squared norm. -/
def ns (u : Fin n → ℝ) : ℝ := ∑ i, u i ^ 2

theorem ns_nonneg (u : Fin n → ℝ) : 0 ≤ ns u := sum_nonneg fun _ _ => sq_nonneg _

theorem ns_add (u v : Fin n → ℝ) : ns (u + v) ≤ 2 * ns u + 2 * ns v := by
  simp only [ns, mul_sum, ← sum_add_distrib, Pi.add_apply]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i - v i)]

theorem dot_le (u v : Fin n → ℝ) : |∑ i, u i * v i| ≤ ns u + ns v := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [ns, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, ← sq_abs (u i), ← sq_abs (v i)]
  nlinarith [sq_nonneg (|u i| - |v i|), abs_nonneg (u i), abs_nonneg (v i)]

section norm
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

theorem IsSgn.quad_zero (h : IsSgn A) (v : V → ℝ) : ∑ i, v i * ∑ j, A i j * v j = 0 := by
  have e : ∑ i, v i * ∑ j, A i j * v j = -∑ i, v i * ∑ j, A i j * v j := by
    conv_lhs => simp only [mul_sum]; rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [h.skew i j]; ring
  linarith

theorem IsSgn.sum_sq_entries (h : IsSgn A) : ∑ i, ∑ j, A i j ^ 2 = oo V * (oo V - 1) := by
  have e : ∀ i, ∑ j, A i j ^ 2 = oo V - 1 := by
    intro i; rw [← h.M_diag i, h.M_eq]; exact sum_congr rfl fun j _ => by ring
  simp only [e, sum_const, card_univ, nsmul_eq_mul, oo]

/-- A skew matrix has paired eigenvalues, so `2 |A v|² ≤ ‖A‖² |v|²` (proof from our eight-cycle proof). -/
theorem IsSgn.norm_bound (h : IsSgn A) (v : V → ℝ) :
    2 * ∑ i, (∑ j, A i j * v j) ^ 2 ≤ oo V * (oo V - 1) * ∑ j, v j ^ 2 := by
  set w : V → ℝ := fun i => ∑ j, A i j * v j with hw
  set s := ∑ j, v j ^ 2 with hs
  set t := ∑ j, w j ^ 2 with ht
  have s0 : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have t0 : 0 ≤ t := sum_nonneg fun _ _ => sq_nonneg _
  have orth : ∑ j, v j * w j = 0 := h.quad_zero v
  have nn : 0 ≤ oo V * (oo V - 1) := by
    rw [← h.sum_sq_entries]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le t0 with t1 | t1
  · rw [← t1]; nlinarith
  rcases eq_or_lt_of_le s0 with s1 | s1
  · exfalso
    have : ∀ j, v j = 0 := fun j => by
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp s1.symm j (mem_univ j)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have : t = 0 := by simp [ht, hw, this]
    linarith
  set z : V → ℝ := fun i => ∑ j, A i j * w j with hz
  have bessel : ∀ i, w i ^ 2 / s + z i ^ 2 / t ≤ ∑ j, A i j ^ 2 := by
    intro i
    have e : ∑ j, (A i j - w i / s * v j - z i / t * w j) ^ 2 =
        ∑ j, A i j ^ 2 - w i ^ 2 / s - z i ^ 2 / t := by
      have e1 : ∀ j, (A i j - w i / s * v j - z i / t * w j) ^ 2 =
          A i j ^ 2 + (w i / s) ^ 2 * v j ^ 2 + (z i / t) ^ 2 * w j ^ 2
          - 2 * (w i / s) * (A i j * v j) - 2 * (z i / t) * (A i j * w j)
          + 2 * (w i / s) * (z i / t) * (v j * w j) := fun j => by ring
      simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, orth]
      have a1 : ∑ j, A i j * v j = w i := rfl
      have a2 : ∑ j, A i j * w j = z i := rfl
      rw [a1, a2, ← hs, ← ht]
      field_simp
      ring
    have := sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (A i j - w i / s * v j - z i / t * w j)
    rw [e] at this; linarith
  have tot := sum_le_sum fun i (_ : i ∈ univ) => bessel i
  rw [h.sum_sq_entries, sum_add_distrib, ← sum_div, ← sum_div, ← ht] at tot
  have cs : t ^ 2 ≤ s * ∑ i, z i ^ 2 := by
    have e : ∑ i, v i * z i = -t := by
      simp only [hz, mul_sum]
      rw [sum_comm, ht, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      have : ∑ j, v j * (A j i * w i) = -(w i * ∑ j, A i j * v j) := by
        rw [mul_sum, ← sum_neg_distrib]
        exact sum_congr rfl fun j _ => by rw [h.skew i j]; ring
      rw [this]; show -(w i * w i) = _; ring
    have := sum_mul_sq_le_sq_mul_sq univ v z
    rw [e] at this; linarith [neg_sq t]
  have f : t / s ≤ (∑ i, z i ^ 2) / t := by
    rw [div_le_div_iff₀ s1 t1]; nlinarith
  have g : 2 * (t / s) ≤ oo V * (oo V - 1) := by linarith
  have : 2 * t = 2 * (t / s) * s := by field_simp
  rw [this]; exact mul_le_mul_of_nonneg_right g s0
end norm

section
variable {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSgn A) (hn : 1 ≤ n)
include hA hn

theorem npos : (0 : ℝ) < n := by exact_mod_cast hn

theorem xX_nonneg : 0 ≤ xX A := div_nonneg (sig_nonneg A) (by positivity)
theorem yY_nonneg : 0 ≤ yY A := div_nonneg (ee_nonneg A) (by positivity)

theorem bB_skew (i j : Fin n) : bB A j i = -bB A i j := by simp only [bB, hA.skew i j]; ring
theorem bB_tr : (bB A)ᵀ = -bB A := by ext i j; exact bB_skew hA hn i j

theorem ns_bB (u : Fin n → ℝ) : 2 * ns (bB A *ᵥ u) ≤ ns u := by
  have n0 := npos hA hn
  have h := hA.norm_bound u
  rw [oo_fin] at h
  have e : ns (bB A *ᵥ u) = (∑ i, (∑ j, A i j * u j) ^ 2) / (n : ℝ) ^ 2 := by
    rw [ns, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← div_pow, sum_div]; congr 1
    simp only [Matrix.mulVec, dotProduct, bB]
    exact sum_congr rfl fun j _ => by ring
  rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have := ns_nonneg u
  unfold ns at *
  nlinarith [mul_nonneg n0.le this]

/-- The vectors `B ^ c 1` and `W ^ i 1`. -/
noncomputable def bv (A : Matrix (Fin n) (Fin n) ℝ) (c : ℕ) : Fin n → ℝ := (bB A ^ c) *ᵥ 1
noncomputable def wv (A : Matrix (Fin n) (Fin n) ℝ) (c : ℕ) : Fin n → ℝ := (wW A ^ c) *ᵥ 1

omit hA hn in
theorem bv_succ (c : ℕ) : bv A (c + 1) = bB A *ᵥ bv A c := by
  rw [bv, pow_succ', ← Matrix.mulVec_mulVec]; rfl
omit hA hn in
theorem wv_succ (c : ℕ) : wv A (c + 1) = wW A *ᵥ wv A c := by
  rw [wv, pow_succ', ← Matrix.mulVec_mulVec]; rfl
omit hA hn in
theorem bv_zero : bv A 0 = 1 := by simp [bv]
omit hA hn in
theorem wv_zero : wv A 0 = 1 := by simp [wv]

theorem bv_one (i : Fin n) : bv A 1 i = rs A i / n := by
  rw [bv_succ, bv_zero]
  simp [Matrix.mulVec, dotProduct, bB, rs, sum_div]

/-- The squared norm of `B 1`. -/
theorem ns_one : ns (bv A 1) = n * xX A := by
  have n0 := npos hA hn
  simp only [ns, bv_one hA hn, div_pow, ← sum_div, xX, sig]
  field_simp

theorem ns_bv (c : ℕ) : ns (bv A (c + 1)) ≤ n * xX A := by
  induction c with
  | zero => exact (ns_one hA hn).le
  | succ c ih =>
    rw [bv_succ]
    have a := ns_bB hA hn (bv A (c + 1))
    have b := ns_nonneg (bB A *ᵥ bv A (c + 1))
    linarith

theorem bB_abs_row (u : Fin n → ℝ) (K : ℝ) (hu : ∀ i, |u i| ≤ K) (i : Fin n) :
    |(bB A *ᵥ u) i| ≤ K := by
  have n0 := npos hA hn
  have K0 : 0 ≤ K := (abs_nonneg _).trans (hu i)
  have : |(bB A *ᵥ u) i| ≤ ∑ _j : Fin n, K / n := by
    show |∑ j, bB A i j * u j| ≤ _
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, bB, abs_div, abs_of_pos n0, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ n0.le
    have := hA.abs_le1 i j
    have := hu j
    nlinarith [abs_nonneg (A i j), abs_nonneg (u j)]
  refine this.trans (le_of_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

theorem bv_abs (c : ℕ) (i : Fin n) : |bv A c i| ≤ 1 := by
  induction c generalizing i with
  | zero => simp [bv_zero]
  | succ c ih => rw [bv_succ]; exact bB_abs_row hA hn _ 1 ih i

/-- `1 · B u = - B 1 · u`. -/
theorem sum_bB (u : Fin n → ℝ) : ∑ i, (bB A *ᵥ u) i = -∑ i, bv A 1 i * u i := by
  have e : bv A 1 = bB A *ᵥ 1 := by rw [bv_succ, bv_zero]
  rw [e]
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, sum_mul]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [bB_skew hA hn i j]; ring

theorem sum_bv_one : ∑ i, bv A 1 i = 0 := by
  simp only [bv_one hA hn, ← sum_div, hA.sum_rs, zero_div]

theorem sum_bv (c : ℕ) : |∑ i, bv A (c + 1) i| ≤ 2 * (n * xX A) := by
  have x0 : 0 ≤ n * xX A := mul_nonneg (npos hA hn).le (xX_nonneg hA hn)
  cases c with
  | zero => rw [sum_bv_one hA hn, abs_zero]; linarith
  | succ c =>
    rw [bv_succ, sum_bB hA hn, abs_neg]
    refine (dot_le _ _).trans ?_
    have := ns_bv hA hn 0
    have := ns_bv hA hn c
    simp only [zero_add] at *
    linarith

theorem wW_mulVec (u : Fin n → ℝ) : wW A *ᵥ u = (fun _ => (∑ i, u i) / n) + bB A *ᵥ u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, wW, Pi.add_apply, bB, sum_div, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

end

/-- The vectors `W ^ i 1` are close to `1`. -/
theorem wv_close (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A →
    1 ≤ n → ns (wv A i - 1) ≤ C * (n * xX A) ∧ (∀ v, |(wv A i - 1) v| ≤ C) ∧
      |∑ v, (wv A i - 1) v| ≤ C * (n * xX A) := by
  induction i with
  | zero =>
    refine ⟨0, le_rfl, fun n A hA hn => ?_⟩
    simp [wv_zero, ns]
  | succ i ih =>
    obtain ⟨C, C0, hC⟩ := ih
    refine ⟨6 * C + 6, by linarith, fun n A hA hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hC n A hA hn
    have n0 := npos hA hn
    have x0 : 0 ≤ n * xX A := mul_nonneg n0.le (xX_nonneg hA hn)
    set r := wv A i - 1 with hr
    have hw : wv A i = 1 + r := by rw [hr]; abel
    have e : wv A (i + 1) - 1 = (fun _ => (∑ i, r i) / n) + (bv A 1 + bB A *ᵥ r) := by
      rw [wv_succ, wW_mulVec hA hn, hw, Matrix.mulVec_add, bv_succ, bv_zero]
      ext v
      simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [add_div, div_self n0.ne']; ring
    have avg : ns (fun _ : Fin n => (∑ i, r i) / n) ≤ ns r := by
      have := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) r
      simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at this
      simp only [ns, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have b1 := ns_bv hA hn 0
    rw [zero_add] at b1
    have b2 := ns_bB hA hn r
    have b3 := ns_nonneg (bB A *ᵥ r)
    refine ⟨?_, fun v => ?_, ?_⟩
    · rw [e]
      have a1 := ns_add (fun _ : Fin n => (∑ i, r i) / n) (bv A 1 + bB A *ᵥ r)
      have a2 := ns_add (bv A 1) (bB A *ᵥ r)
      nlinarith
    · rw [e]
      have a1 : |(∑ i, r i) / n| ≤ C := by
        rw [abs_div, abs_of_pos n0, div_le_iff₀ n0]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h2 i).trans ?_)
        simp [mul_comm]
      have a2 := bv_abs hA hn 1 v
      have a3 := bB_abs_row hA hn r C h2 v
      simp only [Pi.add_apply]
      have t1 := abs_add_le ((∑ i, r i) / n) (bv A 1 v + (bB A *ᵥ r) v)
      have t2 := abs_add_le (bv A 1 v) ((bB A *ᵥ r) v)
      linarith
    · rw [e]
      simp only [Pi.add_apply, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, sum_bv_one hA hn, zero_add, sum_bB hA hn]
      rw [mul_div_cancel₀ _ n0.ne']
      have t1 := abs_add_le (∑ i, r i) (-∑ i, bv A 1 i * r i)
      rw [abs_neg] at t1
      have t2 := dot_le (bv A 1) r
      nlinarith

end SavchenkoEight
