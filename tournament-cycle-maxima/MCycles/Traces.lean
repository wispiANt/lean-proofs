module

public import MCycles.Error
public import MCycles.Eigen

@[expose] public section

/-!
# Traces of powers of `W`

Exact formulas for exponents 2 and 3, and upper bounds for 5, 6 and larger exponents not divisible by four.
-/

namespace SavchenkoEight
open Finset Matrix

set_option linter.unusedSectionVars false

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSgn A) (hn : 1 ≤ n)

/-- Scaled inner product. -/
noncomputable def ip (u v : Fin n → ℝ) : ℝ := 1 / (n : ℝ) * ∑ i, u i * v i
noncomputable def yc (A : Matrix (Fin n) (Fin n) ℝ) (c : ℕ) : ℝ := ip (bv A 0) (bv A c)

include hA hn

theorem ip_bv (i c : ℕ) : ip (bv A i) (bv A c) = (-1) ^ i * yc A (i + c) := by
  induction i generalizing c with
  | zero => simp [yc]
  | succ i ih =>
    have : ip (bv A (i + 1)) (bv A c) = -ip (bv A i) (bv A (c + 1)) := by
      rw [ip, ip, ← mul_neg]
      congr 1
      have h1 : ∑ v, bv A (i + 1) v * bv A c v = (bB A *ᵥ bv A i) ⬝ᵥ bv A c := by rw [bv_succ]; rfl
      have h2 : ∑ v, bv A i v * bv A (c + 1) v = bv A i ⬝ᵥ (bB A *ᵥ bv A c) := by rw [bv_succ]; rfl
      rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, bB_tr hA hn,
        Matrix.neg_mulVec, neg_dotProduct, neg_neg]
    rw [this, ih, pow_succ]
    have : i + (c + 1) = i + 1 + c := by ring
    rw [this]; ring

theorem yc_zero : yc A 0 = 1 := by
  have := npos hA hn
  simp [yc, ip, bv_zero]; field_simp

theorem yc_odd (c : ℕ) (hc : Odd c) : yc A c = 0 := by
  have h := ip_bv hA hn c 0
  rw [hc.neg_one_pow, add_zero] at h
  have : ip (bv A c) (bv A 0) = yc A c := by
    rw [yc, ip, ip]; congr 1; exact sum_congr rfl fun _ _ => mul_comm _ _
  linarith

theorem yc_two : yc A 2 = -xX A := by
  have n0 := npos hA hn
  have h := ip_bv hA hn 1 1
  have : ip (bv A 1) (bv A 1) = xX A := by
    have := ns_one hA hn
    rw [ip]
    have e : ∑ i, bv A 1 i * bv A 1 i = ns (bv A 1) := by
      rw [ns]; exact sum_congr rfl fun _ _ => by ring
    rw [e, this]; field_simp
  rw [this] at h
  norm_num at h
  linarith

theorem yc_four : 0 ≤ yc A 4 ∧ yc A 4 ≤ xX A / 2 := by
  have n0 := npos hA hn
  have h := ip_bv hA hn 2 2
  have e : ∑ i, bv A 2 i * bv A 2 i = ns (bv A 2) := by
    rw [ns]; exact sum_congr rfl fun _ _ => by ring
  have b := ns_bB hA hn (bv A 1)
  rw [← bv_succ, ns_one hA hn] at b
  rw [ip, e] at h
  norm_num at h
  rw [← h]
  have := ns_nonneg (bv A 2)
  constructor
  · positivity
  · have : (n : ℝ)⁻¹ * (2 * ns (bv A 2)) ≤ (n : ℝ)⁻¹ * (n * xX A) := by gcongr
    rw [← mul_assoc (n : ℝ)⁻¹ (n : ℝ), inv_mul_cancel₀ n0.ne'] at this
    linarith

/-- One step of the expansion of `W ^ i 1` in the vectors `B ^ c 1`. -/
theorem wv_step (i : ℕ) (γ : ℕ → ℝ) (h : ∀ v, wv A i v = ∑ c ∈ range (i + 1), γ c * bv A c v)
    (v : Fin n) : wv A (i + 1) v = (∑ c ∈ range (i + 1), γ c * yc A c) * bv A 0 v +
      ∑ c ∈ range (i + 1), γ c * bv A (c + 1) v := by
  have e : wv A i = ∑ c ∈ range (i + 1), γ c • bv A c := by
    ext v; rw [h]; simp [Finset.sum_apply]
  rw [wv_succ, wW_mulVec hA hn]
  simp only [Pi.add_apply]
  congr 1
  · simp only [bv_zero, Pi.one_apply, mul_one, h]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun c _ => ?_
    simp only [yc, ip, bv_zero, Pi.one_apply, one_mul, ← mul_sum]; ring
  · rw [e, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, ← bv_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem wv_1 (v : Fin n) : wv A 1 v = bv A 0 v + bv A 1 v := by
  rw [wv_step hA hn 0 (fun _ => 1) (by simp [wv_zero, bv_zero])]
  simp [sum_range_succ, yc_zero hA hn]
theorem wv_2 (v : Fin n) : wv A 2 v = bv A 0 v + bv A 1 v + bv A 2 v := by
  rw [wv_step hA hn 1 (fun _ => 1) (by simp [sum_range_succ, wv_1 hA hn])]
  simp [sum_range_succ, yc_zero hA hn, yc_odd hA hn 1 (by decide)]; ring
theorem wv_3 (v : Fin n) : wv A 3 v = (1 - xX A) * bv A 0 v + bv A 1 v + bv A 2 v + bv A 3 v := by
  rw [wv_step hA hn 2 (fun _ => 1) (by simp [sum_range_succ, wv_2 hA hn])]
  simp [sum_range_succ, yc_zero hA hn, yc_odd hA hn 1 (by decide), yc_two hA hn]; ring
theorem wv_4 (v : Fin n) : wv A 4 v = (1 - 2 * xX A) * bv A 0 v + (1 - xX A) * bv A 1 v +
    bv A 2 v + bv A 3 v + bv A 4 v := by
  rw [wv_step hA hn 3 (fun c => if c = 0 then 1 - xX A else 1)
    (by simp [sum_range_succ, wv_3 hA hn])]
  simp [sum_range_succ, yc_zero hA hn, yc_odd hA hn 1 (by decide), yc_odd hA hn 3 (by decide),
    yc_two hA hn]; ring
theorem wv_5 (v : Fin n) : wv A 5 v = (1 - 3 * xX A + yc A 4) * bv A 0 v +
    (1 - 2 * xX A) * bv A 1 v + (1 - xX A) * bv A 2 v + bv A 3 v + bv A 4 v + bv A 5 v := by
  rw [wv_step hA hn 4 (fun c => if c = 0 then 1 - 2 * xX A else if c = 1 then 1 - xX A else 1)
    (by simp [sum_range_succ, wv_4 hA hn])]
  simp [sum_range_succ, yc_zero hA hn, yc_odd hA hn 1 (by decide), yc_odd hA hn 3 (by decide),
    yc_two hA hn]; ring

theorem tr_W (a : ℕ) : (wW A ^ (a + 1)).trace = (bB A ^ (a + 1)).trace +
    ∑ i ∈ range (a + 1), (-1) ^ (a - i) * ip (wv A i) (bv A (a - i)) := by
  simp only [Matrix.trace, Matrix.diag, pow_sub hA hn, sum_add_distrib]
  congr 1
  rw [← sum_div, sum_comm, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [ip, mul_sum, mul_sum, sum_div]
  exact sum_congr rfl fun v _ => by ring

theorem tr_B_odd (c : ℕ) (hc : Odd c) : (bB A ^ c).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, bB_odd hA hn c hc, sum_const_zero]
theorem tr_B_even (j : ℕ) : (bB A ^ (2 * j)).trace = (-1) ^ j * (pP A ^ j).trace := by
  simp only [Matrix.trace, Matrix.diag, bB_even hA hn, mul_sum]

omit hA hn in
theorem ip_add (u v w : Fin n → ℝ) : ip (fun i => u i + v i) w = ip u w + ip v w := by
  simp only [ip, ← mul_add, ← sum_add_distrib, add_mul]
omit hA hn in
theorem ip_smul (c : ℝ) (u w : Fin n → ℝ) : ip (fun i => c * u i) w = c * ip u w := by
  simp only [ip, mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem tr_W1 : (wW A).trace = 1 := by
  have n0 := npos hA hn
  simp [Matrix.trace, Matrix.diag, wW, hA.diag]; field_simp

theorem tr_W2 : (wW A ^ 2).trace = 1 / n := by
  rw [tr_W hA hn 1, tr_B_even hA hn 1]
  have e0 : wv A 0 = bv A 0 := by rw [wv_zero, bv_zero]
  have e1 : wv A 1 = fun v => bv A 0 v + bv A 1 v := funext (wv_1 hA hn)
  simp only [sum_range_succ, range_zero, sum_empty, e0, e1, ip_add, ip_bv hA hn, pow_one,
    tr_P hA hn]
  norm_num [yc_zero hA hn, yc_odd hA hn 1 (by decide)]

theorem tr_W3 : (wW A ^ 3).trace = 1 - 3 * xX A := by
  rw [tr_W hA hn 2, tr_B_odd hA hn 3 (by decide)]
  have e0 : wv A 0 = bv A 0 := by rw [wv_zero, bv_zero]
  have e1 : wv A 1 = fun v => bv A 0 v + bv A 1 v := funext (wv_1 hA hn)
  have e2 : wv A 2 = fun v => bv A 0 v + bv A 1 v + bv A 2 v := funext (wv_2 hA hn)
  simp only [sum_range_succ, range_zero, sum_empty, e0, e1, e2, ip_add, ip_bv hA hn]
  norm_num [yc_zero hA hn, yc_odd hA hn 1 (by decide), yc_two hA hn]
  ring

theorem tr_W5 : (wW A ^ 5).trace ≤ 1 - 5 / 2 * xX A := by
  have h : (wW A ^ 5).trace = 1 - 5 * xX A + 5 * yc A 4 := by
    rw [tr_W hA hn 4, tr_B_odd hA hn 5 (by decide)]
    have e0 : wv A 0 = bv A 0 := by rw [wv_zero, bv_zero]
    have e1 := funext (wv_1 hA hn)
    have e2 := funext (wv_2 hA hn)
    have e3 := funext (wv_3 hA hn)
    have e4 := funext (wv_4 hA hn)
    simp only [sum_range_succ, range_zero, sum_empty, e0, e1, e2, e3, e4, ip_add, ip_smul,
      ip_bv hA hn]
    norm_num [yc_zero hA hn, yc_odd hA hn 1 (by decide), yc_two hA hn, yc_odd hA hn 3 (by decide)]
    ring
  have := (yc_four hA hn).2
  rw [h]; linarith

theorem tr_W6 : (wW A ^ 6).trace ≤ 1 - (pP A ^ 3).trace - 3 / 2 * xX A := by
  have h : (wW A ^ 6).trace = 1 - (pP A ^ 3).trace - 6 * xX A + 6 * yc A 4 + 3 * xX A ^ 2 := by
    rw [tr_W hA hn 5, tr_B_even hA hn 3]
    have e0 : wv A 0 = bv A 0 := by rw [wv_zero, bv_zero]
    have e1 := funext (wv_1 hA hn)
    have e2 := funext (wv_2 hA hn)
    have e3 := funext (wv_3 hA hn)
    have e4 := funext (wv_4 hA hn)
    have e5 := funext (wv_5 hA hn)
    simp only [sum_range_succ, range_zero, sum_empty, e0, e1, e2, e3, e4, e5, ip_add, ip_smul,
      ip_bv hA hn]
    norm_num [yc_zero hA hn, yc_odd hA hn 1 (by decide), yc_two hA hn, yc_odd hA hn 3 (by decide),
      yc_odd hA hn 5 (by decide)]
    ring
  have := (yc_four hA hn).2
  have := xX_le hA hn
  have := xX_nonneg hA hn
  rw [h]; nlinarith

theorem tr_W_le (m : ℕ) (h7 : 7 ≤ m) (h4 : ¬ 4 ∣ m) :
    (wW A ^ m).trace ≤ 1 - 3 / 20 * xX A := by
  have n0 := npos hA hn
  have := trace_ineq (wW A) (fun u => ?_) (tr_W1 hA hn) (by rw [tr_W2 hA hn]; positivity) m h7 h4
  · rw [tr_W3 hA hn] at this; linarith
  · have q : ∑ i, u i * (bB A *ᵥ u) i = 0 := by
      have := hA.quad_zero u
      have e : ∀ i, u i * (bB A *ᵥ u) i = (u i * ∑ j, A i j * u j) / n := by
        intro i
        rw [mul_div_assoc, sum_div]; congr 1
        show ∑ j, bB A i j * u j = _
        exact sum_congr rfl fun j _ => by simp only [bB]; ring
      simp only [e, ← sum_div, this, zero_div]
    rw [wW_mulVec hA hn]
    simp only [Pi.add_apply, mul_add, sum_add_distrib, q, add_zero, ← sum_mul]
    rw [← mul_div_assoc, ← pow_two]; positivity

/-- The regular case. -/
theorem diag_reg (h : xX A = 0) (a : ℕ) (v : Fin n) :
    (wW A ^ (a + 1)) v v = 1 / n + (bB A ^ (a + 1)) v v := by
  obtain ⟨p, ⟨C, -, hC⟩, hp⟩ := diag_W a
  have a1 := (hC n A hA hn).1
  rw [h, mul_zero, mul_zero] at a1
  have ns0 : ns (p n A) = 0 := le_antisymm a1 (ns_nonneg _)
  have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p n A j))).mp ns0 v (mem_univ v)
  rw [hp n A hA hn v, pow_eq_zero_iff (two_ne_zero) |>.mp this]; ring

theorem tr_reg (h : xX A = 0) (a : ℕ) :
    (wW A ^ (a + 1)).trace = 1 + (bB A ^ (a + 1)).trace := by
  have n0 := npos hA hn
  simp only [Matrix.trace, Matrix.diag, diag_reg hA hn h, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

end SavchenkoEight
