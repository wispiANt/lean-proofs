module

public import FixedProof.Corner.CalcRb

@[expose] public section

/-! Two measures of equal mass: a profile `u` on the integers with the weight `W`, and the lattice `z, z - 1, …`. For a function `g`
with small slope the difference of the integrals is small compared with the difference `Q` of the first moments. -/
open Finset
namespace Corner

/-- a function whose derivative with respect to `F` increases lies below its chord -/
theorem chord_below {F G M F' : ℝ → ℝ} {a b z : ℝ} (haz : a ≤ z) (hzb : z ≤ b) (dF : ∀ y ∈ Set.Icc a b, HasDerivAt F (F' y) y)
    (F0 : ∀ y ∈ Set.Icc a b, 0 ≤ F' y) (dG : ∀ y ∈ Set.Icc a b, HasDerivAt G (M y * F' y) y) (hM : MonotoneOn M (Set.Icc a b)) :
    G z * (F b - F a) ≤ (F b - F z) * G a + (F z - F a) * G b := by
  have hz : z ∈ Set.Icc a b := ⟨haz, hzb⟩
  have fl : F a ≤ F z := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun y hy => (dF y hy).continuousAt.continuousWithinAt)
      (fun y hy => (dF y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(dF y (interior_subset hy)).deriv]; exact F0 y (interior_subset hy)) ⟨le_rfl, haz.trans hzb⟩ hz haz
  have fr : F z ≤ F b := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun y hy => (dF y hy).continuousAt.continuousWithinAt)
      (fun y hy => (dF y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(dF y (interior_subset hy)).deriv]; exact F0 y (interior_subset hy)) hz ⟨haz.trans hzb, le_rfl⟩ hzb
  have l : G z - G a ≤ M z * (F z - F a) := by
    have sub : ∀ y ∈ Set.Icc a z, y ∈ Set.Icc a b := fun y hy => ⟨hy.1, hy.2.trans hzb⟩
    have d : ∀ y ∈ Set.Icc a z, HasDerivAt (fun y => M z * F y - G y) (M z * F' y - M y * F' y) y := fun y hy =>
      ((dF y (sub y hy)).const_mul (M z)).fun_sub (dG y (sub y hy))
    have : M z * F a - G a ≤ M z * F z - G z :=
      monotoneOn_of_deriv_nonneg (convex_Icc a z) (fun y hy => (d y hy).continuousAt.continuousWithinAt)
        (fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          have hy := interior_subset hy
          rw [(d y hy).deriv, ← sub_mul]
          exact mul_nonneg (sub_nonneg.2 (hM (sub y hy) hz hy.2)) (F0 y (sub y hy))) (Set.left_mem_Icc.2 haz) (Set.right_mem_Icc.2 haz) haz
    linarith
  have u : M z * (F b - F z) ≤ G b - G z := by
    have sub : ∀ y ∈ Set.Icc z b, y ∈ Set.Icc a b := fun y hy => ⟨haz.trans hy.1, hy.2⟩
    have d : ∀ y ∈ Set.Icc z b, HasDerivAt (fun y => G y - M z * F y) (M y * F' y - M z * F' y) y := fun y hy =>
      (dG y (sub y hy)).fun_sub ((dF y (sub y hy)).const_mul (M z))
    have : G z - M z * F z ≤ G b - M z * F b :=
      monotoneOn_of_deriv_nonneg (convex_Icc z b) (fun y hy => (d y hy).continuousAt.continuousWithinAt)
        (fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          have hy := interior_subset hy
          rw [(d y hy).deriv, ← sub_mul]
          exact mul_nonneg (sub_nonneg.2 (hM hz (sub y hy) hy.1)) (F0 y (sub y hy))) (Set.left_mem_Icc.2 hzb) (Set.right_mem_Icc.2 hzb) hzb
    linarith
  have a1 := mul_le_mul_of_nonneg_left l (sub_nonneg.2 fr)
  have a2 := mul_le_mul_of_nonneg_left u (sub_nonneg.2 fl)
  linarith

/-- the combinatorial part: `u` against the fractional ball at rank `k` -/
theorem ball_part (n k t t' : ℕ) (W u g : ℕ → ℝ) (φ : ℝ) (ht : t' ≤ t) (W0 : ∀ j ≤ n, 0 ≤ W j) (u0 : ∀ j, 0 ≤ u j) (u1 : ∀ j, u j ≤ 1) (hk : t + 1 ≤ k) (hkn : k ≤ n)
    (φ0 : 0 ≤ φ) (φ1 : φ ≤ 1) (gu : ∀ j, k ≤ j → j ≤ n → u j ≠ 0 → g k ≤ g j) (gl : ∀ j, k ≤ j + t' → j ≤ k → g j ≤ g k)
    (mass : ∑ j ∈ range (n + 1), W j * u j = (1 - φ) * ∑ l ∈ range (t + 1), W (k - 1 - l) + φ * ∑ l ∈ range (t + 1), W (k - l)) :
    (1 - φ) * ∑ l ∈ range (t + 1), W (k - 1 - l) * g (k - 1 - l) + φ * ∑ l ∈ range (t + 1), W (k - l) * g (k - l)
      - ∑ j ∈ range (k - t'), W j * |g j - g k| ≤ ∑ j ∈ range (n + 1), W j * u j * g j := by
  set p : ℕ → ℝ := fun j => W j * (g j - g k) with hp
  have pa : ∀ j ≤ k, |p j| = W j * |g j - g k| := fun j hj => by show |W j * _| = _; rw [abs_mul, abs_of_nonneg (W0 j (hj.trans hkn))]
  have pl : ∀ j, k ≤ j + t' → j ≤ k → p j ≤ 0 := fun j h1 h2 => mul_nonpos_of_nonneg_of_nonpos (W0 j (h2.trans hkn)) (sub_nonpos.2 (gl j h1 h2))
  have e1 : ∑ l ∈ range (t + 1), p (k - l) = ∑ l ∈ range t, p (k - 1 - l) := by
    rw [sum_range_succ']
    have : p (k - 0) = 0 := by simp [hp]
    rw [this, add_zero]; exact sum_congr rfl fun l _ => by congr 1; omega
  have e2 : ∑ l ∈ range (t + 1), p (k - 1 - l) = ∑ l ∈ range t, p (k - 1 - l) + p (k - 1 - t) := sum_range_succ _ _
  have e3 : ∑ l ∈ range t, p (k - 1 - l) = ∑ j ∈ Ico (k - t) k, p j := by
    rw [Finset.sum_Ico_eq_sum_range, show k - (k - t) = t by omega, ← Finset.sum_range_reflect]
    refine sum_congr rfl fun l hl => ?_
    have := mem_range.1 hl
    congr 1; omega
  -- everything as one sum over `j < k`
  set q : ℕ → ℝ := fun j => if k - t ≤ j then 1 else if j = k - 1 - t then 1 - φ else 0 with hq
  have q0 : ∀ j, 0 ≤ q j := fun j => by show 0 ≤ ite _ _ _; split_ifs <;> linarith
  have q1 : ∀ j, q j ≤ 1 := fun j => by show ite _ _ _ ≤ _; split_ifs <;> linarith
  have e5 : ∑ j ∈ Ico (k - t) k, p j + (1 - φ) * p (k - 1 - t) = ∑ j ∈ range k, q j * p j := by
    rw [range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (k - t)) (by omega : k - t ≤ k), add_comm]
    congr 1
    · rw [Finset.sum_eq_single (k - 1 - t)]
      · show _ = ite _ _ _ * _; rw [if_neg (by omega), if_pos rfl]
      · intro j hj hne; have := mem_Ico.1 hj
        show ite _ _ _ * _ = _; rw [if_neg (by omega), if_neg hne, zero_mul]
      · intro h; exact absurd (mem_Ico.2 ⟨by omega, by omega⟩) h
    · refine sum_congr rfl fun j hj => ?_
      show _ = ite _ _ _ * _; rw [if_pos (mem_Ico.1 hj).1, one_mul]
  have a1 : ∑ j ∈ range k, q j * p j - ∑ j ∈ range (k - t'), W j * |g j - g k| ≤ ∑ j ∈ range k, u j * p j := by
    simp only [range_eq_Ico]
    rw [← Finset.sum_Ico_consecutive (fun j => q j * p j) (Nat.zero_le (k - t')) (by omega : k - t' ≤ k),
      ← Finset.sum_Ico_consecutive (fun j => u j * p j) (Nat.zero_le (k - t')) (by omega : k - t' ≤ k)]
    have b1 : ∑ j ∈ Ico (k - t') k, q j * p j ≤ ∑ j ∈ Ico (k - t') k, u j * p j := sum_le_sum fun j hj => by
      have hj := mem_Ico.1 hj
      have e : q j = 1 := by show ite _ _ _ = _; rw [if_pos (by omega)]
      rw [e]; exact mul_le_mul_of_nonpos_right (u1 j) (pl j (by omega) (by omega))
    have b2 : ∑ j ∈ Ico 0 (k - t'), q j * p j ≤ ∑ j ∈ Ico 0 (k - t'), u j * p j + ∑ j ∈ Ico 0 (k - t'), W j * |g j - g k| := by
      rw [← sum_add_distrib]; refine sum_le_sum fun j hj => ?_
      have hj := mem_Ico.1 hj
      rw [← pa j (by omega)]
      have h1 : |(q j - u j) * p j| ≤ 1 * |p j| := by
        rw [abs_mul]; gcongr; rw [abs_le]; constructor <;> linarith [q0 j, q1 j, u0 j, u1 j]
      have := (abs_le.1 h1).2; linarith
    linarith
  have e4 : ∑ j ∈ range (n + 1), u j * p j = ∑ j ∈ range k, u j * p j + ∑ j ∈ Ico k (n + 1), u j * p j := by
    rw [range_eq_Ico, range_eq_Ico, Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  have a3 : 0 ≤ ∑ j ∈ Ico k (n + 1), u j * p j := sum_nonneg fun j hj => by
    have hj := mem_Ico.1 hj
    by_cases h : u j = 0
    · rw [h, zero_mul]
    · exact mul_nonneg (u0 j) (mul_nonneg (W0 j (by omega)) (sub_nonneg.2 (gu j hj.1 (by omega) h)))
  have c : ∀ (s : Finset ℕ) (f : ℕ → ℕ), ∑ l ∈ s, W (f l) * g (f l) = ∑ l ∈ s, p (f l) + g k * ∑ l ∈ s, W (f l) := fun s f => by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by show _ = W (f l) * (g (f l) - g k) + _; ring
  have d : ∑ j ∈ range (n + 1), W j * u j * g j = ∑ j ∈ range (n + 1), u j * p j + g k * ∑ j ∈ range (n + 1), W j * u j := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by show _ = u j * (W j * (g j - g k)) + _; ring
  rw [d, mass, c _ (fun l => k - 1 - l), c _ (fun l => k - l), e1, e4]
  rw [e2, e3]
  linarith

namespace Sys
variable {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 : ℝ → ℝ}

/-- the numerator of the derivative of `∑ (g W)(z - ℓ)` -/
noncomputable def Ng (t : ℕ) (W Φ g g1 : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ l ∈ range (t + 1), om W y l * (g1 (y - l) + (g (y - l) - g y) * Φ (y - l))
noncomputable def Ng1 (t : ℕ) (W Φ Φ1 g g1 g2 : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ l ∈ range (t + 1), om W y l * (dl Φ y l * (g1 (y - l) + (g (y - l) - g y) * Φ (y - l))
    + (g2 (y - l) + ((g1 (y - l) - g1 y) * Φ (y - l) + (g (y - l) - g y) * Φ1 (y - l))))

theorem dNg (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {g g1 g2 : ℝ → ℝ} (d1 : ∀ y ∈ Set.Ioo A B, HasDerivAt g (g1 y) y)
    (d2 : ∀ y ∈ Set.Ioo A B, HasDerivAt g1 (g2 y) y) {y : ℝ} (hy : y ∈ Set.Ioo (A + t + 1) B) :
    HasDerivAt (Ng t W Φ g g1) (Ng1 t W Φ Φ1 g g1 g2 y) y := by
  refine HasDerivAt.fun_sum fun l hl => ?_
  have hl' : l ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hl)
  have m := S.mem_l hy (by omega : l ≤ t + 1)
  refine ((S.dom_ hy (by omega : l ≤ t + 1)).fun_mul ((shift l (d2 _ m)).fun_add
    (((shift l (d1 _ m)).fun_sub (d1 y (S.mem_z hy))).fun_mul (shift l (S.d1 _ m))))).congr_deriv ?_
  ring

/-- `(∑ (g W)(z - ℓ))' = (g + Ng / pf) F'` -/
theorem dGl (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {g g1 : ℝ → ℝ} (d1 : ∀ y ∈ Set.Ioo A B, HasDerivAt g (g1 y) y)
    {y : ℝ} (hy : y ∈ Set.Ioo (A + t + 1) B) (hp : pf t W Φ y ≠ 0) :
    HasDerivAt (lat t fun y => W y * g y) ((g y + Ng t W Φ g g1 y / pf t W Φ y) * (pf t W Φ y * W y)) y := by
  have : HasDerivAt (fun y => ∑ l ∈ range (t + 1), W (y - l) * g (y - l)) (∑ l ∈ range (t + 1), (Φ (y - l) * W (y - l) * g (y - l) + W (y - l) * g1 (y - l))) y :=
    HasDerivAt.fun_sum fun l hl => by
      have m := S.mem_l hy (Nat.le_of_lt (mem_range.1 hl))
      exact (shift l (S.dW _ m)).fun_mul (shift l (d1 _ m))
  refine this.congr_deriv ?_
  have e : (g y + Ng t W Φ g g1 y / pf t W Φ y) * (pf t W Φ y * W y) = (g y * pf t W Φ y + Ng t W Φ g g1 y) * W y := by field_simp
  rw [e, pf, Ng, mul_sum, ← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  have := (S.pos _ (S.mem_z hy)).ne'
  rw [om]; field_simp; ring

theorem moments3 (C : ℝ) (hC : 1 ≤ C) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (h w : ℝ) (t : ℕ) (A B : ℝ) (W Φ Φ1 Φ2 Φ3 : ℝ → ℝ),
    Sys C h w t A B W Φ Φ1 Φ2 Φ3 → ∀ z ∈ Set.Ioo (A + t + 1) B, ∀ (X : ℕ → ℝ) (a0 a1 a2 a3 : ℝ), 0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 →
    (∀ l ≤ t, |X l| ≤ a0 + a1 * l + a2 * (l : ℝ) ^ 2 + a3 * (l:ℝ) ^ 3) →
    |∑ l ∈ range (t + 1), om W z l * X l| ≤ M * (a0 / h + a1 / h ^ 2 + a2 / h ^ 3 + a3 / h ^ 4) := by
  obtain ⟨M, hM, HM⟩ := moments C hC
  obtain ⟨M3, h3, H3⟩ := geo_moment 3
  have C0 : 0 < C := by linarith
  refine ⟨M + M3 * C ^ 4, by have : 0 < M3 * C ^ 4 := by positivity
                             linarith, fun h w t A B W Φ Φ1 Φ2 Φ3 S z hz X a0 a1 a2 a3 p0 p1 p2 p3 hX => ?_⟩
  have h0 := S.h0
  have pos : ∀ l ∈ range (t + 1), 0 < om W z l := fun l hl => S.om_pos hz (Nat.le_of_lt (mem_range.1 hl))
  have b3 := S.moment hz 3 H3
  have b := (le_abs_self _).trans (HM h w t A B W Φ Φ1 Φ2 Φ3 S z hz (fun l => a0 + a1 * l + a2 * (l:ℝ) ^ 2) a0 a1 a2 p0 p1 p2 (fun l _ => by rw [abs_of_nonneg (by positivity)]))
  calc _ ≤ ∑ l ∈ range (t + 1), |om W z l * X l| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ range (t + 1), (om W z l * (a0 + a1 * l + a2 * (l:ℝ) ^ 2) + a3 * (om W z l * (l:ℝ) ^ 3)) := sum_le_sum fun l hl => by
        rw [abs_mul, abs_of_pos (pos l hl)]
        have := mul_le_mul_of_nonneg_left (hX l (Nat.lt_succ_iff.1 (mem_range.1 hl))) (pos l hl).le
        linarith
    _ ≤ M * (a0 / h + a1 / h ^ 2 + a2 / h ^ 3) + a3 * (M3 * C ^ 4 / h ^ 4) := by
        rw [sum_add_distrib, ← mul_sum]; exact add_le_add b (mul_le_mul_of_nonneg_left b3 p3)
    _ ≤ _ := by
        have q1 : 0 ≤ M * (a3 / h ^ 4) := by positivity
        have q2 : 0 ≤ M3 * C ^ 4 * (a0 / h + a1 / h ^ 2 + a2 / h ^ 3) := by positivity
        have q3 : a3 * (M3 * C ^ 4 / h ^ 4) = M3 * C ^ 4 * (a3 / h ^ 4) := by ring
        rw [q3]; linarith

set_option maxHeartbeats 1000000 in
theorem Mder (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (h w : ℝ) (t : ℕ) (A B : ℝ) (W Φ Φ1 Φ2 Φ3 : ℝ → ℝ),
    Sys C h w t A B W Φ Φ1 Φ2 Φ3 → K * er h w ≤ 1 → ∀ (g g1 g2 : ℝ → ℝ) (δ₀ ρ δ₂ Y : ℝ), 0 ≤ δ₀ → 0 ≤ ρ → 0 ≤ δ₂ →
    (∀ y ∈ Set.Ioo A B, HasDerivAt g (g1 y) y) → (∀ y ∈ Set.Ioo A B, HasDerivAt g1 (g2 y) y) →
    (∀ y ∈ Set.Ioo A B, y ≤ Y → |g1 y| ≤ δ₀ + ρ * (Y - y)) → (∀ y ∈ Set.Ioo A B, y ≤ Y → |g2 y| ≤ δ₂) → ∀ z ∈ Set.Ioo (A + t + 1) B, z ≤ Y → Y ≤ z + 1 →
    1 / 2 ≤ pf t W Φ z ∧ pf t W Φ z ≤ 3 / 2 ∧
    ∃ M' : ℝ, HasDerivAt (fun y => g y + Ng t W Φ g g1 y / pf t W Φ y) M' z ∧ |M' - g1 z| ≤ K * ((δ₀ + ρ / h) * er h w + δ₂ / h) := by
  obtain ⟨K₁, hK₁, H1⟩ := Sys.pf_bounds C hC
  obtain ⟨M, hM, HM⟩ := moments3 C hC
  have C0 : 0 < C := by linarith
  have K0 : 0 < K₁ := by linarith
  have M0 : 0 < M := by linarith
  set X := 12 * C ^ 2 with hX
  have X0 : 0 < X := by positivity
  refine ⟨4 * C + 2 * K₁ + 2 * (M * X) + 8 * (M * X) * (K₁ + C), by have : 0 < 2 * (M * X) + 8 * (M * X) * (K₁ + C) := by positivity
                                                                    linarith, fun h w t A B W Φ Φ1 Φ2 Φ3 S hs g g1 g2 δ₀ ρ δ₂ Y δ00 ρ0 δ20 d1 d2 b1 b2 z hz zY Yz => ?_⟩
  have h0 := S.h0; have w0 := S.w0; have h1 := S.h1; have w1 := S.w1
  have er0 : 0 < er h w := by rw [er]; positivity
  have hle : h ≤ er h w := by rw [er]; have : 0 < 1 / (w * h ^ 2) := by positivity
                              linarith
  have ile : 1 / (w * h ^ 2) ≤ er h w := by rw [er]; linarith
  have rest : 0 < 2 * (M * X) + 8 * (M * X) * (K₁ + C) := by positivity
  have s1 : 4 * C * h ≤ 1 := by
    have : 4 * C * h ≤ 4 * C * er h w := by gcongr
    have : 0 ≤ (2 * K₁ + (2 * (M * X) + 8 * (M * X) * (K₁ + C))) * er h w := by positivity
    linarith
  have s2 : K₁ * h ≤ 1 / 2 := by
    have : K₁ * h ≤ K₁ * er h w := by gcongr
    have : 0 ≤ (4 * C + (2 * (M * X) + 8 * (M * X) * (K₁ + C))) * er h w := by positivity
    linarith
  obtain ⟨p1, p2, -⟩ := H1 h w t A B W Φ Φ1 Φ2 Φ3 S s1 z hz
  have p1 := abs_le.1 (p1.trans s2)
  have p0 : 1 / 2 ≤ pf t W Φ z := by linarith
  have pp : 0 < pf t W Φ z := by linarith
  have mz := S.mem_z hz
  refine ⟨p0, by linarith, _, (d1 z mz).fun_add ((S.dNg d1 d2 hz).fun_div (S.dpf hz) pp.ne'), ?_⟩
  rw [add_sub_cancel_left]
  -- pointwise bounds
  set δ := δ₀ + ρ / h with hδ
  have δ0 : 0 ≤ δ := by positivity
  have Fb : ∀ y ∈ Set.Ioo A B, |Φ y| ≤ C * h := fun y hy => by
    have := S.lo y hy; have : 0 < h / C := by positivity
    rw [abs_of_pos (by linarith)]; exact S.hi y hy
  set a := δ₀ + ρ with ha
  have a0 : 0 ≤ a := by positivity
  have b1' : ∀ l ≤ t, ∀ u ∈ Set.Icc (z - l) z, |g1 u| ≤ a + ρ * l := fun l hl u hu => by
    have m : u ∈ Set.Ioo A B := ⟨(S.mem_l hz (by omega : l ≤ t + 1)).1.trans_le hu.1, hu.2.trans_lt mz.2⟩
    refine (b1 u m (hu.2.trans zY)).trans ?_
    have := mul_le_mul_of_nonneg_left (by linarith [hu.1] : Y - u ≤ 1 + l) ρ0
    linarith
  have dg : ∀ l ≤ t, |g (z - l) - g z| ≤ (a + ρ * l) * l := fun l hl => by
    have := S.mvt d1 (S.mem_l hz (by omega : l ≤ t + 1)) mz (b1' l hl) (by linarith [Nat.cast_nonneg (α := ℝ) l])
    rwa [sub_sub_cancel, abs_sub_comm] at this
  have dg1 : ∀ l ≤ t, |g1 (z - l) - g1 z| ≤ δ₂ * l := fun l hl => by
    have := S.mvt d2 (S.mem_l hz (by omega : l ≤ t + 1)) mz (K := δ₂) (fun u hu => b2 u ⟨(S.mem_l hz (by omega : l ≤ t + 1)).1.trans_le hu.1, hu.2.trans_lt mz.2⟩ (hu.2.trans zY))
      (by linarith [Nat.cast_nonneg (α := ℝ) l])
    rwa [sub_sub_cancel, abs_sub_comm] at this
  have dF : ∀ l ≤ t, |dl Φ z l| ≤ C / w * l := fun l hl => by
    have := S.dPhi (S.mem_l hz (by omega : l ≤ t + 1)) mz (by linarith [Nat.cast_nonneg (α := ℝ) l])
    rw [sub_sub_cancel] at this
    rw [dl, abs_sub_comm]; exact this
  have C2 : C ≤ C ^ 2 := by nlinarith
  have in1 : ∀ l ≤ t, |g1 (z - l) + (g (z - l) - g z) * Φ (z - l)| ≤ a + (ρ + a * (C * h)) * l + ρ * (C * h) * (l:ℝ) ^ 2 := fun l hl => by
    have m := S.mem_l hz (by omega : l ≤ t + 1)
    have l0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    calc _ ≤ (a + ρ * l) + (a + ρ * l) * l * (C * h) := by
          gcongr
          · exact b1' l hl _ ⟨le_rfl, by linarith⟩
          · exact dg l hl
          · exact Fb _ m
      _ = _ := by ring
  have aδ : a ≤ δ := by
    have : ρ ≤ ρ / h := by rw [le_div_iff₀ h0]; exact mul_le_of_le_one_right ρ0 h1
    rw [ha, hδ]; linarith
  have ρδ : ρ / h ≤ δ := by rw [hδ]; linarith
  have nb : |Ng t W Φ g g1 z| ≤ M * X * (δ / h) := by
    refine (HM h w t A B W Φ Φ1 Φ2 Φ3 S z hz _ a (ρ + a * (C * h)) (ρ * (C * h)) 0 a0 (by positivity) (by positivity) le_rfl (fun l hl => by simpa using in1 l hl)).trans ?_
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ M0.le
    calc a / h + (ρ + a * (C * h)) / h ^ 2 + ρ * (C * h) / h ^ 3 + 0 / h ^ 4 = (1 + C) * (a / h) + (1 + C) * (ρ / h / h) := by field_simp; ring
      _ ≤ (1 + C) * (δ / h) + (1 + C) * (δ / h) := by gcongr
      _ = (2 + 2 * C) * (δ / h) := by ring
      _ ≤ X * (δ / h) := by gcongr; rw [hX]; nlinarith
  have n1b : |Ng1 t W Φ Φ1 g g1 g2 z| ≤ M * X * (δ * er h w + δ₂ / h) := by
    refine (HM h w t A B W Φ Φ1 Φ2 Φ3 S z hz _ δ₂ (2 * (C / w) * a + δ₂ * (C * h)) (C / w * (2 * ρ + a * (C * h))) (C / w * (ρ * (C * h)))
      δ20 (by positivity) (by positivity) (by positivity) (fun l hl => ?_)).trans ?_
    · have m := S.mem_l hz (by omega : l ≤ t + 1)
      have l0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
      refine (abs_add_le _ _).trans ((add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _)))).trans ?_)
      rw [abs_mul, abs_mul, abs_mul]
      calc _ ≤ C / w * l * (a + (ρ + a * (C * h)) * l + ρ * (C * h) * (l:ℝ) ^ 2) + (δ₂ + (δ₂ * l * (C * h) + (a + ρ * l) * l * (C / w))) := by
            gcongr
            · exact dF l hl
            · exact in1 l hl
            · exact b2 _ m (by linarith)
            · exact dg1 l hl
            · exact Fb _ m
            · exact dg l hl
            · exact S.b1 _ m
        _ = _ := by ring
    · rw [mul_assoc M X]; refine mul_le_mul_of_nonneg_left ?_ M0.le
      calc _ = (2 * C + C ^ 2) * (a * (1 / (w * h ^ 2))) + (2 * C + C ^ 2) * (ρ / h * (1 / (w * h ^ 2))) + (1 + C) * (δ₂ / h) := by field_simp; ring
        _ ≤ (2 * C + C ^ 2) * (δ * er h w) + (2 * C + C ^ 2) * (δ * er h w) + (1 + C) * (δ₂ / h) := by gcongr
        _ = (4 * C + 2 * C ^ 2) * (δ * er h w) + (1 + C) * (δ₂ / h) := by ring
        _ ≤ X * (δ * er h w) + X * (δ₂ / h) := by gcongr <;> · rw [hX]; nlinarith
        _ = _ := by ring
  have pf1b : |pf1 t W Φ Φ1 z| ≤ (K₁ + C) * (1 / w) := by
    have a'' := S.b1 z mz
    have e : pf1 t W Φ Φ1 z = (pf1 t W Φ Φ1 z - Φ1 z / 2) + Φ1 z / 2 := by ring
    have er1 : er h w ≤ 1 := by
      have : 1 * er h w ≤ (4 * C + 2 * K₁ + 2 * (M * X) + 8 * (M * X) * (K₁ + C)) * er h w := by gcongr; linarith
      linarith
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    calc _ ≤ K₁ * (1 / w) + C / w / 1 := by gcongr; exact p2.trans (by gcongr); norm_num
      _ = _ := by ring
  have r0 : 0 ≤ δ * er h w + δ₂ / h := by positivity
  have pb : |pf t W Φ z| ≤ 2 := by rw [abs_of_pos pp]; linarith
  have num : |Ng1 t W Φ Φ1 g g1 g2 z * pf t W Φ z - Ng t W Φ g g1 z * pf1 t W Φ Φ1 z|
      ≤ M * X * (δ * er h w + δ₂ / h) * pf t W Φ z + (M * X) * (K₁ + C) * (δ * er h w + δ₂ / h) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos pp]
    refine add_le_add (by gcongr) ?_
    calc _ ≤ M * X * (δ / h) * ((K₁ + C) * (1 / w)) := by gcongr
      _ = M * X * (K₁ + C) * (δ * (1 / (w * h ^ 1))) := by field_simp
      _ ≤ M * X * (K₁ + C) * (δ * er h w + δ₂ / h) := by
        gcongr
        have : 1 / (w * h ^ 1) ≤ 1 / (w * h ^ 2) := by
          have : h ^ 2 ≤ h ^ 1 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
          gcongr
        have a' : δ * (1 / (w * h ^ 1)) ≤ δ * er h w := by gcongr; linarith
        have : 0 ≤ δ₂ / h := by positivity
        linarith
  rw [abs_div, abs_of_pos (pow_pos pp 2), div_le_iff₀ (pow_pos pp 2)]
  refine num.trans ?_
  set R := δ * er h w + δ₂ / h with hR
  set p := pf t W Φ z with hp
  have q1 : 1 ≤ 2 * p := by linarith
  have q2 : 1 ≤ 4 * p ^ 2 := by nlinarith
  have c1 : M * X * R * p ≤ 2 * (M * X) * R * p ^ 2 := by
    calc M * X * R * p = M * X * R * p * 1 := by ring
      _ ≤ M * X * R * p * (2 * p) := by gcongr
      _ = _ := by ring
  have c2 : M * X * (K₁ + C) * R ≤ 8 * (M * X) * (K₁ + C) * R * p ^ 2 := by
    calc M * X * (K₁ + C) * R = M * X * (K₁ + C) * R * 1 := by ring
      _ ≤ M * X * (K₁ + C) * R * (4 * p ^ 2) := by gcongr
      _ ≤ _ := by have : 0 ≤ M * X * (K₁ + C) * R * p ^ 2 := by positivity
                  linarith
  have c3 : 0 ≤ (4 * C + 2 * K₁) * R * p ^ 2 := by positivity
  linarith
end Sys
end Corner
