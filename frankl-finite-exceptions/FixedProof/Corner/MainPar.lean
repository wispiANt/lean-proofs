module

public import FixedProof.Corner.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Lemma 1 of the corner proof: the parameters. -/
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

/-! ### Expansion of `a` and `b` near `ρ = 1` -/

theorem pow_expand (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |y| ≤ 1 → |(1 + y) ^ i - 1 - i * y| ≤ C * y ^ 2 := by
  induction i with
  | zero => exact ⟨0, le_rfl, fun y _ => by simp⟩
  | succ i ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨2 * C + i, by positivity, fun y hy => ?_⟩
    have h1 := h y hy
    have e : (1 + y) ^ (i + 1) - 1 - ((i + 1 : ℕ) : ℝ) * y = (1 + y) * ((1 + y) ^ i - 1 - i * y) + i * y ^ 2 := by
      push_cast; ring
    rw [e]
    have h2 : |1 + y| ≤ 2 := by
      have := abs_le.mp hy; rw [abs_le]; constructor <;> linarith
    calc _ ≤ |1 + y| * |(1 + y) ^ i - 1 - i * y| + i * y ^ 2 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ i * y ^ 2 by positivity)]
      _ ≤ 2 * (C * y ^ 2) + i * y ^ 2 := by gcongr
      _ = _ := by ring

theorem geom_expand (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |y| ≤ 1 →
    |∑ i ∈ range r, (1 + y) ^ i - r - r * (r - 1) / 2 * y| ≤ C * y ^ 2 := by
  choose C h0 h using pow_expand
  refine ⟨∑ i ∈ range r, C i, sum_nonneg fun i _ => h0 i, fun y hy => ?_⟩
  have e : ∑ i ∈ range r, (1 + y) ^ i - r - r * (r - 1) / 2 * y = ∑ i ∈ range r, ((1 + y) ^ i - 1 - i * y) := by
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul]
    have : ∑ i ∈ range r, (i : ℝ) = r * (r - 1) / 2 := by
      induction r with
      | zero => simp
      | succ r ih => rw [sum_range_succ, ih]; push_cast; ring
    rw [this]; simp
  rw [e, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i y hy)

/-- `1 / ∑ (1+y)^i = 1/r - (r-1)/(2r) y + O(y²)` -/
theorem inv_expand (hr : 3 ≤ r) : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ y : ℝ, |y| ≤ δ →
    |pa r (1 + y) - 1 / r + (r - 1) / (2 * r) * y| ≤ C * y ^ 2 := by
  obtain ⟨C, hC, h⟩ := geom_expand r
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  set K : ℝ := r ^ 2 + C with hK
  have K0 : 0 < K := by positivity
  refine ⟨K ^ 2, min (1 / 2) (1 / (2 * K)), by positivity, by positivity, min_le_left _ _, fun y hy => ?_⟩
  have y1 : |y| ≤ 1 / 2 := hy.trans (min_le_left _ _)
  have y2 : |y| ≤ 1 / (2 * K) := hy.trans (min_le_right _ _)
  have h1 := h y (by linarith)
  set A := ∑ i ∈ range r, (1 + y) ^ i with hA
  have ysq : y ^ 2 ≤ |y| := by rw [← sq_abs]; nlinarith [abs_nonneg y]
  -- |A - r| ≤ K |y|
  have h2 : |A - r| ≤ K * |y| := by
    have : A - r = (A - r - r * (r - 1) / 2 * y) + r * (r - 1) / 2 * y := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (r * (r - 1) / 2 : ℝ), abs_of_nonneg (show (0:ℝ) ≤ r * (r - 1) / 2 by
      have : (0:ℝ) ≤ r - 1 := by linarith
      positivity)]
    have : C * y ^ 2 ≤ C * |y| := by gcongr
    have : (r:ℝ) * (r - 1) / 2 * |y| ≤ r ^ 2 * |y| := by gcongr; nlinarith
    rw [hK]; linarith
  have h3 : |A - r| ≤ 1 / 2 := h2.trans (by
    calc K * |y| ≤ K * (1 / (2 * K)) := by gcongr
      _ = 1 / 2 := by field_simp)
  obtain ⟨h4, h5⟩ := abs_le.mp h3
  have A1 : 1 ≤ A := by linarith
  have e : pa r (1 + y) - 1 / r + (r - 1) / (2 * r) * y =
      (-(A - r - r * (r - 1) / 2 * y) + (r - 1) / 2 * y * (A - r)) / (r * A) := by
    unfold pa; rw [← hA]; field_simp; ring
  rw [e, abs_div, abs_of_pos (show 0 < r * A by positivity), div_le_iff₀ (by positivity)]
  have h6 : |(r - 1 : ℝ) / 2 * y * (A - r)| ≤ r * |y| * (K * |y|) := by
    rw [abs_mul, abs_mul]
    gcongr
    rw [abs_of_nonneg (by linarith)]; linarith
  have h7 : r * |y| * (K * |y|) = r * K * y ^ 2 := by rw [← sq_abs]; ring
  have h8 : |-(A - r - r * (r - 1) / 2 * y) + (r - 1) / 2 * y * (A - r)| ≤ C * y ^ 2 + r * K * y ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; linarith
  refine h8.trans ?_
  have h9 : C + r * K ≤ K ^ 2 * (r * A) := by
    have k1 : C ≤ K := by rw [hK]; nlinarith
    have k2 : 1 ≤ K := by rw [hK]; nlinarith
    have k3 : K * r ≤ K ^ 2 * r := mul_le_mul_of_nonneg_right (by nlinarith) hr0.le
    have k4 : K ≤ K ^ 2 * 1 := by nlinarith
    have k5 : K ^ 2 * (r * (1 + 1 / 2)) ≤ K ^ 2 * (r * A) := by gcongr; linarith
    nlinarith
  have := sq_nonneg y
  nlinarith

/-- both expansions in terms of `y = ρ - 1 > 0` -/
theorem ab_expand (hr : 3 ≤ r) : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ y : ℝ, 0 < y → y ≤ δ →
    |1 / r - pa r (1 + y) - (r - 1) / (2 * r) * y| ≤ C * y ^ 2 ∧
    |(1 + y) ^ (r - 1) * pa r (1 + y) - 1 / r - (r - 1) / (2 * r) * y| ≤ C * y ^ 2 := by
  obtain ⟨C, δ, hC, hδ, hδ1, h⟩ := inv_expand hr
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  refine ⟨C + 1, δ, by positivity, hδ, hδ1, fun y hy0 hy => ⟨?_, ?_⟩⟩
  · have := h y (by rwa [abs_of_pos hy0])
    rw [← abs_neg] at this
    have e : -(pa r (1 + y) - 1 / r + (r - 1) / (2 * r) * y) = 1 / r - pa r (1 + y) - (r - 1) / (2 * r) * y := by ring
    rw [e] at this
    nlinarith [sq_nonneg y]
  · -- b is the same function at 1/ρ
    set z : ℝ := -(y / (1 + y)) with hz
    have h1 : 1 + z = (1 + y)⁻¹ := by rw [hz]; field_simp; ring
    have hz1 : |z| ≤ y := by
      rw [hz, abs_neg, abs_of_pos (by positivity)]
      exact div_le_self hy0.le (by linarith)
    have h2 : (1 + y) ^ (r - 1) * pa r (1 + y) = pa r (1 + z) := by
      unfold pa
      have hS : 0 < ∑ i ∈ range r, (1 + y) ^ i := sum_pos (fun i _ => by positivity) ⟨0, mem_range.mpr (by omega)⟩
      have hy1 : (0:ℝ) < 1 + y := by linarith
      have e : ∑ i ∈ range r, (1 + y) ^ i = (1 + y) ^ (r - 1) * ∑ i ∈ range r, (1 + z) ^ i := by
        rw [← sum_range_reflect, mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have hi := mem_range.mp hi
        rw [h1, inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add]
        congr 1; omega
      have hp : (1 + y) ^ (r - 1) ≠ 0 := by positivity
      rw [e, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
    rw [h2]
    have h3 := h z (hz1.trans hy)
    have h4 : |z + y| ≤ y ^ 2 := by
      have : z + y = y ^ 2 / (1 + y) := by rw [hz]; field_simp; ring
      rw [this, abs_of_pos (by positivity)]
      exact div_le_self (by positivity) (by linarith)
    have e : pa r (1 + z) - 1 / r - (r - 1) / (2 * r) * y =
        (pa r (1 + z) - 1 / r + (r - 1) / (2 * r) * z) - (r - 1) / (2 * r) * (z + y) := by ring
    rw [e]
    have k0 : (0:ℝ) ≤ (r - 1) / (2 * r) := div_nonneg (by linarith) (by linarith)
    have k1 : ((r:ℝ) - 1) / (2 * r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h5 : z ^ 2 ≤ y ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg _) hz1 2
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg k0]
    have h6 : (r - 1 : ℝ) / (2 * r) * |z + y| ≤ 1 * y ^ 2 := mul_le_mul k1 h4 (abs_nonneg _) (by norm_num)
    have h7 : C * z ^ 2 ≤ C * y ^ 2 := by gcongr
    linarith

/-! ### Exact consequences of the equations -/

theorem pa_pos (hr : 1 ≤ r) {ρ : ℝ} (hρ : 0 < ρ) : 0 < pa r ρ :=
  inv_pos.mpr (sum_pos (fun i _ => by positivity) ⟨0, mem_range.mpr (by omega)⟩)

namespace Dat
variable (P : Dat r)
include P

theorem r3' : (3:ℝ) ≤ r := by exact_mod_cast P.r3
theorem r0 : (0:ℝ) < r := by linarith [P.r3']
theorem t3' : (3:ℝ) ≤ P.t := by exact_mod_cast P.t3
theorem t0 : (0:ℝ) < P.t := by linarith [P.t3']
theorem n1 : 1 ≤ P.n := P.d1.trans P.dn
theorem n0 : (0:ℝ) < P.n := by exact_mod_cast P.n1
theorem u0 : (0:ℝ) ≤ r * P.d - P.n := by
  have := P.hu
  have : (P.n:ℝ) ≤ ((r * P.d : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this; linarith

theorem a0 : 0 < P.a := by rw [P.ha]; exact pa_pos (by have := P.r3; omega) (by linarith [P.rho1])

/-- `h r n = u + 2 t` -/
theorem h_eq : P.h * (r * P.n) = r * P.d - P.n + 2 * P.t := by
  unfold h hh; have := P.r0; have := P.n0; field_simp

theorem h0 : 0 < P.h := by
  have h1 := P.h_eq; have := P.r0; have := P.n0; have := P.u0; have := P.t0
  by_contra h; push Not at h
  have : P.h * (r * P.n) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
  linarith

theorem two_t : 2 * (P.t:ℝ) ≤ P.h * (r * P.n) := by rw [P.h_eq]; linarith [P.u0]

theorem log_t : 1 ≤ Real.log P.t := by
  rw [Real.le_log_iff_exp_le P.t0]
  have := Real.exp_one_lt_d9; have := P.t3'; linarith

theorem sg_h : P.h ≤ P.sg := by
  unfold sg sigma h; linarith [Real.sqrt_nonneg (Real.log P.t / (P.t * hh r P.n P.d P.t))]

theorem sg0 : 0 < P.sg := P.h0.trans_le P.sg_h

theorem log_le : Real.log P.t ≤ P.sg ^ 2 * (P.t * P.h) := by
  have h1 : √(Real.log P.t / (P.t * P.h)) ≤ P.sg := by
    unfold sg sigma; have := P.h0; unfold h at this ⊢; linarith
  have h2 : 0 < P.t * P.h := mul_pos P.t0 P.h0
  rw [Real.sqrt_le_left P.sg0.le, div_le_iff₀ h2] at h1
  exact h1

theorem t_sg : 1 ≤ P.sg ^ 3 * P.t := by
  have h1 := P.log_le; have h2 := P.log_t; have h3 := P.sg_h
  have : P.sg ^ 2 * (P.t * P.h) ≤ P.sg ^ 2 * (P.t * P.sg) := by have := P.t0; gcongr
  calc (1:ℝ) ≤ P.sg ^ 2 * (P.t * P.sg) := by linarith
    _ = _ := by ring

/-- `(n - w)(b - 1/r) = (u + t)/r` -/
theorem right_eq : (P.n - P.w) * (P.b - 1 / r) = (r * P.d - P.n + P.t) / r := by
  have h1 := P.wt; have h2 := P.wd; have := P.r0
  field_simp; linear_combination r * h2 + h1

theorem left_eq : P.w * (1 / r - P.a) = P.t / r := by
  have h1 := P.wt; have := P.r0
  field_simp; linarith

end Dat

theorem pa_anti (hr : 1 ≤ r) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : pa r y ≤ pa r x := by
  unfold pa
  refine inv_anti₀ (sum_pos (fun i _ => by positivity) ⟨0, mem_range.mpr (by omega)⟩) (sum_le_sum fun i _ => ?_)
  gcongr

theorem pb_eq (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) : x ^ (r - 1) * pa r x = pa r x⁻¹ := by
  unfold pa
  have e : ∑ i ∈ range r, x ^ i = x ^ (r - 1) * ∑ i ∈ range r, x⁻¹ ^ i := by
    rw [← sum_range_reflect, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add]
    congr 1; omega
  have hp : x ^ (r - 1) ≠ 0 := by positivity
  rw [e, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

theorem pb_mono (hr : 1 ≤ r) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : x ^ (r - 1) * pa r x ≤ y ^ (r - 1) * pa r y := by
  rw [pb_eq hr hx, pb_eq hr (hx.trans_le h)]
  exact pa_anti hr (inv_pos.mpr (hx.trans_le h)) (inv_anti₀ hx h)

theorem pa_cont (hr : 1 ≤ r) {l : ℝ} (hl : 0 < l) {u : ℝ} : ContinuousOn (fun y => pa r (1 + y)) (Set.Icc l u) := by
  have h1 : Continuous fun y : ℝ => ∑ i ∈ range r, (1 + y) ^ i :=
    continuous_finsetSum _ fun i _ => (continuous_const.add continuous_id).pow i
  have h2 : ∀ y ∈ Set.Icc l u, (fun y : ℝ => ∑ i ∈ range r, (1 + y) ^ i) y ≠ 0 := fun y hy => by
    have : 0 < 1 + y := by linarith [hy.1]
    have : 0 < ∑ i ∈ range r, (1 + y) ^ i := sum_pos (fun i _ => by positivity) ⟨0, mem_range.mpr (by omega)⟩
    exact this.ne'
  exact h1.continuousOn.inv₀ h2

/-- the crossing point, with `A y ≈ B y ≈ S y` -/
theorem box {A B : ℝ → ℝ} {n T S h : ℝ} (n0 : 0 < n) (T0 : 0 < T) (hh0 : 0 < h) (S1 : 1 / 3 ≤ S) (S2 : S ≤ 1 / 2)
    (ht2 : T ≤ h * n / 2) (cA : ContinuousOn A (Set.Icc h (4 * h))) (cB : ContinuousOn B (Set.Icc h (4 * h)))
    (bd : ∀ y, 0 < y → y ≤ 4 * h → S * y * (99 / 100) ≤ A y ∧ A y ≤ S * y * (101 / 100) ∧
      S * y * (99 / 100) ≤ B y ∧ B y ≤ S * y * (101 / 100)) :
    (∃ y ∈ Set.Icc h (4 * h), 0 < A y ∧ (n - T / A y) * B y = h * n - T) ∧ 0 < A (4 * h) ∧ 0 < B (4 * h) ∧
      T / A (4 * h) ≤ n ∧ h * n - T < (n - T / A (4 * h)) * B (4 * h) := by
  obtain ⟨p1, p2, p3, p4⟩ := bd h hh0 (by linarith)
  obtain ⟨q1, q2, q3, q4⟩ := bd (4 * h) (by linarith) le_rfl
  have hSh : 0 < S * h := mul_pos (by linarith) hh0
  have posA : ∀ y ∈ Set.Icc h (4 * h), 0 < A y := fun y hy => by
    have := (bd y (by linarith [hy.1]) hy.2).1
    have : 0 < S * y := mul_pos (by linarith) (by linarith [hy.1])
    linarith
  have hG : ContinuousOn (fun y => (n - T / A y) * B y) (Set.Icc h (4 * h)) :=
    (continuousOn_const.sub (continuousOn_const.div cA fun y hy => (posA y hy).ne')).mul cB
  have nh : 0 < h * n := by positivity
  have hA := posA h ⟨le_rfl, by linarith⟩
  have hA4 := posA (4 * h) ⟨by linarith, le_rfl⟩
  have e5 : S * (h * n) ≤ 1 / 2 * (h * n) := by gcongr
  have e6 : 1 / 3 * (h * n) ≤ S * (h * n) := by gcongr
  have G1 : (n - T / A h) * B h ≤ h * n - T := by
    have e2 : 98 / 100 ≤ B h / A h := by rw [le_div_iff₀ hA]; linarith
    have e3 := mul_le_mul_of_nonneg_left e2 T0.le
    have e4 : n * B h ≤ n * (S * h * (101 / 100)) := by gcongr
    have e1 : (n - T / A h) * B h = n * B h - T * (B h / A h) := by ring
    rw [e1]; linarith
  have G2 : h * n - T < (n - T / A (4 * h)) * B (4 * h) := by
    have e2 : B (4 * h) / A (4 * h) ≤ 103 / 100 := by rw [div_le_iff₀ hA4]; linarith
    have e3 := mul_le_mul_of_nonneg_left e2 T0.le
    have e4 : n * (S * (4 * h) * (99 / 100)) ≤ n * B (4 * h) := by gcongr
    have e1 : (n - T / A (4 * h)) * B (4 * h) = n * B (4 * h) - T * (B (4 * h) / A (4 * h)) := by ring
    rw [e1]; linarith
  refine ⟨?_, hA4, by linarith, ?_, G2⟩
  · obtain ⟨y, hy, hGy⟩ := intermediate_value_Icc (by linarith : h ≤ 4 * h) hG ⟨G1, G2.le⟩
    exact ⟨y, hy, posA y hy, hGy⟩
  · rw [div_le_iff₀ hA4]
    have e4 : n * (S * (4 * h) * (99 / 100)) ≤ n * A (4 * h) := by gcongr
    linarith

/-- constants for the location of the solution, `y = ρ - 1` -/
theorem solve (hr : 3 ≤ r) : ∃ C s : ℝ, 1 ≤ C ∧ 0 < s ∧ s ≤ 1 / 2 ∧ ∀ n d t : ℕ, 3 ≤ t → 1 ≤ d → d ≤ n → n ≤ r * d →
    hh r n d t ≤ s → (∃ P : Dat r, P.n = n ∧ P.d = d ∧ P.t = t) ∧ ∀ P : Dat r, P.n = n → P.d = d → P.t = t →
      P.ρ - 1 ≤ 4 * P.h ∧ |1 / r - P.a - (r - 1) / (2 * r) * (P.ρ - 1)| ≤ C * (P.ρ - 1) ^ 2 ∧
      |P.b - 1 / r - (r - 1) / (2 * r) * (P.ρ - 1)| ≤ C * (P.ρ - 1) ^ 2 := by
  obtain ⟨C, δ, hC, hδ, hδ1, hE⟩ := ab_expand hr
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hr1 : 1 ≤ r := by omega
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (r - 1) / (2 * r) := ⟨_, rfl⟩
  have S1 : 1 / 3 ≤ S := by rw [hS, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have S2 : S ≤ 1 / 2 := by rw [hS, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [← hS] at hE ⊢
  refine ⟨C + 1, min (1 / 2) (min (δ / 4) (1 / (10000 * (C + 1)))), by linarith, by positivity, min_le_left _ _,
    fun n d t ht hd hdn hu hh1 => ?_⟩
  obtain ⟨h, hhd⟩ : ∃ h, h = hh r n d t := ⟨_, rfl⟩
  have h2 : h ≤ δ / 4 := by rw [hhd]; exact hh1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : h ≤ 1 / (10000 * (C + 1)) := by rw [hhd]; exact hh1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have n0 : (0:ℝ) < n := by exact_mod_cast hd.trans hdn
  have t0 : (3:ℝ) ≤ t := by exact_mod_cast ht
  have u0 : (n:ℝ) ≤ r * d := by exact_mod_cast hu
  have hdef : h * (r * n) = r * d - n + 2 * t := by rw [hhd]; unfold hh; field_simp
  have hh0 : 0 < h := by
    by_contra hcon; push Not at hcon
    have : h * (r * n) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon (by positivity)
    linarith
  have h3' : 10000 * (C * h) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at h3; nlinarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = t / r := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  have ht2 : T ≤ h * n / 2 := by rw [hT, div_le_div_iff₀ hr0 (by norm_num)]; nlinarith
  have huT : (r * d - n + t) / r = h * n - T := by rw [hT]; field_simp; linarith
  -- bounds for a, b at y ≤ 4 h
  have bd : ∀ y : ℝ, 0 < y → y ≤ 4 * h → S * y * (99 / 100) ≤ 1 / r - pa r (1 + y) ∧
      1 / r - pa r (1 + y) ≤ S * y * (101 / 100) ∧
      S * y * (99 / 100) ≤ (1 + y) ^ (r - 1) * pa r (1 + y) - 1 / r ∧
      (1 + y) ^ (r - 1) * pa r (1 + y) - 1 / r ≤ S * y * (101 / 100) := by
    intro y h4 h5
    obtain ⟨e1, e2⟩ := hE y (by linarith) (by linarith)
    have e3 : C * y ^ 2 ≤ S * y * (1 / 100) := by
      have : C * y ≤ 4 / 10000 := by nlinarith
      nlinarith
    obtain ⟨e4, e5⟩ := abs_le.mp e1
    obtain ⟨e6, e7⟩ := abs_le.mp e2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have cA := pa_cont hr1 hh0 (u := 4 * h)
  obtain ⟨⟨y, hy, hA, hGy⟩, A4, B4, w2, G2⟩ := box (A := fun y => 1 / r - pa r (1 + y))
    (B := fun y => (1 + y) ^ (r - 1) * pa r (1 + y) - 1 / r) n0 T0 hh0 S1 S2 ht2 (continuousOn_const.sub cA)
    ((ContinuousOn.mul (((continuous_const.add continuous_id).pow _).continuousOn) cA).sub continuousOn_const) bd
  beta_reduce at hA hGy A4 B4 w2 G2
  constructor
  · have hA' : 0 < 1 - r * pa r (1 + y) := by
      have : r * (1 / r - pa r (1 + y)) = 1 - r * pa r (1 + y) := by field_simp
      rw [← this]; positivity
    have hw : t / (1 - r * pa r (1 + y)) = T / (1 / r - pa r (1 + y)) := by
      rw [hT]; field_simp
    refine ⟨⟨n, d, t, 1 + y, pa r (1 + y), (1 + y) ^ (r - 1) * pa r (1 + y), t / (1 - r * pa r (1 + y)), hr, ht, hd, hdn, hu,
      by linarith [hy.1], rfl, rfl, by field_simp, ?_⟩, rfl, rfl, rfl⟩
    have e1 := hGy
    rw [← huT, ← hw] at e1
    have e2 : t / (1 - r * pa r (1 + y)) * (1 - r * pa r (1 + y)) = t := by field_simp
    obtain ⟨w, hw⟩ : ∃ w, w = (t:ℝ) / (1 - r * pa r (1 + y)) := ⟨_, rfl⟩
    rw [← hw] at e1 e2 ⊢
    field_simp at e1
    refine mul_left_cancel₀ hr0.ne' ?_
    linear_combination e1 - e2
  · intro P hn hd' ht'
    have hP : P.h = h := by unfold Dat.h; rw [hn, hd', ht', hhd]
    have h4 : P.ρ - 1 ≤ 4 * h := by
      by_contra hcon; push Not at hcon
      have k1 : pa r P.ρ ≤ pa r (1 + 4 * h) := pa_anti hr1 (by linarith) (by linarith)
      have k2 := pb_mono hr1 (show (0:ℝ) < 1 + 4 * h by linarith) (show 1 + 4 * h ≤ P.ρ by linarith)
      rw [← P.ha] at k1 k2; rw [← P.hb] at k2
      have k3 := P.left_eq; have k4 := P.right_eq
      rw [ht', ← hT] at k3
      rw [hn, hd', ht', huT] at k4
      have hAP : 0 < 1 / r - P.a := by linarith
      have k5 : P.w ≤ T / (1 / r - pa r (1 + 4 * h)) := by
        rw [← k3, le_div_iff₀ A4]
        have : 0 < P.w := by
          by_contra h; push Not at h
          have := mul_nonpos_of_nonpos_of_nonneg h hAP.le
          linarith
        gcongr
      have k6 := mul_le_mul (sub_le_sub_left k5 (n:ℝ)) (sub_le_sub_right k2 (1 / (r:ℝ))) B4.le (by linarith)
      linarith
    obtain ⟨e1, e2⟩ := hE (P.ρ - 1) (by linarith [P.rho1]) (by linarith)
    rw [show 1 + (P.ρ - 1) = P.ρ by ring, ← P.ha] at e1 e2
    rw [← P.hb] at e2
    have := sq_nonneg (P.ρ - 1)
    exact ⟨by rw [hP]; exact h4, by linarith, by linarith⟩

theorem dat_exists (r : ℕ) (hr : 3 ≤ r) : ∃ s : ℝ, 0 < s ∧ ∀ n d t : ℕ, 3 ≤ t → 1 ≤ d → d ≤ n → n ≤ r * d →
    sigma r n d t ≤ s → ∃ P : Dat r, P.n = n ∧ P.d = d ∧ P.t = t := by
  obtain ⟨C, s, -, hs, -, h⟩ := solve hr
  refine ⟨s, hs, fun n d t h1 h2 h3 h4 h5 => (h n d t h1 h2 h3 h4 (le_trans ?_ h5)).1⟩
  unfold sigma; linarith [Real.sqrt_nonneg (Real.log t / (t * hh r n d t))]

end Corner
