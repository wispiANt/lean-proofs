module

public import StarProof.Slices.Tails

@[expose] public section

open Finset
namespace Sel

/-- upper bound of `exp (-u)` through a partial sum of the series of `exp u` -/
theorem exp_neg_le {u v : ℝ} (n : ℕ) (hu : 0 ≤ u) (h : 1 ≤ v * ∑ i ∈ range n, u^i / (i.factorial : ℝ)) :
    Real.exp (-u) ≤ v := by
  have h1 := Real.sum_le_exp_of_nonneg hu n
  have h0 : 0 ≤ ∑ i ∈ range n, u^i / (i.factorial : ℝ) := sum_nonneg fun i _ => by positivity
  have hv : 0 < v := by
    by_contra hn; push Not at hn
    have := mul_nonpos_of_nonpos_of_nonneg hn h0; linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hv, ← one_div, div_le_iff₀ hv]
  have := mul_le_mul_of_nonneg_left h1 hv.le
  linarith

/-- upper bound of `exp u` through its half -/
theorem exp_le_sq {u v w : ℝ} (hu : 0 ≤ u) (hu2 : u ≤ 2) (h : (∑ m ∈ range 9, (u/2)^m / (m.factorial:ℝ)) +
    (u/2)^9 * ((9:ℕ)+1) / ((9:ℕ).factorial * (9:ℕ)) ≤ v) (hw : v^2 ≤ w) : Real.exp u ≤ w := by
  have h1 := Real.exp_bound' (x := u/2) (by linarith) (by linarith) (n := 9) (by norm_num)
  have e : Real.exp u = Real.exp (u/2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le (h1.trans h) 2).trans hw

structure Row (ρ l lam θ : ℝ) : Prop where
  θ0 : 0.7 ≤ θ
  θ1 : θ ≤ 1.2
  lam0 : 0 ≤ lam
  hT : lam ≤ (Real.exp θ - 1) * (1 - ρ/0.51)
  hlam : lam * ρ ≤ 0.0233
  c62 : Real.exp (θ + ((Real.exp θ - 1) * ρ - (1 - Real.exp (-(θ/20)))) * 62) +
    Real.exp (0.76*θ - 0.02*θ*l + (Real.exp θ - 1) * ρ * 62) ≤ 0.98
  cl : Real.exp (θ + ((Real.exp θ - 1) * ρ - (1 - Real.exp (-(θ/20)))) * l) +
    Real.exp (-(0.23*θ) + ((Real.exp θ - 1) * ρ * l - 0.02*θ*l)) ≤ 0.98

/-- a row from numerical bounds: `Tl ≤ e^θ - 1 ≤ T`, `e^{-θ/20} ≤ g`, and `δ` bounds `T ρ l - .02 θ l` -/
theorem Row.mk' {ρ l lam θ ρ0 Tl T g δ u1 u2 u3 u4 v1 v2 v3 v4 : ℝ} (hρ : 0 ≤ ρ) (hρ0 : ρ ≤ ρ0) (hl : 194 ≤ l)
    (θ0 : 0.7 ≤ θ) (θ1 : θ ≤ 1.2) (lam0 : 0 ≤ lam) (hTl : 1 + Tl ≤ Real.exp θ) (hT : Real.exp θ ≤ 1 + T)
    (hg : Real.exp (-(θ/20)) ≤ g) (hδ : T * ρ * l - 0.02*θ*l ≤ δ) (q0 : ρ0 ≤ 0.51) (q0' : 0 ≤ Tl) (q1 : lam ≤ Tl * (1 - ρ0/0.51))
    (q2 : lam * ρ0 ≤ 0.0233) (q3 : T * ρ0 ≤ 1 - g)
    (h1 : θ + (T * ρ0 - (1 - g)) * 62 ≤ -u1) (h2 : 0.76*θ - 0.02*θ*194 + T * ρ0 * 62 ≤ -u2)
    (h3 : θ + (T * ρ0 - (1 - g)) * 194 ≤ -u3) (h4 : -(0.23*θ) + δ ≤ -u4)
    (e1 : Real.exp (-u1) ≤ v1) (e2 : Real.exp (-u2) ≤ v2) (e3 : Real.exp (-u3) ≤ v3) (e4 : Real.exp (-u4) ≤ v4)
    (s1 : v1 + v2 ≤ 0.98) (s2 : v3 + v4 ≤ 0.98) : Row ρ l lam θ := by
  have hT0 : 0 ≤ Real.exp θ - 1 := by linarith
  have hT1 : (Real.exp θ - 1) * ρ ≤ T * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ
  have hT2 : T * ρ ≤ T * ρ0 := mul_le_mul_of_nonneg_left hρ0 (by linarith)
  have hl0 : 0 ≤ l := by linarith
  refine ⟨θ0, θ1, lam0, ?_, ?_, ?_, ?_⟩
  · refine q1.trans (mul_le_mul (by linarith) ?_ ?_ hT0)
    · have := div_le_div_of_nonneg_right hρ0 (by norm_num : (0:ℝ) ≤ 0.51); linarith
    · have : ρ0/0.51 ≤ 1 := by rw [div_le_one (by norm_num)]; exact q0
      linarith
  · exact (mul_le_mul_of_nonneg_left hρ0 lam0).trans q2
  · refine (add_le_add ((Real.exp_le_exp.mpr (le_trans ?_ h1)).trans e1) ((Real.exp_le_exp.mpr (le_trans ?_ h2)).trans e2)).trans s1
    · have := mul_le_mul_of_nonneg_right (by linarith : (Real.exp θ - 1) * ρ - (1 - Real.exp (-(θ/20))) ≤ T * ρ0 - (1 - g))
        (by norm_num : (0:ℝ) ≤ 62)
      linarith
    · have := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 0.02*θ)
      have := hT1.trans hT2
      linarith
  · refine (add_le_add ((Real.exp_le_exp.mpr (le_trans ?_ h3)).trans e3) ((Real.exp_le_exp.mpr (le_trans ?_ h4)).trans e4)).trans s2
    · have a1 := mul_le_mul_of_nonneg_right (by linarith : (Real.exp θ - 1) * ρ - (1 - Real.exp (-(θ/20))) ≤ T * ρ0 - (1 - g)) hl0
      have a2 := mul_le_mul_of_nonpos_left hl (by linarith : T * ρ0 - (1 - g) ≤ 0)
      linarith
    · have := mul_le_mul_of_nonneg_right hT1 hl0
      linarith

theorem delta0 {T ρ ρ0 θ l : ℝ} (hT : 0 ≤ T) (hρ : ρ ≤ ρ0) (h : T * ρ0 ≤ 0.02*θ) (hl : 194 ≤ l) :
    T * ρ * l - 0.02*θ*l ≤ 0 := by
  have h1 := mul_le_mul_of_nonneg_left hρ hT
  have := mul_le_mul_of_nonneg_right (h1.trans h) (by linarith : 0 ≤ l)
  linarith

macro "xn" n:num : tactic => `(tactic| exact exp_neg_le $n (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
macro "xl" : tactic => `(tactic| (refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 12); norm_num [sum_range_succ, Nat.factorial]))

theorem row1 {ρ l : ℝ} (hρ : 0 ≤ ρ) (h0 : ρ ≤ 0.0103052) (hl : 194 ≤ l) : Row ρ l 2.25 1.193 :=
  Row.mk' (T := 2.29697) (Tl := 2.29695) (g := 0.942095) (δ := 0) (u1 := 0.929) (u2 := 2.254) (u3 := 5.448) (u4 := 0.274)
    (v1 := 0.396) (v2 := 0.106) (v3 := 0.005) (v4 := 0.761) hρ h0 hl (by norm_num) (by norm_num) (by norm_num)
    (by xl) (exp_le_sq (v := 1.815753) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num))
    (by rw [show (1.193/20 : ℝ) = 1193/20000 by norm_num]; xn 6)
    (delta0 (by norm_num) h0 (by norm_num) hl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by xn 14) (by xn 14) (by xn 18) (by xn 8) (by norm_num) (by norm_num)

theorem row2 {ρ l : ℝ} (hρ : 0 ≤ ρ) (h0 : ρ ≤ 0.0106115) (hl : 194 ≤ l) : Row ρ l 1.5 0.93 :=
  Row.mk' (T := 1.53452) (Tl := 1.5345) (g := 0.954565) (δ := 0) (u1 := 0.877) (u2 := 1.892) (u3 := 4.725) (u4 := 0.213)
    (v1 := 0.417) (v2 := 0.151) (v3 := 0.009) (v4 := 0.809) hρ h0 hl (by norm_num) (by norm_num) (by norm_num)
    (by xl) (exp_le_sq (v := 1.592015) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num))
    (by rw [show (0.93/20 : ℝ) = 93/2000 by norm_num]; xn 6)
    (delta0 (by norm_num) h0 (by norm_num) hl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by xn 14) (by xn 14) (by xn 18) (by xn 8) (by norm_num) (by norm_num)

theorem row3 {ρ l : ℝ} (hρ : 0 ≤ ρ) (h0 : ρ ≤ 0.0126583) (hl : 194 ≤ l) : Row ρ l 1.3 0.8473 :=
  Row.mk' (T := 1.33335) (Tl := 1.33333) (g := 0.95852) (δ := 0) (u1 := 0.678) (u2 := 1.597) (u3 := 3.925) (u4 := 0.194)
    (v1 := 0.508) (v2 := 0.203) (v3 := 0.02) (v4 := 0.824) hρ h0 hl (by norm_num) (by norm_num) (by norm_num)
    (by xl) (exp_le_sq (v := 1.527528) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num))
    (by rw [show (0.8473/20 : ℝ) = 8473/200000 by norm_num]; xn 6)
    (delta0 (by norm_num) h0 (by norm_num) hl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by xn 14) (by xn 14) (by xn 18) (by xn 8) (by norm_num) (by norm_num)

theorem row4 {ρ l : ℝ} (hρ : 0 ≤ ρ) (h0 : ρ ≤ 0.0131713) (hl : 194 ≤ l) : Row ρ l 1.12 0.766 :=
  Row.mk' (T := 1.15115) (Tl := 1.15114) (g := 0.962425) (δ := 0) (u1 := 0.623) (u2 := 1.449) (u3 := 3.582) (u4 := 0.176)
    (v1 := 0.537) (v2 := 0.235) (v3 := 0.028) (v4 := 0.839) hρ h0 hl (by norm_num) (by norm_num) (by norm_num)
    (by xl) (exp_le_sq (v := 1.466679) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num))
    (by rw [show (0.766/20 : ℝ) = 383/10000 by norm_num]; xn 6)
    (delta0 (by norm_num) h0 (by norm_num) hl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by xn 14) (by xn 14) (by xn 18) (by xn 8) (by norm_num) (by norm_num)

theorem row5 {ρ l : ℝ} (hρ : 0 ≤ ρ) (h0 : ρ ≤ 0.0136848) (hl : 194 ≤ l) (hx : ρ * l ≤ 200 * 0.0136848) : Row ρ l 1.12 0.766 :=
  Row.mk' (T := 1.15115) (Tl := 1.15114) (g := 0.962425) (δ := 0.08666) (u1 := 0.586) (u2 := 1.413) (u3 := 3.467) (u4 := 0.089)
    (v1 := 0.557) (v2 := 0.244) (v3 := 0.032) (v4 := 0.915) hρ h0 hl (by norm_num) (by norm_num) (by norm_num)
    (by xl) (exp_le_sq (v := 1.466679) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num))
    (by rw [show (0.766/20 : ℝ) = 383/10000 by norm_num]; xn 6)
    (by rcases le_total l 200 with h | h
        · have a1 : ρ * l ≤ 0.0136848 * l := mul_le_mul_of_nonneg_right h0 (by linarith)
          norm_num at *; linarith
        · norm_num at *; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by xn 14) (by xn 14) (by xn 18) (by xn 8) (by norm_num) (by norm_num)

/-- the individual tail: `r e^{lam ρ r}` against `.0760 (l-1)` -/
theorem tail_num {r l lam ρ U : ℝ} (hr : 200 ≤ r) (hl : 0.973 * r ≤ l) (hlr : l ≤ r) (hU : U ≤ ρ * r) (h0 : 0 ≤ lam)
    (h : lam * ρ ≤ 0.0233) : l * Real.exp (-(0.07608 * (l - 1))) ≤ 0.01 * Real.exp (-(lam * U)) := by
  have h1 : lam * U ≤ 0.0233 * r := by
    have := mul_le_mul_of_nonneg_left hU h0
    have := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ r)
    linarith
  have h2 : l * Real.exp (-(0.05033 * r)) ≤ 0.01 := by
    have a1 : Real.exp (-10.066) ≤ 0.0000432 := by xn 34
    have a2 := Real.add_one_le_exp (0.05033 * r - 10.066)
    have e : Real.exp (-(0.05033 * r)) = Real.exp (-10.066) * (Real.exp (0.05033 * r - 10.066))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have a3 := Real.exp_pos (0.05033 * r - 10.066)
    rw [e, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ a3]
    have a4 : l * Real.exp (-10.066) ≤ r * 0.0000432 := mul_le_mul hlr a1 (Real.exp_pos _).le (by linarith)
    norm_num at *; linarith
  have e : 0.01 * Real.exp (-(lam * U)) ≥ l * Real.exp (-(0.05033 * r)) * Real.exp (-(lam * U)) :=
    mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  refine le_trans ?_ e
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
  norm_num at *; linarith

/-- the two failure bounds together, by convexity in `A` on `[62, l]` -/
theorem Row.fail {ρ l lam θ A : ℝ} (w : Row ρ l lam θ) (h1 : 62 ≤ A) (h2 : A ≤ l) (hl : 194 ≤ l) :
    Real.exp (θ + ((Real.exp θ - 1) * ρ - (1 - Real.exp (-(θ/20)))) * A) +
    Real.exp (0.76*θ - 0.02*θ*l + (Real.exp θ - 1) * ρ * A - 0.99*θ*A/l) ≤ 0.98 := by
  have hl0 : 0 < l := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (A - 62)/(l - 62) := ⟨_, rfl⟩
  have m0 : 0 ≤ μ := by rw [hμ]; exact div_nonneg (by linarith) (by linarith)
  have m1 : μ ≤ 1 := by rw [hμ, div_le_one (by linarith)]; linarith
  have e : A = (1-μ) * 62 + μ * l := by
    have : l - 62 ≠ 0 := by linarith
    rw [hμ]; field_simp; ring
  have conv : ∀ a b : ℝ, Real.exp (a + b * A) ≤ (1-μ) * Real.exp (a + b * 62) + μ * Real.exp (a + b * l) := by
    intro a b
    have := convexOn_exp.2 (Set.mem_univ (a + b * 62)) (Set.mem_univ (a + b * l)) (by linarith : 0 ≤ 1-μ) m0 (by ring)
    simp only [smul_eq_mul] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; rw [e]; ring
  have c1 := conv θ ((Real.exp θ - 1) * ρ - (1 - Real.exp (-(θ/20))))
  have c2 := conv (0.76*θ - 0.02*θ*l) ((Real.exp θ - 1) * ρ - 0.99*θ/l)
  have e2 : 0.76*θ - 0.02*θ*l + (Real.exp θ - 1) * ρ * A - 0.99*θ*A/l =
      0.76*θ - 0.02*θ*l + ((Real.exp θ - 1) * ρ - 0.99*θ/l) * A := by ring
  have d1 : Real.exp (0.76*θ - 0.02*θ*l + ((Real.exp θ - 1) * ρ - 0.99*θ/l) * 62) ≤
      Real.exp (0.76*θ - 0.02*θ*l + (Real.exp θ - 1) * ρ * 62) := by
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ 0.99*θ/l := div_nonneg (by have := w.θ0; norm_num at *; linarith) hl0.le
    linarith
  have d2 : 0.76*θ - 0.02*θ*l + ((Real.exp θ - 1) * ρ - 0.99*θ/l) * l =
      -(0.23*θ) + ((Real.exp θ - 1) * ρ * l - 0.02*θ*l) := by field_simp; ring
  rw [d2] at c2
  have f1 := mul_le_mul_of_nonneg_left w.c62 (by linarith : 0 ≤ 1-μ)
  have f2 := mul_le_mul_of_nonneg_left w.cl m0
  have f3 := mul_le_mul_of_nonneg_left d1 (by linarith : 0 ≤ 1-μ)
  rw [e2]
  linarith

theorem one_sub_exp {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 0.01) : 0.99 * y ≤ 1 - Real.exp (-y) := by
  have h2 : Real.exp (-y) ≤ 1/(1+y) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp y])
  have h3 : 1/(1+y) ≤ 1 - 0.99*y := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h1 h0
    norm_num at *; nlinarith
  linarith

end Sel
