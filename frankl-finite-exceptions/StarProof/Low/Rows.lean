module

public import StarProof.Low.Mesh
public import StarProof.LargeK.Scalar

@[expose] public section

open Finset
namespace Low
open StarProofLargeK (exp_neg_le)

theorem le_exp_neg {a c : ℝ} (m j : ℕ) (hm : m ≠ 0) (h : a * m = j)
    (h2 : c^m * (2.7182818286:ℝ)^j ≤ 1) : c ≤ Real.exp (-a) := by
  refine le_of_pow_le_pow_left₀ hm (Real.exp_pos _).le ?_
  have he : Real.exp (a * m) ≤ (2.7182818286:ℝ)^j := by
    rw [h, ← mul_one (j:ℝ), Real.exp_nat_mul]
    gcongr
    exact Real.exp_one_lt_d9.le
  rw [← Real.exp_nat_mul, show (m:ℝ) * -a = -(a*m) by ring, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  rcases le_total 0 (c^m) with h3 | h3
  · exact (mul_le_mul_of_nonneg_left he h3).trans h2
  · exact (mul_nonpos_of_nonpos_of_nonneg h3 (Real.exp_pos _).le).trans zero_le_one

/-- Verify the moment estimate directly by clearing the denominator of x.
There is no need to approximate a separate real root at each point. -/
theorem point {p E x ρ : ℝ} (j m : ℕ) (hm : m ≠ 0) (hx : x * m = j) (hE : 1 ≤ E)
    (hr : 0 ≤ ρ) (h : (1 + p * (E - 1))^m ≤ ρ^m * E^j) :
    1 ≤ E ∧ 1 + p * (E - 1) ≤ ρ * E^x := by
  have he := zero_le_one.trans hE
  refine ⟨hE, le_of_pow_le_pow_left₀ hm (mul_nonneg hr (Real.rpow_nonneg he _)) ?_⟩
  rwa [mul_pow, ← Real.rpow_mul_natCast he, hx, Real.rpow_natCast]

/-- A mesh with rational widths can be checked with one integer power.
First bound the exponential once for the entire mesh, then clear all the
width denominators at once. Only a product of rationals remains. -/
theorem mesh_test {a b A B : ℝ} {ρ : ℝ → ℝ} {K : ℕ} {l : List ℝ} (m : ℕ)
    (hA : Real.exp a ≤ A) (hB : B ≤ Real.exp b) (hb : 0 ≤ B)
    (hp : ∀ x, 0 < ρ x) (hc : l.IsChain (· ≤ ·)) (hl : ∀ x ∈ l, x < 1)
    (h : ch (fun x => A + ρ x ^ K) l ^ m < B ^ m) :
    ch (fun x => Real.exp a + ρ x ^ K) l < Real.exp b := by
  refine lt_of_le_of_lt (ch_mono hc hl ?_) ((lt_of_pow_lt_pow_left₀ m hb h).trans_le hB)
  intro x _
  exact ⟨add_nonneg (Real.exp_pos _).le (pow_nonneg (hp x).le _), add_le_add_left hA _⟩

-- The four meshes differ only in the common denominator and the table of ρ.
local macro "check_mesh" m:num ub:ident lb:ident hp:ident rho:ident : tactic =>
  `(tactic| (
    refine mesh_test $m $ub $lb (by norm_num) $hp
      (by norm_num [List.isChain_cons_cons]) (by simp; norm_num) ?_
    simp only [ch, mul_pow]
    simp (disch := exact add_nonneg (by norm_num) (pow_nonneg ($hp _).le _))
      only [← Real.rpow_mul_natCast]
    unfold $rho
    norm_num [Real.rpow_ofNat]))

/-! ### row 1 -/
open Classical in
noncomputable def rho1 (x : ℝ) : ℝ := if x = 0.2 then 0.74423 else if x = 0.3 then 0.56406 else if x = 0.4 then 0.40734 else if x = 0.5 then 0.28206 else if x = 0.6 then 0.1876 else if x = 0.7 then 0.11965 else if x = 0.8 then 0.07271 else 1
open Classical in
noncomputable def E1 (x : ℝ) : ℝ := if x = 0.2 then 12.1 else if x = 0.3 then 20.7 else if x = 0.4 then 32.2 else if x = 0.5 then 48.3 else if x = 0.6 then 72.4 else if x = 0.7 then 112.6 else if x = 0.8 then 193.0 else 1

theorem rho1_pos (x : ℝ) : 0 < rho1 x := by unfold rho1; split_ifs <;> norm_num
theorem rho1_le (x : ℝ) : rho1 x ≤ 1 := by unfold rho1; split_ifs <;> norm_num

theorem E1_ok : ∀ x ∈ ([0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8] : List ℝ), 1 ≤ E1 x ∧ 1 + 0.0203 * (E1 x - 1) ≤ rho1 x * E1 x ^ x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply point 1 5 <;> norm_num [E1, rho1]
  · apply point 3 10 <;> norm_num [E1, rho1]
  · apply point 2 5 <;> norm_num [E1, rho1]
  · apply point 1 2 <;> norm_num [E1, rho1]
  · apply point 3 5 <;> norm_num [E1, rho1]
  · apply point 7 10 <;> norm_num [E1, rho1]
  · apply point 4 5 <;> norm_num [E1, rho1]

theorem num1_1 : ch (fun x => Real.exp (-(2.25*0.51)) + rho1 x ^ 2) [0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8] < Real.exp (-0.51) := by
  have h1 := (Real.exp_le_exp.mpr (by norm_num : -(2.25*0.51) ≤ -((109:ℝ)/95))).trans (exp_neg_le (a := (109:ℝ)/95) (c := 0.317515) 95 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h2 := le_exp_neg (a := 0.51) (c := 0.600489) 100 51 (by norm_num) (by norm_num) (by norm_num)
  check_mesh 10 h1 h2 rho1_pos rho1

theorem num1_2 : ch (fun x => Real.exp (-(2.25*2.025)) + rho1 x ^ 2) [0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8] < Real.exp (-2.025) := by
  have h1 := (Real.exp_le_exp.mpr (by norm_num : -(2.25*2.025) ≤ -((41:ℝ)/9))).trans (exp_neg_le (a := (41:ℝ)/9) (c := 0.010515) 9 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h2 := le_exp_neg (a := 2.025) (c := 0.131992) 40 81 (by norm_num) (by norm_num) (by norm_num)
  check_mesh 10 h1 h2 rho1_pos rho1

theorem row1 {U : ℝ} {K : ℕ} (hU : 0.51 ≤ U) (hK : 2 ≤ K) (hKU : 0.99 * U ≤ K) :
    ch (fun x => Real.exp (-(2.25*U)) + rho1 x ^ K) [0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8] < Real.exp (-U) :=
  two_points (w := (2:ℝ)/2.025) (U1 := 0.51) (U2 := 2.025) (K0 := 2) (by simp [List.isChain_cons_cons]; norm_num) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) rho1_pos rho1_le (by norm_num) (by norm_num) (by norm_num)
    num1_1 num1_2 hU hK (by refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hKU; norm_num)

/-! ### row 2 -/
open Classical in
noncomputable def rho2 (x : ℝ) : ℝ := if x = 0.15 then 0.83911 else if x = 0.3 then 0.56876 else 1
open Classical in
noncomputable def E2 (x : ℝ) : ℝ := if x = 0.15 then 8.3 else if x = 0.3 then 20.1 else 1

theorem rho2_pos (x : ℝ) : 0 < rho2 x := by unfold rho2; split_ifs <;> norm_num
theorem rho2_le (x : ℝ) : rho2 x ≤ 1 := by unfold rho2; split_ifs <;> norm_num

theorem E2_ok : ∀ x ∈ ([0.15, 0.3] : List ℝ), 1 ≤ E2 x ∧ 1 + 0.0209 * (E2 x - 1) ≤ rho2 x * E2 x ^ x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · apply point 3 20 <;> norm_num [E2, rho2]
  · apply point 3 10 <;> norm_num [E2, rho2]

theorem num2_1 : ch (fun x => Real.exp (-(1.5*0.51)) + rho2 x ^ 10) [0.15, 0.3] < Real.exp (-0.51) := by
  have h1 := (Real.exp_le_exp.mpr (by norm_num : -(1.5*0.51) ≤ -((13:ℝ)/17))).trans (exp_neg_le (a := (13:ℝ)/17) (c := 0.465527) 17 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h2 := le_exp_neg (a := 0.51) (c := 0.600489) 100 51 (by norm_num) (by norm_num) (by norm_num)
  check_mesh 20 h1 h2 rho2_pos rho2

theorem num2_2 : ch (fun x => Real.exp (-(1.5*2.15)) + rho2 x ^ 10) [0.15, 0.3] < Real.exp (-2.15) := by
  have h1 := (Real.exp_le_exp.mpr (by norm_num : -(1.5*2.15) ≤ -((129:ℝ)/40))).trans (exp_neg_le (a := (129:ℝ)/40) (c := 0.039772) 40 129 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h2 := le_exp_neg (a := 2.15) (c := 0.116482) 20 43 (by norm_num) (by norm_num) (by norm_num)
  check_mesh 20 h1 h2 rho2_pos rho2

theorem row2 {U : ℝ} {K : ℕ} (hU : 0.51 ≤ U) (hK : 10 ≤ K) (hKU : 4.7 * U ≤ K) :
    ch (fun x => Real.exp (-(1.5*U)) + rho2 x ^ K) [0.15, 0.3] < Real.exp (-U) :=
  two_points (w := (10:ℝ)/2.15) (U1 := 0.51) (U2 := 2.15) (K0 := 10) (by simp [List.isChain_cons_cons]; norm_num) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num) rho2_pos rho2_le (by norm_num) (by norm_num) (by norm_num)
    num2_1 num2_2 hU hK (by refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hKU; norm_num)

/-! ### row 3 -/
open Classical in
noncomputable def rho3 (x : ℝ) : ℝ := if x = 0.1 then 0.93532 else if x = 0.2 then 0.77235 else 1
open Classical in
noncomputable def E3 (x : ℝ) : ℝ := if x = 0.1 then 4.4 else if x = 0.2 then 9.8 else 1

theorem rho3_pos (x : ℝ) : 0 < rho3 x := by unfold rho3; split_ifs <;> norm_num
theorem rho3_le (x : ℝ) : rho3 x ≤ 1 := by unfold rho3; split_ifs <;> norm_num

theorem E3_ok : ∀ x ∈ ([0.1, 0.2] : List ℝ), 1 ≤ E3 x ∧ 1 + 0.0249 * (E3 x - 1) ≤ rho3 x * E3 x ^ x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · apply point 1 10 <;> norm_num [E3, rho3]
  · apply point 1 5 <;> norm_num [E3, rho3]

theorem num3_1 : ch (fun x => Real.exp (-(1.3*0.51)) + rho3 x ^ 22) [0.1, 0.2] < Real.exp (-0.51) := by
  have h1 := (Real.exp_le_exp.mpr (by norm_num : -(1.3*0.51) ≤ -((59:ℝ)/89))).trans (exp_neg_le (a := (59:ℝ)/89) (c := 0.515406) 89 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h2 := le_exp_neg (a := 0.51) (c := 0.600489) 100 51 (by norm_num) (by norm_num) (by norm_num)
  check_mesh 10 h1 h2 rho3_pos rho3

theorem num3_2 : ch (fun x => Real.exp (-(1.3*2.25)) + rho3 x ^ 22) [0.1, 0.2] < Real.exp (-2.25) := by
  have h1 := (Real.exp_le_exp.mpr (by norm_num : -(1.3*2.25) ≤ -((117:ℝ)/40))).trans (exp_neg_le (a := (117:ℝ)/40) (c := 0.053684) 40 117 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h2 := le_exp_neg (a := 2.25) (c := 0.105398) 4 9 (by norm_num) (by norm_num) (by norm_num)
  check_mesh 10 h1 h2 rho3_pos rho3

theorem row3 {U : ℝ} {K : ℕ} (hU : 0.51 ≤ U) (hK : 22 ≤ K) (hKU : 9.8 * U ≤ K) :
    ch (fun x => Real.exp (-(1.3*U)) + rho3 x ^ K) [0.1, 0.2] < Real.exp (-U) :=
  two_points (w := (22:ℝ)/2.25) (U1 := 0.51) (U2 := 2.25) (K0 := 22) (by simp [List.isChain_cons_cons]; norm_num) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num) rho3_pos rho3_le (by norm_num) (by norm_num) (by norm_num)
    num3_1 num3_2 hU hK (by refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hKU; norm_num)

/-! ### row 4 -/
open Classical in
noncomputable def rho4 (x : ℝ) : ℝ := if x = 0.08 then 0.96528 else if x = 0.14 then 0.88319 else 1
open Classical in
noncomputable def E4 (x : ℝ) : ℝ := if x = 0.08 then 3.1 else if x = 0.14 then 5.9 else 1

theorem rho4_pos (x : ℝ) : 0 < rho4 x := by unfold rho4; split_ifs <;> norm_num
theorem rho4_le (x : ℝ) : rho4 x ≤ 1 := by unfold rho4; split_ifs <;> norm_num

theorem E4_ok : ∀ x ∈ ([0.08, 0.14] : List ℝ), 1 ≤ E4 x ∧ 1 + 0.027 * (E4 x - 1) ≤ rho4 x * E4 x ^ x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · apply point 2 25 <;> norm_num [E4, rho4]
  · apply point 7 50 <;> norm_num [E4, rho4]

theorem num4_1 : ch (fun x => Real.exp (-(1.12*0.51)) + rho4 x ^ 82) [0.08, 0.14] < Real.exp (-0.51) := by
  have h1 := (Real.exp_le_exp.mpr (by norm_num : -(1.12*0.51) ≤ -((65:ℝ)/114))).trans (exp_neg_le (a := (65:ℝ)/114) (c := 0.565495) 114 65 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h2 := le_exp_neg (a := 0.51) (c := 0.600489) 100 51 (by norm_num) (by norm_num) (by norm_num)
  check_mesh 50 h1 h2 rho4_pos rho4

theorem num4_2 : ch (fun x => Real.exp (-(1.12*2.55)) + rho4 x ^ 82) [0.08, 0.14] < Real.exp (-2.55) := by
  have h1 := (Real.exp_le_exp.mpr (by norm_num : -(1.12*2.55) ≤ -((217:ℝ)/76))).trans (exp_neg_le (a := (217:ℝ)/76) (c := 0.057561) 76 217 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h2 := le_exp_neg (a := 2.55) (c := 0.07808) 20 51 (by norm_num) (by norm_num) (by norm_num)
  check_mesh 50 h1 h2 rho4_pos rho4

theorem row4 {U : ℝ} {K : ℕ} (hU : 0.51 ≤ U) (hK : 82 ≤ K) (hKU : 32.3 * U ≤ K) :
    ch (fun x => Real.exp (-(1.12*U)) + rho4 x ^ K) [0.08, 0.14] < Real.exp (-U) :=
  two_points (w := (82:ℝ)/2.55) (U1 := 0.51) (U2 := 2.55) (K0 := 82) (by simp [List.isChain_cons_cons]; norm_num) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num) rho4_pos rho4_le (by norm_num) (by norm_num) (by norm_num)
    num4_1 num4_2 hU hK (by refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hKU; norm_num)

end Low
