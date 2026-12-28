module

public import Price

@[expose] public section

/-! Section 3. The blue comparison can use the power chord directly at
exponents j and k, with no auxiliary multiplier λ. -/
open Finset
noncomputable section
namespace TwoColours

/-- Discrete convexity of powers, valid on both sides of one. -/
theorem power_chord {z : ℝ} (hz : 0 ≤ z) {j k : ℕ} (hjk : j ≤ k) :
    (k:ℝ) * (z^j-1) ≤ j * (z^k-1) := by
  have slope (i : ℕ) : z^i-1 ≤ i * (z^(i+1)-z^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      have h : z^(i+1)-z^i ≤ z^(i+2)-z^(i+1) := by
        rw [pow_succ z (i+1), pow_succ z i]
        linarith only [mul_nonneg (pow_nonneg hz i) (sq_nonneg (z-1))]
      linarith only [ih, h, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) i)]
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    by_cases hk : k = 0
    · have hj : j = 0 := by omega
      simp [hj]
    have hp : (0:ℝ) < k := by positivity
    have hs : z^j-1 ≤ j * (z^(k+1)-z^k) := by
      apply (mul_le_mul_iff_right₀ hp).mp
      linarith only [ih, mul_le_mul_of_nonneg_left (slope k) (Nat.cast_nonneg (α := ℝ) j)]
    push_cast
    linarith only [hs,ih]

theorem crossed_chord {u w : ℝ} (hu : 0 < u) (hu' : u < 1) (hw : 1 < w)
    {j k : ℕ} (hk : 0 < k) (hj : j ≤ k) :
    (1-u^k) * (w^j-1) ≤ (w^k-1) * (1-u^j) := by
  have h1 := power_chord hu.le hj
  have h2 := power_chord (show 0 ≤ w by linarith) hj
  have h3 : 0 ≤ 1-u^k := sub_nonneg.mpr (pow_le_one₀ hu.le hu'.le)
  have h4 : 0 ≤ w^k-1 := sub_nonneg.mpr (one_le_pow₀ hw.le)
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < k by positivity)).mp
  linarith only [mul_le_mul_of_nonneg_left h1 h4, mul_le_mul_of_nonneg_left h2 h3]

/-- Blue endpoint loads P(w)>1 and P(u)+uB>1 force β U < Y V.
We first clear both denominators by u w^k. -/
theorem blue_comparison {ι : Type} (T : Finset ι) (b : ι → ℝ) (j : ι → ℕ)
    {k : ℕ} (hk : 0 < k) (hj : ∀ i ∈ T, j i ≤ k) (hb : ∀ i ∈ T, 0 ≤ b i)
    {u w B : ℝ} (hu : 0 < u) (hu' : u < 1) (hw : 1 < w)
    (hwFail : 1 < ∑ i ∈ T, b i * w^(j i))
    (huFail : 1 < (∑ i ∈ T, b i * u^(j i)) + u * B) :
    (1 - ∑ i ∈ T, b i) * (w^k-u^k) < u * B * (w^k-1) := by
  have h : (1-u^k) * ((∑ i ∈ T, b i * w^(j i)) - ∑ i ∈ T, b i) ≤
      (w^k-1) * ((∑ i ∈ T, b i) - ∑ i ∈ T, b i * u^(j i)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (crossed_chord hu hu' hw hk (hj i hi)) (hb i hi)]
  have h1 : 0 ≤ 1-u^k := sub_nonneg.mpr (pow_le_one₀ hu.le hu'.le)
  have h2 : 0 < w^k-1 := sub_pos.mpr (one_lt_pow₀ hw hk.ne')
  linarith only [h, mul_le_mul_of_nonneg_left hwFail.le h1, mul_lt_mul_of_pos_left huFail h2]

/-- Last-hub obstruction after the two red displacements have been chosen.
The two identities for C are equation (pivot-C). -/
theorem endpoint_price {ι : Type} (T : Finset ι) (b : ι → ℝ) (j : ι → ℕ)
    {n : ℕ} (hj : ∀ i ∈ T, j i ≤ n+1) (hb : ∀ i ∈ T, 0 ≤ b i)
    {u w B : ℝ} (hu : 0 < u) (hu' : u < 1) (hw : 1 < w)
    (hwFail : 1 < ∑ i ∈ T, b i * w^(j i))
    (huFail : 1 < (∑ i ∈ T, b i * u^(j i)) + u * B)
    {β Y X α f g C : ℝ} (hβ : β = 1 - ∑ i ∈ T, b i) (hB : B = Y + β)
    (hx : 0 < X+f) (ha : f < α) (hc : 0 < C)
    (h1 : C = (X+f)*(Y+g)) (h2 : C = (α-f)*(β-g)) :
    g/C < price (1-1/w^(n+1)) (1/u-1 + 1/w^(n+1)*(1-u^n)) X α f := by
  have h := blue_comparison T b j (Nat.succ_pos n) hj hb hu hu' hw hwFail huFail
  rw [← hβ,hB, Nat.succ_eq_add_one, pow_succ u] at h
  have hw0 : 0 < w := by linarith
  let V := 1-1/w^(n+1)
  let U := 1/u-1 + 1/w^(n+1)*(1-u^n)
  have hratio : β*U < Y*V := by
    unfold V U
    field_simp
    linarith only [h]
  have hs : 0 < V+U := by
    have hv : 0 < V := sub_pos.mpr ((div_lt_iff₀ (by positivity : 0 < w^(n+1))).mpr
      (by simpa using one_lt_pow₀ hw (Nat.succ_ne_zero n)))
    have h3 : 0 < 1/u-1 := sub_pos.mpr ((lt_div_iff₀ hu).mpr (by linarith))
    have h4 : 0 ≤ 1-u^n := sub_nonneg.mpr (pow_le_one₀ hu.le hu'.le)
    unfold U
    positivity
  have hV : V/(X+f)*C = V*(Y+g) := by rw [h1]; field_simp
  have hU : U/(α-f)*C = U*(β-g) := by
    have := sub_pos.mpr ha
    rw [h2]; field_simp
  change g/C < price V U X α f
  rw [price, div_lt_div_iff₀ hc hs, sub_mul, hV, hU]
  linarith only [hratio]

end TwoColours
