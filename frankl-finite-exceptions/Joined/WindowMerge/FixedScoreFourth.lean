module

public import Joined.WindowMerge.SliceTiltLog

@[expose] public section

open Finset
open scoped BigOperators
namespace WindowMerge
attribute [local instance 10000] IsStrictOrderedRing.toCharZero
set_option maxHeartbeats 750000 in
theorem fixed_slice_score_fourth {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → ℝ) (k : ℕ) (hk : k < Fintype.card α) (hN : 1 < Fintype.card α)
    (hz : ∑ i, v i = 0) (τ m d : ℝ) (hτ : 0 ≤ τ) (hv : ∀ i, |v i| ≤ τ)
    (ht : 4*τ ≤ 1) (hm : 1 ≤ m) (hd : 0 < d) (hkd : (k:ℝ) = m*d)
    (hn : d*(∑ i, v i^2) = (Fintype.card α:ℝ)-1) :
    (𝔼 S ∈ (Finset.univ : Finset α).powersetCard k, (∑ i ∈ S, v i)^4) ≤
      48*Real.exp 4*m^2 := by
  let S := (univ : Finset α).powersetCard k
  let V (s : Finset α) := ∑ i ∈ s, v i
  let N : ℝ := Fintype.card α
  let σ := (k:ℝ)*(N-k)*(∑ i, v i^2)/(N*(N-1))
  have hN' : 1 < N := by unfold N; exact_mod_cast hN
  have hk' : (k:ℝ) < N := by unfold N; exact_mod_cast hk
  have hσ : σ ≤ m := by
    have he : (k:ℝ)*(∑ i, v i^2) = m*(N-1) := by rw [hkd,mul_assoc,hn]
    unfold σ
    rw [div_le_iff₀ (mul_pos (by linarith : 0 < N) (by linarith : 0 < N-1))]
    calc
      _ = (N-k)*(m*(N-1)) := by rw [← he]; ring
      _ ≤ N*(m*(N-1)) := mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _))
        (mul_nonneg (by linarith) (by linarith))
      _ = _ := by ring
  have hσ₀ : 0 ≤ σ := by
    have : 0 < N := by linarith
    have : 0 < N-1 := by linarith
    have : 0 < N-k := by linarith
    unfold σ; positivity
  let a := Real.sqrt m
  have ha : 1 ≤ a := by simpa [a] using Real.sqrt_le_sqrt hm
  have ha' : 0 < a := by linarith
  have hsq : a^2 = m := Real.sq_sqrt (by linarith)
  have hb (θ : ℝ) (hθ : |θ| = 1/a) : (𝔼 s ∈ S, Real.exp (θ*V s)) ≤ Real.exp 4 := by
    have hu : 4*|θ| *τ ≤ 1 := by
      rw [hθ]
      have he := (div_le_one ha').mpr ha
      nlinarith
    have h := (abs_le.mp (slice_tilt_log_bound v k hk hN hz τ θ hτ hv hu)).2
    have h₁ : σ*θ^2 ≤ 1 := by
      rw [← sq_abs,hθ,div_pow,one_pow,hsq,← div_eq_mul_one_div]
      exact (div_le_one (by linarith)).mpr hσ
    have h₂ : 14*σ*|θ|^3*τ ≤ 7/2 := by
      have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ σ*θ^2 by positivity)
      rw [← sq_abs θ] at h₃ h₁
      linarith
    by_cases hp : 0 < (𝔼 s ∈ S, Real.exp (θ*V s))
    · exact (Real.log_le_iff_le_exp hp).mp (by
        change Real.log (𝔼 s ∈ S, Real.exp (θ*V s))-σ*θ^2/2 ≤ _ at h
        linarith)
    exact (le_of_not_gt hp).trans (Real.exp_pos _).le
  have hp := hb (1/a) (abs_of_pos (by positivity))
  have hn' := hb (-(1/a)) (by rw [abs_neg,abs_of_pos (by positivity)])
  have hx (x : ℝ) : x^4 ≤ 24*m^2*(Real.exp (1/a*x)+Real.exp (-(1/a)*x)) := by
    have h := Real.pow_div_factorial_le_exp _ (abs_nonneg (1/a*x)) 4
    rw [Even.pow_abs (by decide : Even 4),show Nat.factorial 4 = 24 by decide] at h
    norm_num only [Nat.cast_ofNat] at h
    have h' : Real.exp |1/a*x| ≤ Real.exp (1/a*x)+Real.exp (-(1/a)*x) := by
      rcases le_total 0 (1/a*x) with h|h
      · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      rw [abs_of_nonpos h,neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    have he : x^4 = m^2*(1/a*x)^4 := by rw [← hsq]; field_simp
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (h.trans h') (sq_nonneg m)]
  refine (Finset.expect_le_expect (s := S) (fun s _ => hx (V s))).trans ?_
  rw [← Finset.mul_expect,Finset.expect_add_distrib]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hp hn') (sq_nonneg m)]
end WindowMerge
