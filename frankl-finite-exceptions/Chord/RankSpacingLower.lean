module

public import Chord.RankGapInterval

@[expose] public section

/-! Lower estimates for the two factors of the adjacent-rank
integrand on the finite chord spacing interval. -/

open Set

namespace Chord

theorem neg_log_one_sub_le_quadratic {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    -Real.log (1-z) ≤ z+z^2/(2*(1-z)) := by
  let F (u : ℝ) := u+u^2/(2*(1-u))+Real.log (1-u)
  have hD (u : ℝ) (hu : u < 1) :
      HasDerivAt F (u^2/(2*(1-u)^2)) u := by
    have h₁ := ((hasDerivAt_id u).const_sub 1).const_mul 2
    have h₂ := (((hasDerivAt_id u).pow 2).div h₁ (by intro he; change 2*(1-u)=0 at he; linarith only [hu,he]))
    have h₃ := ((hasDerivAt_id u).const_sub 1).log (sub_ne_zero.mpr (Ne.symm hu.ne))
    have h := ((hasDerivAt_id u).add h₂).add h₃
    convert h using 1
    · rfl
    · simp only [id_eq,Pi.pow_apply]
      field_simp [sub_ne_zero.mpr (Ne.symm hu.ne)]
      ring
  have hMono : MonotoneOn F (Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · exact fun u hu => (hD u hu.2).continuousAt.continuousWithinAt
    · exact fun u hu => (hD u (interior_subset hu).2).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hD u (interior_subset hu).2).deriv]
      positivity
  have h := hMono (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_refl _,zero_lt_one⟩) ⟨hz₀,hz₁⟩ hz₀
  have hz : F 0 = 0 := by simp [F]
  rw [hz] at h
  change 0 ≤ z+z^2/(2*(1-z))+Real.log (1-z) at h
  linarith only [h]

theorem rank_spacing_second_factor {m : ℕ} (hm : 5 ≤ m)
    {q s : ℝ} (hq : 0 ≤ q) (hs : s ∈ Icc (0 : ℝ) (11/10)) :
    Real.exp (-s) ≤ (1-s/((m : ℝ)+q))^(m-1) := by
  let M := (m : ℝ)+q
  let z := s/M
  have hm₅ : (5 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hM : 0 < M := by dsimp [M]; linarith only [hm₅,hq]
  have hMs : s < M := by dsimp [M]; linarith only [hm₅,hq,hs.2]
  have hz₀ := div_nonneg hs.1 hM.le
  have hz₁ := (div_lt_one hM).mpr hMs
  have hQ := neg_log_one_sub_le_quadratic hz₀ hz₁
  have h₀ : 0 ≤ (m : ℝ)-1 := by linarith only [hm₅]
  have hbound : ((m : ℝ)-1)*(z+z^2/(2*(1-z))) ≤ s := by
    have hden : 0 < 2*(M-s) := by linarith only [hMs]
    have he : z+z^2/(2*(1-z)) = s/M*((2*M-s)/(2*(M-s))) := by
      dsimp only [z]
      field_simp [hM.ne',sub_ne_zero.mpr (Ne.symm hMs.ne),sub_ne_zero.mpr (Ne.symm hz₁.ne)]
      ring
    rw [he,← mul_assoc,mul_comm ((m : ℝ)-1),mul_assoc,div_mul_eq_mul_div]
    have hh : ((m : ℝ)-1)*((2*M-s)/(2*(M-s))) ≤ M := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      have hlo : (0 : ℝ) ≤ 2-s := by linarith only [hs.2]
      have hm0 := mul_nonneg (sub_nonneg.mpr hm₅) hlo
      have hq1 := mul_nonneg hq (sub_nonneg.mpr hMs.le)
      dsimp only [M] at *
      nlinarith only [hm0,hq1,hq,hs.2]
    have hh' := mul_le_mul_of_nonneg_left hh hs.1
    exact (div_le_iff₀ hM).mpr hh'
  have hn := (mul_le_mul_of_nonneg_left hQ h₀).trans hbound
  have he : -s ≤ ((m : ℝ)-1)*Real.log (1-z) := by linarith only [hn]
  apply (Real.exp_le_exp.mpr he).trans_eq
  have hCast : ((m : ℝ)-1) = ((m-1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  rw [hCast,Real.exp_nat_mul,Real.exp_log (sub_pos.mpr hz₁)]

theorem rank_spacing_first_factor {n : ℕ} (hn : 0 < n) {q s : ℝ}
    (hq : 0 ≤ q) (hqn : q < n) (hs : 0 ≤ s) :
    (1+s/(n : ℝ))^n*(1+q*s/((n : ℝ)+s)) ≤ (1+s/((n : ℝ)-q))^n := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu := sub_pos.mpr hqn
  have hns := add_pos_of_pos_of_nonneg hn₀ hs
  let t := q*s/(((n : ℝ)-q)*((n : ℝ)+s))
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hq hs) (mul_nonneg hu.le hns.le)
  have he : 1+s/((n : ℝ)-q) = (1+s/(n : ℝ))*(1+t) := by
    dsimp only [t]
    field_simp [hn₀.ne',hu.ne',hns.ne']
    ring
  rw [he,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by positivity) _)
  apply le_trans _ (one_add_mul_le_pow (show (-2 : ℝ) ≤ t by linarith only [ht]) n)
  apply add_le_add_right
  change q*s/((n : ℝ)+s) ≤ (n : ℝ)*t
  have h := mul_le_mul_of_nonneg_left (show (n : ℝ)-q ≤ n from sub_le_self _ hq)
    (div_nonneg (mul_nonneg hq hs) hns.le)
  have he' : (n : ℝ)*t = (q*s/((n : ℝ)+s))*(n : ℝ)/((n : ℝ)-q) := by
    dsimp only [t]
    field_simp [hu.ne',hns.ne']
  rw [he']
  exact (le_div_iff₀ hu).mpr h

end Chord
