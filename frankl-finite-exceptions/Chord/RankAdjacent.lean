module

public import Chord.RankIntegrandLower
public import Chord.TiltStar

@[expose] public section

/-! Relate the adjacent-rank comparison to the integrated lower
estimate, including the terminal case with one remaining trial. -/

open Set MeasureTheory

namespace Chord

theorem binCDF_adjacent_rank_gap {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {q : ℝ}
    (hq : 0 ≤ q) (hqn : q < n) :
    let d := n+m
    let u := (n : ℝ)-q
    binCDF d (n-1) (u/d)-binCDF d n ((u+1)/d) =
      binomialSlope (d-1) n (u/d)*
        ((∫ t in (0 : ℝ)..1, rankIntegrand n m q t)-(1+q/(m : ℝ))) := by
  intro d u
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (by dsimp [d]; omega)
  have hu : 0 < u := sub_pos.mpr hqn
  have hM : 0 < (m : ℝ)+q := add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hm) hq
  have hd' : d-1+1 = d := by dsimp [d]; omega
  have hnm : d-1-n = m-1 := by dsimp [d]; omega
  let F (t : ℝ) := -binCDF d n ((u+t)/d)
  let L (t : ℝ) := binomialSlope (d-1) n ((u+t)/d)
  have hF (t : ℝ) : HasDerivAt F (L t) t := by
    have h : n ≤ d-1 := by dsimp [d]; omega
    have h₁ := binCDF_hasDerivAt h ((u+t)/d)
    rw [hd'] at h₁
    have h₂ := ((hasDerivAt_id t).const_add u).div_const (d : ℝ)
    have hh := (h₁.comp t h₂).neg
    convert hh using 1
    · rfl
    · dsimp only [L,Function.comp_apply]
      change binomialSlope (d-1) n ((u+t)/d) =
        -(- (d : ℝ)*binomialSlope (d-1) n ((u+t)/d)*(1/(d : ℝ)))
      field_simp [hd.ne']
  have hi : IntervalIntegrable L volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [L,binomialSlope]
    fun_prop
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) hi
  have he (t : ℝ) : L t = L 0*rankIntegrand n m q t := by
    have huD : 1-(u/(d : ℝ)) = ((m : ℝ)+q)/d := by
      dsimp only [d,u]
      push_cast
      field_simp [hd.ne']
      ring
    have he₁ : (u+t)/(d : ℝ) = (u/d)*(1+t/u) := by field_simp [hu.ne',hd.ne']
    have he₂ : 1-(u+t)/(d : ℝ) = (1-u/d)*(1-t/((m : ℝ)+q)) := by
      rw [huD]
      field_simp [hd.ne',hM.ne']
      dsimp only [d,u]
      push_cast
      ring
    dsimp only [L,binomialSlope,rankIntegrand,add_zero]
    rw [hnm,he₂,he₁,mul_pow,mul_pow,add_zero]
    change _ = (↑((d-1).choose n)*(u/(d : ℝ))^n*(1-u/(d : ℝ))^(m-1))*
      ((1+t/u)^n*(1-t/((m : ℝ)+q))^(m-1))
    ring
  have hL : (∫ t in (0 : ℝ)..1, L t) = L 0*(∫ t in (0 : ℝ)..1, rankIntegrand n m q t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    exact fun t _ => he t
  rw [hL] at hInt
  have hCDF : binCDF d n (u/d)-binCDF d (n-1) (u/d) =
      (d.choose n : ℝ)*(u/(d : ℝ))^n*(1-u/(d : ℝ))^(d-n) := by
    unfold binCDF
    rw [Finset.sum_range_succ,show n-1+1 = n by omega]
    ring
  have h_atom : (d.choose n : ℝ)*(u/(d : ℝ))^n*(1-u/(d : ℝ))^(d-n) =
      L 0*(1+q/(m : ℝ)) := by
    have hC := Nat.choose_mul_succ_eq (d-1) n
    rw [hd',show d-n = m by dsimp [d]; omega] at hC
    have hC' : ((d-1).choose n : ℝ)*(d : ℝ) = (d.choose n : ℝ)*(m : ℝ) := by exact_mod_cast hC
    have hC'' : (d.choose n : ℝ) = ((d-1).choose n : ℝ)*d/m :=
      (eq_div_iff (Nat.cast_pos.mpr hm).ne').mpr hC'.symm
    have huD : 1-(u/(d : ℝ)) = ((m : ℝ)+q)/d := by
      dsimp only [d,u]
      push_cast
      field_simp [hd.ne']
      ring
    have hb : (d : ℝ)/(m : ℝ)*(1-u/d) = 1+q/(m : ℝ) := by
      rw [huD]
      field_simp [hd.ne',(Nat.cast_pos.mpr hm : 0 < (m : ℝ)).ne']
    rw [← hb]
    dsimp only [L,binomialSlope,add_zero]
    rw [hC'',hnm,show d-n = m-1+1 by dsimp [d]; omega,pow_succ]
    ring
  change L 0*(∫ t in (0 : ℝ)..1, rankIntegrand n m q t) =
    -binCDF d n ((u+1)/d)-(-binCDF d n ((u+0)/d)) at hInt
  rw [add_zero] at hInt
  have hL₀ : L 0 = binomialSlope (d-1) n (u/d) := by simp [L]
  rw [← hL₀]
  rw [mul_sub,hInt,← h_atom,← hCDF]
  ring

theorem binCDF_adjacent_rank_gt {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1/3) (hsmall : m ≤ 2*n ∨ q = 1/3) :
    binCDF (n+m) (n-1) (((n : ℝ)-q)/(n+m : ℕ)) >
      binCDF (n+m) n (((n : ℝ)-q+1)/(n+m : ℕ)) := by
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hqn : q < (n : ℝ) := by linarith only [hq',hn₁]
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm₁ : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hMq : 0 < (m : ℝ)+q := by positivity
  have hqN : q/(m : ℝ) ≤ (q/2-1/6)/(n : ℝ)+(q/2+1/3)/((m : ℝ)+q) := by
    rcases hsmall with hmN | he
    · have hrat : (1 : ℝ)/n ≤ 2/m := by
        have h : (m : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast hmN
        exact (div_le_div_iff₀ hn₀ hm₀).mpr (by simpa using h)
      have he := mul_le_mul_of_nonpos_right hrat (show q/2-1/6 ≤ 0 by linarith only [hq'])
      have he' : (q/2-1/6)*2/(m : ℝ) ≤ (q/2-1/6)/(n : ℝ) := by
        simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,one_mul] using he
      have hdiff : (q/2-1/6)*2/(m : ℝ)+(q/2+1/3)/((m : ℝ)+q)-q/(m : ℝ) =
          q*((m : ℝ)/2-1/3)/((m : ℝ)*((m : ℝ)+q)) := by
        field_simp [hm₀.ne',hMq.ne']
        ring
      have h' : q/(m : ℝ) ≤ (q/2-1/6)*2/(m : ℝ)+(q/2+1/3)/((m : ℝ)+q) := by
        apply sub_nonneg.mp
        rw [hdiff]
        exact div_nonneg (mul_nonneg hq (by linarith only [hm₁])) (mul_nonneg hm₀.le hMq.le)
      exact h'.trans (add_le_add_left he' _)
    · subst q
      have he : (1/3 : ℝ)/2-1/6 = 0 := by norm_num
      rw [he,zero_div,zero_add]
      apply (div_le_div_iff₀ hm₀ hMq).mpr
      nlinarith only [hm₁]
  have hInt := integral_rankIntegrand_gt_lower hn hm hq hqn
  have hInt' : 0 < (∫ t in (0 : ℝ)..1, rankIntegrand n m q t)-(1+q/(m : ℝ)) := by
    linarith only [hInt,hqN]
  have he := binCDF_adjacent_rank_gap hn hm hq hqn
  dsimp only at he
  have hp₀ : 0 < ((n : ℝ)-q)/((n+m : ℕ) : ℝ) := div_pos (sub_pos.mpr hqn) (by positivity)
  have hp₁ : ((n : ℝ)-q)/((n+m : ℕ) : ℝ) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    push_cast
    linarith only [hq,hm₀]
  have hL : 0 < binomialSlope (n+m-1) n (((n : ℝ)-q)/(n+m : ℕ)) := by
    unfold binomialSlope
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos hp₀ _))
      (pow_pos (sub_pos.mpr hp₁) _)
  exact sub_pos.mp (he.symm ▸ mul_pos hL hInt')

end Chord
