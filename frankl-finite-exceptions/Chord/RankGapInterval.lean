module

public import Chord.RankAdjacent

@[expose] public section

/-! The adjacent-rank gap at an arbitrary spacing. -/

open Set MeasureTheory

namespace Chord

theorem binCDF_adjacent_rank_gap_at_of_positive_denominators {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {q : ℝ}
    (hM : 0 < (m : ℝ)+q) (hqn : q < n) (z : ℝ) :
    let d := n+m
    let u := (n : ℝ)-q
    binCDF d (n-1) (u/d)-binCDF d n ((u+z)/d) =
      binomialSlope (d-1) n (u/d)*
        ((∫ t in (0 : ℝ)..z, rankIntegrand n m q t)-(1+q/(m : ℝ))) := by
  intro d u
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (by dsimp [d]; omega)
  have hu : 0 < u := sub_pos.mpr hqn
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
  have hi : IntervalIntegrable L volume 0 z := by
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
  have hL : (∫ t in (0 : ℝ)..z, L t) = L 0*(∫ t in (0 : ℝ)..z, rankIntegrand n m q t) := by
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
  change L 0*(∫ t in (0 : ℝ)..z, rankIntegrand n m q t) =
    -binCDF d n ((u+z)/d)-(-binCDF d n ((u+0)/d)) at hInt
  rw [add_zero] at hInt
  have hL₀ : L 0 = binomialSlope (d-1) n (u/d) := by simp [L]
  rw [← hL₀]
  rw [mul_sub,hInt,← h_atom,← hCDF]
  ring

theorem binCDF_adjacent_rank_gap_at {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {q : ℝ}
    (hq : 0 ≤ q) (hqn : q < n) (z : ℝ) :
    let d := n+m
    let u := (n : ℝ)-q
    binCDF d (n-1) (u/d)-binCDF d n ((u+z)/d) =
      binomialSlope (d-1) n (u/d)*
        ((∫ t in (0 : ℝ)..z, rankIntegrand n m q t)-(1+q/(m : ℝ))) :=
  binCDF_adjacent_rank_gap_at_of_positive_denominators hn hm
    (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hm) hq) hqn z

end Chord
