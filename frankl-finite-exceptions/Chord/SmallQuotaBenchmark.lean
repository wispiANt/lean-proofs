module

import all Mathlib.Basic.Real.Basic
public import Chord.IIDIntegerQuota
public import Chord.FiniteBenchmarkStrict

@[expose] public section

/-! The conditional cutoff-one bound compares strictly to a feasible
candidate at cutoff below one. The affine comparison uses ranks zero
and one directly. -/

open Set

namespace Chord

private theorem binCDF_one_bernoulli_mixture {d : ℕ} (hd : 0 < d) {r z : ℝ}
    (hr : r ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    r^d*binCDF d 1 z ≤ binCDF d 1 (1-r+r*z) := by
  have hθ : 1-(1-r+r*z) = r*(1-z) := by ring
  have hcoef : r*z ≤ 1-r+r*z := by linarith only [hr.2]
  have hCDF (x : ℝ) :
      binCDF d 1 x = (1-x)^d+(d.choose 1 : ℝ)*x*(1-x)^(d-1) := by
    simp [binCDF,Finset.sum_range_succ]
  rw [hCDF,hCDF,hθ,mul_pow,mul_pow,mul_add]
  apply add_le_add_right
  have hh : r^d = r^(d-1)*r := by conv_lhs => rw [show d = d-1+1 by omega,pow_succ]
  calc
    _ = (d.choose 1 : ℝ)*(r*z)*r^(d-1)*(1-z)^(d-1) := by rw [hh]; ring
    _ ≤ (d.choose 1 : ℝ)*(1-r+r*z)*r^(d-1)*(1-z)^(d-1) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg _))
          (pow_nonneg hr.1 _)) (pow_nonneg (sub_nonneg.mpr hz.2) _)
    _ = _ := by ring

theorem small_cutoff_bound_of_condition {d : ℕ} (hd : 3 ≤ d) {r m z b c l p : ℝ}
    (hr : r ∈ Ioc 0 1) (hz : z ∈ Icc 0 1)
    (hb : b ∈ Ioo 0 1) (hc : 1 ≤ c) (hl : 0 < l)
    (hμ : m ≤ 1-r+r*b*z) (hdef : (d : ℝ)*m = c*(b+l))
    (hp : p ≤ r^d)
    (hP₁ : 1 < (d : ℝ)*z →
      p ≤ r^d*max (binCDF d 0 (z-1/(d : ℝ))) (binCDF d 1 z)) :
    p < V d c l := by
  let t₀ := c*l/(d : ℝ)
  let t₁ := c*(1+l)/(d : ℝ)
  let ε := 1-r
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hc₀ := zero_lt_one.trans_le hc
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have hbμ : m = (1-b)*t₀+b*t₁ := by
    apply mul_right_cancel₀ hd₀.ne'
    unfold t₀ t₁
    rw [add_mul, mul_assoc (1-b), mul_assoc b, div_mul_cancel₀ _ hd₀.ne',
      div_mul_cancel₀ _ hd₀.ne',mul_comm m,hdef]
    ring
  have htμ : t₀ = m-c*b/(d : ℝ) := by
    dsimp only [t₀]
    apply (div_eq_iff hd₀.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ hd₀.ne',mul_comm m, hdef]
    ring
  have ht₀₁ : t₀ < 1 := by
    have hm : m ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hb.2.le hz.1
      have hh := mul_le_mul_of_nonneg_left (h.trans (by simpa using hz.2)) hr.1.le
      linarith only [hμ,hh]
    rw [htμ]
    exact (sub_lt_self _ (div_pos (mul_pos hc₀ hb.1) hd₀)).trans_le hm
  have hV₀ : (1-t₀)^d ≤ V d c l := by
    have hfeas : c*l ≤ d := (div_le_one hd₀).mp ht₀₁.le
    have h : candidate d c l 0 ≤ V d c l := le_csSup (feasible_bounded (d := d) hc hl)
      (mem_insert_of_mem _ ⟨0,by simpa using hfeas,rfl⟩)
    simpa [candidate_zero_formula,t₀] using h
  have hgap : b/(d : ℝ) ≤ c*b/(d : ℝ) := by
    apply div_le_div_of_nonneg_right _ hd₀.le
    simpa using mul_le_mul_of_nonneg_right hc hb.1.le
  by_cases hz₁ : (d : ℝ)*z ≤ 1
  · have hr₁ : r < 1 := by
      apply hr.2.lt_of_ne
      intro he
      rw [he,sub_self,zero_add,one_mul] at hμ
      have hc' := mul_le_mul_of_nonneg_right hc hb.1.le
      have hz' := mul_le_mul_of_nonneg_left hz₁ hb.1.le
      have hcm := mul_le_mul_of_nonneg_left hμ hd₀.le
      have hlt := mul_pos hc₀ hl
      nlinarith only [hcm,hz',hc',hdef,hlt]
    have hz' : z ≤ 1/(d : ℝ) := (le_div_iff₀ hd₀).mpr (by simpa [mul_comm] using hz₁)
    have hmul := mul_le_mul_of_nonneg_left hz' (mul_nonneg hr.1.le hb.1.le)
    have hrb := mul_lt_mul_of_pos_right hr₁ (div_pos hb.1 hd₀)
    have hlt : r < 1-t₀ := by
      rw [htμ]
      have hmul' : r*b*(1/(d : ℝ)) = r*(b/(d : ℝ)) := by ring
      rw [hmul'] at hmul
      linarith only [hμ,hmul,hrb,hgap]
    exact (hp.trans_lt (pow_lt_pow_left₀ hlt hr.1.le (by omega))).trans_le hV₀
  have hz₁' : 1/(d : ℝ) < z := (div_lt_iff₀ hd₀).mpr (by simpa [mul_comm] using lt_of_not_ge hz₁)
  have hp' := hP₁ (lt_of_not_ge hz₁)
  rw [mul_max_of_nonneg _ _ (pow_nonneg hr.1.le _)] at hp'
  apply hp'.trans_lt
  apply max_lt
  · have hh : 0 ≤ r*(1-z+1/(d : ℝ)) :=
      mul_nonneg hr.1.le (add_nonneg (sub_nonneg.mpr hz.2) (by positivity))
    have hbr : r*(b/(d : ℝ)) ≤ b/(d : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.2 (div_nonneg hb.1.le hd₀.le)
    have hh₃ : 0 < r*(1-b)*(z-1/(d : ℝ)) := mul_pos (mul_pos hr.1 (sub_pos.mpr hb.2))
      (sub_pos.mpr hz₁')
    have hlt : r*(1-z+1/(d : ℝ)) < 1-t₀ := by
      rw [htμ]
      have he : r*(1-z+1/(d : ℝ))+(1-r+r*b*z) =
          1+r*(b/(d : ℝ))-r*(1-b)*(z-1/(d : ℝ)) := by ring
      linarith only [hμ,hbr,hgap,hh₃,he]
    apply lt_of_lt_of_le _ hV₀
    rw [show binCDF d 0 (z-1/(d : ℝ)) = (1-z+1/(d : ℝ))^d by
      simp [binCDF]; ring, ← mul_pow]
    exact pow_lt_pow_left₀ hlt hh (show d ≠ 0 by omega)
  · have hB₁ : binCDF d 1 z < 1 := by
      have hC := binCDF_strictAntiOn (d := d) (k := 1) (by omega)
        (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hz (div_pos one_pos hd₀ |>.trans hz₁')
      simpa only [binCDF_at_zero] using hC
    by_cases h₀ : t₀ ≤ ε
    · have hlt := mul_lt_mul_of_pos_left hB₁ (pow_pos hr.1 d)
      have hrV : r ≤ 1-t₀ := by dsimp [ε] at h₀; linarith only [h₀]
      have hV := (pow_le_pow_left₀ hr.1.le hrV d).trans hV₀
      simp only [mul_one] at hlt
      exact hlt.trans_le hV
    · have ht₁' : t₁ < ε+r*z := by
        have hprod := mul_pos (sub_pos.mpr hb.2) (sub_pos.mpr (lt_of_not_ge h₀))
        dsimp only [ε] at hprod ⊢
        by_contra! h
        have hmul := mul_le_mul_of_nonneg_left h hb.1.le
        nlinarith only [hμ,hbμ,hprod,hmul]
      have he₀ : ε+r*z ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left hz.2 hr.1.le
        dsimp only [ε]; linarith only [h]
      have ht₁₀ : 0 ≤ t₁ := by dsimp [t₁]; positivity
      have hz₀ : 0 ≤ ε+r*z := add_nonneg (sub_nonneg.mpr hr.2) (mul_nonneg hr.1.le hz.1)
      have hq := binCDF_strictAntiOn (d := d) (k := 1) (by omega)
        ⟨ht₁₀,(ht₁'.trans_le he₀).le⟩ ⟨hz₀,he₀⟩ ht₁'
      have hk : c*((1 : ℕ)+l) ≤ d := (div_le_one hd₀).mp (ht₁'.trans_le he₀).le
      have hV := le_csSup (feasible_bounded (d := d) hc hl)
        (mem_insert_of_mem _ ⟨1,hk,rfl⟩)
      exact ((binCDF_one_bernoulli_mixture (by omega) ⟨hr.1.le,hr.2⟩ hz).trans_lt hq).trans_le hV

end Chord
