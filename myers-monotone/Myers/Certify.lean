module

public import Myers.Normalized
public import Myers.SamplingData1
public import Myers.SamplingData2
public import Myers.SamplingData3
public import Myers.SamplingData4
public import Myers.SamplingData5
public import Myers.SamplingData6
public import Myers.SamplingData7
public import Myers.SamplingData8

@[expose] public section

namespace Myers.Three
open Sampling

set_option maxHeartbeats 2500000 in
theorem certify
    (h1 : Pass Row1.row (1/3) (19/50))
    (h2 : Pass Row2.row (1/3) (19/50))
    (h3 : Pass Row3.row (1/3) (19/50))
    (h4 : Pass Row4.row (1/3) (19/50))
    (h5 : Pass Row5.row (19/50) (21/50))
    (h6 : Pass Row6.row (19/50) (21/50))
    (h7 : Pass Row7.row (21/50) (13/25))
    (h8 : Pass Row8.row (21/50) (13/25))
    {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 37 ≤ n) : Certified π := by
  have hn' : 0 < n := by omega
  have hp := p_le_one π hn'
  constructor
  · intro hl hh hu
    obtain ⟨e₁,e₂,e₃,e₄⟩ := extras hp hl hh (by norm_num)
    have h := normalized π Row1.row hn' (h1 π hn' hl hh)
    change 0 ≤ poly Row1.scalar _ _ _ _ _ at h
    norm_num [poly, Row1.scalar] at h
    have e₅ := mul_nonneg (sub_nonneg.mpr hl) (neg_nonneg.mpr hu)
    simp only [L, H] at *
    linarith only [h,e₁,e₂,e₃,e₄,e₅]
  · intro hl hh hu
    obtain ⟨e₁,e₂,e₃,e₄⟩ := extras hp hl hh (by norm_num)
    have h := normalized π Row2.row hn' (h2 π hn' hl hh)
    change 0 ≤ poly Row2.scalar _ _ _ _ _ at h
    norm_num [poly, Row2.scalar] at h
    have e₅ := mul_nonneg (sub_nonneg.mpr hl) hu
    have e₆ := mul_nonneg (sub_nonneg.mpr hh) hu
    simp only [L, H, lo] at *
    linarith only [h,e₁,e₂,e₃,e₄,e₅,e₆,hu]
  · intro hl hh hu
    obtain ⟨e₁,e₂,e₃,e₄⟩ := extras hp hl hh (by norm_num)
    have h := normalized π Row3.row hn' (h3 π hn' hl hh)
    change 0 ≤ poly Row3.scalar _ _ _ _ _ at h
    norm_num [poly, Row3.scalar] at h
    have e₅ := mul_nonneg (sub_nonneg.mpr hl) hu
    have e₆ := mul_nonneg (sub_nonneg.mpr hh) hu
    simp only [L, H, f, hi] at *
    linarith only [h,e₁,e₂,e₃,e₄,e₅,e₆,hu]
  · intro hl hh hu
    obtain ⟨e₁,e₂,e₃,e₄⟩ := extras hp hl hh (by norm_num)
    have h := normalized π Row4.row hn' (h4 π hn' hl hh)
    change 0 ≤ poly Row4.scalar _ _ _ _ _ at h
    norm_num [poly, Row4.scalar] at h
    have e₅ := mul_nonneg (sub_nonneg.mpr hl) hu
    have e₆ := mul_nonneg (sub_nonneg.mpr hh) hu
    simp only [L, H, lo, hi] at *
    linarith only [h,e₁,e₂,e₃,e₄,e₅,e₆,hu]
  · intro hl hh
    obtain ⟨e₁,e₂,e₃,e₄⟩ := extras hp hl hh (by norm_num)
    have h := normalized π Row5.row hn' (h5 π hn' hl hh)
    change 0 ≤ poly Row5.scalar _ _ _ _ _ at h
    norm_num [poly, Row5.scalar] at h
    simp only [L, H, f, hi] at *
    linarith only [h,e₁,e₂,e₃,e₄]
  · intro hl hh
    obtain ⟨e₁,e₂,e₃,e₄⟩ := extras hp hl hh (by norm_num)
    have h := normalized π Row6.row hn' (h6 π hn' hl hh)
    change 0 ≤ poly Row6.scalar _ _ _ _ _ at h
    norm_num [poly, Row6.scalar] at h
    simp only [L, hi] at *
    linarith only [h,e₁,e₂,e₃,e₄]
  · intro hl hh
    obtain ⟨e₁,e₂,e₃,e₄⟩ := extras hp hl hh (by norm_num)
    have h := normalized π Row7.row hn' (h7 π hn' hl hh)
    change 0 ≤ poly Row7.scalar _ _ _ _ _ at h
    norm_num [poly, Row7.scalar] at h
    simp only [f, hi] at *
    linarith only [h,e₁,e₂,e₃,e₄]
  · intro hl hh
    obtain ⟨e₁,e₂,e₃,e₄⟩ := extras hp hl hh (by norm_num)
    have h := normalized π Row8.row hn' (h8 π hn' hl hh)
    change 0 ≤ poly Row8.scalar _ _ _ _ _ at h
    norm_num [poly, Row8.scalar] at h
    simp only [hi] at *
    linarith only [h,e₁,e₂,e₃,e₄]
end Myers.Three
