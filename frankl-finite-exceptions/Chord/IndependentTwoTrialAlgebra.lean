module

public import Chord.BernoulliEqualization
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! The four acceptance patterns for two independent two-point laws. -/

namespace Chord

noncomputable def twoWeightTail (w v p q b : ℝ) : ℝ :=
  (if 0 ≤ b then (1-p)*(1-q) else 0) +
  (if w ≤ b then p*(1-q) else 0) +
  (if v ≤ b then (1-p)*q else 0) +
  (if w+v ≤ b then p*q else 0)

theorem twoWeightTail_le_star {w v p q b x c : ℝ}
    (hw : w ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hc : 1 ≤ c) (hb : 0 ≤ b) (hx : 0 < x)
    (hdef : x ≤ p*w+q*v-c*b) :
    twoWeightTail w v p q b ≤ (1-x/2)^2 ∧
      (twoWeightTail w v p q b = (1-x/2)^2 →
        b = 0 ∧ p = q ∧ w = 1 ∧ v = 1) := by
  have hbc : b ≤ c*b := by simpa using mul_le_mul_of_nonneg_right hc hb
  have hPw : p*w ≤ w := by simpa using mul_le_mul_of_nonneg_right hp.2 hw.1
  have hQv : q*v ≤ v := by simpa using mul_le_mul_of_nonneg_right hq.2 hv.1
  have hlast : ¬ w+v ≤ b := by intro h; linarith only [h,hdef,hx,hbc,hPw,hQv]
  have he : twoWeightTail w v p q b =
      (1-p)*(1-q)+(if w ≤ b then p*(1-q) else 0)+(if v ≤ b then (1-p)*q else 0) := by
    simp [twoWeightTail,hb,hlast]
  have hpw : p*w ≤ p := by simpa using mul_le_mul_of_nonneg_left hw.2 hp.1
  have hqv : q*v ≤ q := by simpa using mul_le_mul_of_nonneg_left hv.2 hq.1
  have hx₁ : x ≤ p+q := by linarith only [hdef,hpw,hqv,hbc,hb]
  have hx₂ : x ≤ 2 := by linarith only [hx₁,hp.2,hq.2]
  have hstrict : 1-x < (1-x/2)^2 := by nlinarith only [sq_pos_of_pos hx]
  by_cases hW : w ≤ b
  · by_cases hV : v ≤ b
    · have hsum : 0 < p+q-1 := by
        have hh := add_le_add (mul_le_mul_of_nonneg_left hW hp.1)
          (mul_le_mul_of_nonneg_left hV hq.1)
        by_contra! h
        nlinarith only [hdef,hx,hbc,hh,mul_nonpos_of_nonneg_of_nonpos hb h]
      have h := mul_le_mul_of_nonneg_right
        (max_le hw.2 hv.2) hsum.le
      have hw₁ := mul_le_mul_of_nonneg_left (le_max_left w v) hp.1
      have hv₁ := mul_le_mul_of_nonneg_left (le_max_right w v) hq.1
      have hmax := max_le hW hV
      have hh : x ≤ p*q := by
        nlinarith only [hdef,hbc,h,hw₁,hv₁,hmax,mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)]
      have hlt : twoWeightTail w v p q b < (1-x/2)^2 := by
        rw [he,ite_eq_left hW,ite_eq_left hV]
        nlinarith only [hh,hstrict]
      exact ⟨hlt.le,fun h => (hlt.ne h).elim⟩
    · have hh : x ≤ q := by linarith only [hdef,hPw,hW,hbc,hqv]
      have hlt : twoWeightTail w v p q b < (1-x/2)^2 := by
        rw [he,ite_eq_left hW,ite_eq_right hV]
        nlinarith only [hh,hstrict]
      exact ⟨hlt.le,fun h => (hlt.ne h).elim⟩
  · by_cases hV : v ≤ b
    · have hh : x ≤ p := by linarith only [hdef,hQv,hV,hbc,hpw]
      have hlt : twoWeightTail w v p q b < (1-x/2)^2 := by
        rw [he,ite_eq_right hW,ite_eq_left hV]
        nlinarith only [hh,hstrict]
      exact ⟨hlt.le,fun h => (hlt.ne h).elim⟩
    · rw [he,ite_eq_right hW,ite_eq_right hV,add_zero,add_zero]
      have h₁ : (1-p)*(1-q) ≤ (1-(p+q)/2)^2 := by nlinarith only [sq_nonneg (p-q)]
      have hpos : 0 ≤ 1-(p+q)/2 := by linarith only [hp.2,hq.2]
      have h₂ : (1-(p+q)/2)^2 ≤ (1-x/2)^2 :=
        pow_le_pow_left₀ hpos (by linarith only [hx₁]) _
      refine ⟨h₁.trans h₂,fun h => ?_⟩
      have hh : x = p+q := by
        by_contra! hn
        have hlt := pow_lt_pow_left₀ (n := 2) (show 1-(p+q)/2 < 1-x/2 by
          linarith only [hx₁.lt_of_ne hn]) hpos (by decide)
        exact (h₁.trans_lt hlt).ne h
      have hb₀ : b = 0 := by linarith only [hh,hdef,hpw,hqv,hbc,hb]
      have hpp : p*w = p := by linarith only [hh,hdef,hpw,hqv,hbc,hb]
      have hqq : q*v = q := by linarith only [hh,hdef,hpw,hqv,hbc,hb]
      have hpq : p = q := by
        rw [hh] at h
        have H : (p-q)^2 = 0 := by nlinarith only [h]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp H)
      have hp' : p ≠ 0 := by
        intro hn
        linarith only [hn,hpq,hh,hx]
      have hq' : q ≠ 0 := by simpa only [← hpq] using hp'
      exact ⟨hb₀,hpq,mul_left_cancel₀ hp' (by simpa using hpp),
        mul_left_cancel₀ hq' (by simpa using hqq)⟩

end Chord
