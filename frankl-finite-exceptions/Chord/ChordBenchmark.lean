module

public import Chord.BinomialStrict
public import Chord.FiniteQuota
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Chord

private theorem benchmark_ge_candidate {d k : ℕ} {c l : ℝ}
    (hc : 1 ≤ c) (hl : 0 < l) (hk : c * (k + l) ≤ d) :
    candidate d c l k ≤ V d c l :=
  le_csSup (feasible_bounded hc hl) (Set.mem_insert_of_mem _ ⟨k, hk, rfl⟩)

private theorem binCDF_le_candidate {d k : ℕ} {c l z : ℝ}
    (hc : 1 ≤ c) (hl : 0 < l) (hk : k < d)
    (hz : c * (k + l) ≤ z) (hzd : z ≤ d) :
    binCDF d k (z / d) ≤ candidate d c l k := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hq : 0 ≤ c * (k + l) := by positivity
  have hA : c * (k + l) / (d : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hq hd.le, (div_le_one hd).mpr (hz.trans hzd)⟩
  have hB : z / (d : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hq.trans hz) hd.le, (div_le_one hd).mpr hzd⟩
  exact (binCDF_strictAntiOn hk).antitoneOn hA hB (div_le_div_of_nonneg_right hz hd.le)

theorem star_le_benchmark {d k : ℕ} {c l b x : ℝ}
    (hc : 1 ≤ c) (hl : 0 < l) (hb : b = x/c - l)
    (hk : k < d) (hkb : (k : ℝ) ≤ b) (hxd : x ≤ d) :
    binCDF d k (((k : ℝ) + (x-b)) / d) ≤ V d c l := by
  have hc₀ : 0 < c := by linarith
  have hx : x = c * (b+l) := by
    have h := (div_eq_iff hc₀.ne').mp (show x/c = b+l by linarith only [hb])
    linarith only [h]
  have hz : c * (k + l) ≤ (k : ℝ) + (x-b) := by
    nlinarith only [hx, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hkb)]
  have hz' : (k : ℝ) + (x-b) ≤ d := by linarith only [hkb, hxd]
  exact (binCDF_le_candidate hc hl hk hz hz').trans
    (benchmark_ge_candidate hc hl (hz.trans hz'))

theorem chord_le_benchmark {d i : ℕ} {c l b x f u v p : ℝ}
    (hc : 1 ≤ c) (hl : 0 < l) (hb : b = x/c - l) (hb' : b = i + f)
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1) (hi : i + 1 < d)
    (hx : x = (1-f)*u + f*v) (hu : u ≤ d) (hv : v ≤ d)
    (hp₀ : p = binCDF d i (u/d)) (hp₁ : p = binCDF d (i+1) (v/d)) :
    p ≤ V d c l := by
  have hc₀ : 0 < c := by linarith
  have hline : x = (1-f)*(c*(i+l)) + f*(c*((i+1 : ℕ)+l)) := by
    have h := (div_eq_iff hc₀.ne').mp (show x/c = b+l by linarith only [hb])
    push_cast
    rw [hb'] at h
    linarith only [h, show (1-f)*(c*(i+l)) + f*(c*((i : ℝ)+1+l)) =
      (i+f+l)*c by ring]
  by_cases h₀ : c*(i+l) ≤ u
  · rw [hp₀]
    exact (binCDF_le_candidate hc hl (show i < d by omega) h₀ hu).trans
      (benchmark_ge_candidate hc hl (h₀.trans hu))
  · by_cases h₁ : c*((i+1 : ℕ)+l) ≤ v
    · rw [hp₁]
      exact (binCDF_le_candidate hc hl hi h₁ hv).trans
        (benchmark_ge_candidate hc hl (h₁.trans hv))
    · have h₀' : 0 < c*(i+l)-u := sub_pos.mpr (lt_of_not_ge h₀)
      have h₁' : 0 < c*((i+1 : ℕ)+l)-v := sub_pos.mpr (lt_of_not_ge h₁)
      have he : (1-f)*(c*(i+l)-u) + f*(c*((i+1 : ℕ)+l)-v) = 0 := by
        linarith only [hx, hline, show (1-f)*(c*(i+l)-u) + f*(c*((i+1 : ℕ)+l)-v) =
          ((1-f)*(c*(i+l)) + f*(c*((i+1 : ℕ)+l))) - ((1-f)*u + f*v) by ring]
      have hh : 0 < (1-f)*(c*(i+l)-u) + f*(c*((i+1 : ℕ)+l)-v) := by
        rcases hf₀.eq_or_lt with h | h
        · rw [← h]
          simpa using h₀'
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hf₁) h₀'.le)
            (mul_pos h h₁')
      linarith only [he, hh]

end Chord
