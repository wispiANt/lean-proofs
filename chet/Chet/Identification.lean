module

public import Chet.Stationary
public import Chet.Walk
public import Chet.FiniteBridge

@[expose] public section

namespace Chet
open PowerSeries Finset
noncomputable section

variable {m : ℕ} {h : ℕ → ℝ} {r : ℝ} {H A : Series}

theorem identifies (hm : 0 < m) (w : SeriesWitness m r H A) :
    Construction m (fun i => coeff i H) := by
  let f := fun i => coeff i H
  have pos : 0 < f 0 := w.2.2.2.2.2.1 0 hm
  refine ⟨pos,?_,?_⟩
  · change coeff 0 H ^ m = _
    rw [w.1]
    apply mul_right_cancel₀ (show (m:ℝ)+1 ≠ 0 by positivity)
    rw [inv_mul_cancel₀ (by positivity)]
    exact w.2.2.2.2.1
  intro k hk km
  have tr := trace_one (band_matrix m f) pos (columns (row_sum_lt f)) (uniform_first w) hk
  have e := traceCorrection hk km f
  rw [tr] at e
  have l : (k:ℝ) < m := by exact_mod_cast km
  have hn : (k:ℝ) * ((m:ℝ)-k) * f 0 ^ (k-1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (sub_pos.mpr l).ne') (pow_ne_zero _ pos.ne')
  exact (eq_div_iff hn).mpr (by rw [mul_comm]; exact e.symm)

theorem of_series (hm : 0 < m) (hc : Construction m h) (w : SeriesWitness m r H A) :
    ∀ i j, 0 ≤ matrix m h i j := by
  have e := unique hm hc (identifies hm w)
  obtain ⟨_,_,_,_,_,hh,hb,he⟩ := w
  have be (i : ℕ) (hi : i < m) :
      border h i = 1-∑ j ∈ range (i+1), coeff j H := by
    unfold border
    congr 1
    apply sum_congr rfl
    exact fun j hj => e j (by simp at hj; omega)
  apply entrywise
  · intro j hj
    rw [e j hj]
    exact (hh j hj).le
  · intro i hi
    rw [be i hi]
    exact (hb i hi).le
  · unfold corner
    rw [sum_congr rfl (fun i hi => be i (mem_range.mp hi))]
    exact he.le

theorem finite_chet (hm : 0 < m) (hlt : m < 128) (hc : Construction m h) :
    ∀ i j, 0 ≤ matrix m h i j := by
  obtain ⟨H,A,w⟩ := finite_bridge hm hlt hc.1 hc.2.1
  exact of_series hm hc w

end
end Chet
