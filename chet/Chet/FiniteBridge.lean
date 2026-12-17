module

public import Chet.SeriesBridge
public import Chet.Sound
public import Chet.Existence

@[expose] public section

namespace Chet

theorem finite_bridge {m : ℕ} {r : ℝ} (hm : 0 < m) (hm' : m < 128)
    (hr : 0 < r) (h : r^m = ((m:ℝ)+1)⁻¹) :
    ∃ H A : Series, SeriesWitness m r H A := by
  obtain ⟨s,g,rec⟩ := recurrence_exists m r⁻¹
  have har : (r⁻¹)^m = (m:ℝ)+1 := by rw [inv_pow,h,inv_inv]
  exact recurrence_bridge hm (inv_pos.mpr hr) (mul_inv_cancel₀ hr.ne') har rec
    (fun k hk hkm => (finiteSigns hm hm' (inv_pos.mpr hr) har rec k hk hkm).2)

end Chet
