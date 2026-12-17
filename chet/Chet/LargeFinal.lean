module

public import Chet.LargeBridge
public import Chet.SeriesBridge
public import Chet.LargeShoot

@[expose] public section

namespace Chet
open PowerSeries Large

theorem large_bridge {m : ℕ} (hm : 128 ≤ m) :
    ∃ (r : ℝ) (H A : Series), SeriesWitness m r H A := by
  obtain ⟨h,a,U,w,g,mh,ha,u0,w0,g0,pa,logd,step,last,neg⟩ := shoot m hm
  have mp : 0 < m := by omega
  obtain ⟨S,s0,idn,root⟩ := shooting_bridge mp mh u0 w0 g0 pa logd step last
  refine ⟨a⁻¹, series_bridge mp ha (inv_mul_cancel₀ ha.ne') s0 ?_ ?_ root (.inl idn)⟩
  · rw [coeff_mk,g0]
  · simpa only [coeff_mk] using neg

end Chet
