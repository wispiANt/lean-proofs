module

public import Joined.Recover.BarrierDeviation
public import Joined.Recover.LocalWidths

@[expose] public section

open Finset

namespace Window.Recover

/-- The maximum in the definition of the height controls every prefix. -/
theorem prefix_lower_of_barrier {a : Parameters} {J : ℕ} {X : Row a.n}
    (hv : 0 < a.ϑ) {H : ℝ} (hX : barrierHeight a J X ≤ H) {v : ℕ} (hvn : v ≤ a.n) :
    a.ϑ*|(v : ℝ)-width a J|/(4*a.r)-H/a.ϑ ≤ centeredAtWidth a X v := by
  classical
  let f (u : ℕ) := a.ϑ*(a.ϑ*|(u : ℝ)-width a J|/(((4 : ℕ) : ℝ)*a.r)-centeredAtWidth a X u)
  have hm : f v ∈ insert 0 ((range (a.n+1)).image f) :=
    mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (by omega)))
  have hb : f v ≤ barrierHeight a J X := le_max' _ _ hm
  have hh := (le_div_iff₀ hv).mpr (show
    (a.ϑ*|(v : ℝ)-width a J|/(4*a.r)-centeredAtWidth a X v)*a.ϑ ≤ H from
      (by simpa only [mul_comm, f, Nat.cast_ofNat] using hb.trans hX))
  linarith only [hh]

/-- Recenter the lower prefix barrier at a second reference width. -/
theorem recenter_barrier {a : Parameters} {D : Family a.n} {J K : ℕ} {X Y : Row a.n}
    (hr : 3 ≤ a.r) (hv : 0 < a.ϑ) (hShift : Shifted D) (hAdm : Admissible a D)
    (hX : X ∈ D) (hY : Y ∈ D) {H : ℝ}
    (hBX : barrierHeight a J X ≤ H) (hBY : barrierHeight a K Y ≤ H)
    {v : ℕ} (hvn : v ≤ a.n) :
    a.ϑ*|(v : ℝ)-width a K|/(4*a.r)-4*H/a.ϑ ≤ centeredAtWidth a X v := by
  have hW := width_separation a D hr hShift hAdm X Y hX hY a.ϑ H
    (width a J) (width a K) hv
    (fun _ hn => prefix_lower_of_barrier hv hBX hn)
    (fun _ hn => prefix_lower_of_barrier hv hBY hn)
  have hR : (0 : ℝ) < a.r := by exact_mod_cast (by omega : 0 < a.r)
  have hDist : a.ϑ*|(width a J : ℝ)-width a K|/(4*a.r) ≤ 3*H/a.ϑ := by
    have hh := mul_le_mul_of_nonneg_left hW hv.le
    rw [div_le_div_iff₀ (show 0 < 4*(a.r : ℝ) by positivity) hv]
    have he : a.ϑ*(12*a.r*H/a.ϑ^2)*a.ϑ=3*H*(4*a.r) := by
      field_simp [hv.ne']
      ring
    have hh' := mul_le_mul_of_nonneg_right hh hv.le
    rwa [he] at hh'
  have hTri := abs_sub_le (v : ℝ) (width a J : ℝ) (width a K : ℝ)
  have hTri' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTri hv.le)
    (show 0 ≤ 4*(a.r : ℝ) by positivity)
  rw [mul_add,add_div] at hTri'
  have hBX' := prefix_lower_of_barrier hv hBX hvn
  rw [show 4*H/a.ϑ=3*H/a.ϑ+H/a.ϑ by ring]
  linarith only [hTri',hDist,hBX']

end Window.Recover
