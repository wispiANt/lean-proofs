module

public import Theta

@[expose] public section

open Set Filter Topology
noncomputable section
namespace TwoColours
variable {r : ℕ} {C : Clock r} {R : ℝ → ℝ} {z : Prices}
    {dh dy m : ℝ → ℝ} {v p : ℝ}

lemma eta_nn (C : Clock r) (hp : p ∈ Ioo (0:ℝ) 1) : 0 ≤ eta C p :=
  div_nonneg (sub_nonneg.mpr (C.above _ hp)) (sub_pos.mpr hp.2).le

lemma SmoothClock.dh_nn (s : SmoothClock C dh dy m) (hv : v ∈ Ioo (0:ℝ) 1) :
    0 ≤ dh v := by
  have hd := (s.h v hv).Ici_of_Ioi.mono (Icc_subset_Ici_self : Icc v 1 ⊆ Ici v)
  exact hd.nonneg_of_monotoneOn ((uniqueDiffOn_Icc hv.2) v ⟨le_rfl,hv.2.le⟩).accPt
    (C.hm.mono (Icc_subset_Icc hv.1.le le_rfl))

lemma SmoothClock.identity (s : SmoothClock C dh dy m) (hv : v ∈ Ioo (0:ℝ) 1) :
    dh v = 1-eta C v+(1-v)*dy v := by
  have he (b : ℝ) (hb : b < 1) : b+(1-b)*eta C b = C.h b := by
    have := sub_pos.mpr hb
    unfold eta
    field_simp
    ring
  have hd := hasDerivWithinAt_id v (Ioi v)
  have h := hd.add ((hd.const_sub 1).mul (s.y v hv))
  have h' := h.congr_of_eventuallyEq (f₁ := C.h)
    (by filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hv.2)] with b hb; exact (he b hb).symm)
    (he v hv.2).symm
  have hu := uniqueDiffWithinAt_Ioi v
  rw [← (s.h v hv).derivWithin hu,h'.derivWithin hu]
  simp only [id_eq]
  ring

def diagonal (r j : ℕ) (y : ℝ) :=
  y^j*(1-y)^(r-1-j) + r*primitive (r-1) j y

def extra (C : Clock r) (R : ℝ → ℝ) (z : Prices) (dh : ℝ → ℝ)
    (j : ℕ) (p v : ℝ) :=
  dh v * (1-eta C v)^(r-1-j-1) * ((1-p)/(1-v))^(j+1) * eta C p^j *
    (if z j p^(r-1-j) < (1-C.h v)^(r-1-j) then R p else 0)

lemma Shape.diagonal (h : Shape C R z) (s : SmoothClock C dh dy m)
    {j : ℕ} (hj : j < r-1) (hv : v ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (hle : v ≤ p) :
    kernel C R z dh dy j p v ≤ TwoColours.diagonal r j (eta C v) + extra C R z dh j p v := by
  have hq := sub_pos.mpr hv.2
  have hpq := sub_pos.mpr hp.2
  have hn : 0 ≤ 1-eta C v := by
    have := survival_nn C (Ioo_subset_Icc_self hv)
    exact sub_nonneg.mpr ((div_le_one hq).mpr (by linarith))
  have ht := pow_le_one₀ (div_nonneg hpq.le hq.le)
    ((div_le_one hq).mpr (sub_le_sub_left hle 1)) (n := j+1)
  have hy := pow_le_pow_left₀ (eta_nn C hp)
    (h.anti (Ioo_subset_Ico_self hv) (Ioo_subset_Ico_self hp) hle) j
  have hD := mul_nonneg (s.dh_nn hv) (pow_nonneg hn (r-1-j-1))
  have hd := mul_le_mul (mul_le_of_le_one_right hD ht) hy (pow_nonneg (eta_nn C hp) _) hD
  unfold kernel TwoColours.diagonal extra
  dsimp only
  have he : (1-eta C v)^(r-1-j) = (1-eta C v)^(r-1-j-1)*(1-eta C v) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [he]
  linear_combination hd + (1-eta C v)^(r-1-j-1)*eta C v^j * s.identity hv

end TwoColours
