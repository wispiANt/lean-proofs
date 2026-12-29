module
public import Critical.Hazard
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Real Filter Topology
namespace Critical.Finite
local notation "I" => Ioo (0 : ℝ) 1
variable {n : ℕ} {u v q : ℝ}

theorem falls {f : ℝ → ℝ} {x y d : ℝ} (h : HasDerivAt f d x) (hd : d < 0) (l : x < y) :
    ∃ z ∈ Ioo x y, f z < f x := by
  obtain ⟨z,a,b⟩ := (((hasDerivAt_iff_tendsto_slope_left_right.mp h).2.eventually
    (gt_mem_nhds hd)).and (Ioo_mem_nhdsGT l)).exists
  rw [slope_def_field] at a
  exact ⟨z,b,by linarith [(div_lt_iff₀ (sub_pos.mpr b.1)).mp a]⟩

theorem positive {f d : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (l : Tendsto f (𝓝[<] 1) (𝓝 z)) (h : ∀ x ∈ I, HasDerivAt f (d x) x)
    (e : ∀ x ∈ I, f x ≤ 0 → d x < 0) (hq : q ∈ I) : 0 < f q := by
  by_contra! a
  obtain ⟨x,hx,g⟩ := falls (h q hq) (e q hq a) hq.2
  obtain ⟨y,b,c⟩ := ((l.eventually (lt_mem_nhds ((g.trans_le a).trans_le hz))).and
    (Ioo_mem_nhdsLT hx.2)).exists
  have sub := Icc_subset_Ioo (hq.1.trans hx.1) c.2
  have cont : ContinuousOn f (Icc x y) := fun w hw => (h w (sub hw)).continuousAt.continuousWithinAt
  obtain ⟨m,hm,r⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr c.1.le) cont
  have u : f m ≤ f x := r (left_mem_Icc.mpr c.1.le)
  have v : m < y := hm.2.lt_of_ne (by rintro rfl; exact b.not_ge u)
  obtain ⟨w,hw,k⟩ := falls (h m (sub hm)) (e m (sub hm) (u.trans (g.le.trans a))) v
  exact k.not_ge (r ⟨hm.1.trans hw.1.le,hw.2.le⟩)

theorem haz_nonneg (hu : u ∈ Icc (0 : ℝ) n) (hq : q ∈ I) : 0 ≤ haz n u q := by
  rcases hu.2.eq_or_lt with h|h
  · simp [h,haz]
  exact (haz_pos (n := n) ⟨hu.1,h⟩ hq).le

theorem haz_anti (hu : u ∈ Icc (0 : ℝ) n) (hv : v ∈ Icc (0 : ℝ) n) (h : u < v)
    (hq : q ∈ I) : haz n v q < haz n u q := by
  rw [← sub_pos]
  apply positive (sub_nonneg.mpr (by linarith : (n:ℝ)-v ≤ n-u))
    ((haz_lim hu).sub (haz_lim hv)) (fun x hx => (haz_deriv hu hx).sub (haz_deriv hv hx)) _ hq
  intro x hx e
  have a : aux n u x < aux n v x := by unfold aux; linarith
  have b := haz_pos (n := n) ⟨hu.1,h.trans_le hv.2⟩ hx
  rw [← sub_div]
  exact div_neg_of_neg_of_pos (sub_neg.mpr
    (mul_lt_mul' (sub_nonpos.mp e) a (haz_bounds hu hx).1.le (b.trans_le (sub_nonpos.mp e))))
    (mul_pos hx.1 (sub_pos.mpr hx.2))

theorem aux_mono (hu : u ∈ Icc (0 : ℝ) n) (hv : v ∈ Icc (0 : ℝ) n) (h : u < v)
    (hq : q ∈ I) : aux n u q < aux n v q := by
  have l := ((haz_lim hv).sub (haz_lim hu)).add_const (v-u)
  have z : 0 ≤ ((n:ℝ)-v)-(n-u)+(v-u) := by linarith
  suffices 0 < haz n v q - haz n u q + (v-u) by unfold aux; linarith
  apply positive z l (fun x hx => ((haz_deriv hv hx).sub (haz_deriv hu hx)).add_const (v-u)) _ hq
  intro x hx e
  have a : aux n v x ≤ aux n u x := by unfold aux; linarith
  rw [← sub_div]
  apply div_neg_of_neg_of_pos _ (mul_pos hx.1 (sub_pos.mpr hx.2))
  exact sub_neg.mpr ((mul_lt_mul_of_pos_right (haz_anti hu hv h hx) (haz_bounds hv hx).1).trans_le
    (mul_le_mul_of_nonneg_left a (haz_nonneg hu hx)))

theorem haz_mid (hu : u ∈ Icc (0 : ℝ) n) (hv : v ∈ Icc (0 : ℝ) n) (h : u < v)
    (hq : q ∈ I) : 2*haz n ((u+v)/2) q < haz n u q + haz n v q := by
  have hm : (u+v)/2 ∈ Icc (0:ℝ) n := by constructor <;> linarith [hu.1,hv.2]
  rw [← sub_pos]
  apply positive (show 0 ≤ ((n:ℝ)-u)+(n-v)-2*(n-(u+v)/2) by linarith)
    (((haz_lim hu).add (haz_lim hv)).sub ((haz_lim hm).const_mul 2))
    (fun x hx => ((haz_deriv hu hx).add (haz_deriv hv hx)).sub ((haz_deriv hm hx).const_mul 2)) _ hq
  intro x hx e
  have a : aux n u x + aux n v x ≤ 2*aux n ((u+v)/2) x := by unfold aux; linarith
  have b := mul_neg_of_pos_of_neg (sub_pos.mpr (haz_anti hu hv h hx)) (sub_neg.mpr (aux_mono hu hv h hx))
  have c := mul_le_mul (sub_nonpos.mp e) a (add_pos (haz_bounds hu hx).1 (haz_bounds hv hx).1).le
    (mul_nonneg (by norm_num) (haz_nonneg hm hx))
  rw [← mul_div_assoc,← add_div,← sub_div]
  apply div_neg_of_neg_of_pos _ (mul_pos hx.1 (sub_pos.mpr hx.2))
  linarith only [b,c]
end Critical.Finite
