module

public import Knots
public import RightTail

@[expose] public section

open Set Real
noncomputable section
namespace TwoColours.Tail

lemma small_exp {u : ℝ} (hu : 0 ≤ u) (hs : u ≤ 0.00174) :
    exp u - 1 ≤ 1.001*u := by
  have h : 0 < 1-u/8 := by linarith
  have he := exp_bound_div_one_sub_of_interval (by linarith : 0 ≤ u/8) (by linarith)
  rw [sub_le_iff_le_add,show exp u = exp (u/8)^8 by rw [← exp_natCast_mul]; norm_num; ring]
  apply (pow_le_pow_left₀ (exp_pos _).le he 8).trans
  rw [div_pow,div_le_iff₀ (by positivity)]
  have h3 := pow_nonneg hu 3
  have h5 := pow_nonneg hu 5
  have h7 := pow_nonneg hu 7
  nlinarith only [hu,mul_le_mul_of_nonneg_right hs hu,h3,pow_nonneg hu 5,
    mul_le_mul_of_nonneg_right hs h3,mul_le_mul_of_nonneg_right hs h5,
    h7,mul_le_mul_of_nonneg_right hs h7,pow_nonneg hu 9]

variable {r : ℕ} {L v : ℝ} (hr : 29929 ≤ r) (hl : 173 ≤ L) (he : L^2 = r)
include hl in
lemma join : 0.8/L ∈ Ioo (0:ℝ) 0.01 := by
  have h : 0 < L := by linarith
  exact ⟨by positivity,(div_lt_iff₀ h).mpr (by linarith)⟩

include hl in
lemma cj : 0.8/L ∈ Ioo (0:ℝ) 1 := ⟨(join hl).1,by linarith [(join hl).2]⟩

include hl he in
lemma c_sq : r*(0.8/L)^2 = (0.64:ℝ) := by
  have h : 0 < L := by linarith
  rw [← he]; field_simp; ring

include hl he in
lemma phi_cap (hv : v ≤ 1/2) : phi r (0.8/L) 0 v ≤ 0.641 := by
  let c := 0.8/L
  have hc : 0 < 1-c^2 := by unfold c; nlinarith [(join hl).1,(join hl).2]
  have hb : -(r:ℝ)*log (1-c^2) ≤ 0.641 := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hc)
    rw [log_inv,← one_div,div_sub_one hc.ne'] at h
    rw [neg_mul,← mul_neg]
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hc]
    have hs : (r:ℝ)*c^2 = 0.64 := c_sq hl he
    have ha : c < 0.01 := (join hl).2
    have hp : 0 < c := (join hl).1
    nlinarith
  unfold phi
  split
  · simpa [c] using hb
  · rename_i h
    have ha : (1-c)/2 ≤ v := le_of_not_gt h
    have hd : 1-c^2 ≤ 4*v*(1-v) := by nlinarith [(join hl).1,show 0 < c from (join hl).1]
    exact (mul_le_mul_of_nonpos_left (log_le_log hc hd) (by simp)).trans hb

include hr hl he in
lemma gap_left (hv : v ∈ Ico (3/8:ℝ) (1/2)) :
    logStrip r (tailE r) L v + phi r (0.8/L) 0 v ∈ Ioc (0:ℝ) (0.3*L) := by
  have hp : 0 < 2*v := by linarith [hv.1]
  have hn := log_nonpos hp.le (by linarith [hv.2])
  have hL : 0 < L := by linarith
  rw [logStrip,branch,ite_eq_left hv.2]
  constructor
  · exact add_pos_of_pos_of_nonneg
      (sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hL.le hn).trans_lt
        (topZ_pos (by omega) (tailE_mem hr))))
      (phi_nonneg r (cj hl) le_rfl ⟨by linarith [hv.1],by linarith [hv.2]⟩)
  have hlog : -log (2*v) ≤ 0.29 := by
    rw [← log_inv,log_le_iff_le_exp (inv_pos.mpr hp)]
    have hu : (2*v)⁻¹ ≤ 4/3 := by
      rw [← one_div,div_le_iff₀ hp]
      linarith [hv.1]
    refine hu.trans ((le_trans ?_) (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.29) 4))
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hr' : (29929:ℝ) ≤ r := by exact_mod_cast hr
  have hz : topZ r (tailE r) ≤ 0.001 :=
    (tailZ_bound hr).trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
  nlinarith [phi_cap hl he hv.2.le,mul_le_mul_of_nonneg_left hlog hL.le]

include hr hl he in
lemma strip_x (hv : v ∈ Ico (3/8:ℝ) (1/2)) :
    let f := phi r (0.8/L) 0 v
    let n := (↑(r-1:ℕ):ℝ)
    let e := initial r v (tailE r) L (0.8/L) 0
    0 ≤ e ∧ n*e ≤ 1.001*(81/(4*r)+L*(1-2*v)+f) := by
  intro f n e
  let g := logStrip r (tailE r) L v + f
  have hn : n = L^2-1 := by unfold n; rw [Nat.cast_sub (by omega),Nat.cast_one,he]
  have hn0 : 0 < n := by nlinarith
  have hL : 0 < L := by linarith
  have hp : 0 < v := by linarith [hv.1]
  have hq : 0 < 1-v := by linarith [hv.2]
  have hg : g ∈ Ioc (0:ℝ) (0.3*L) := gap_left hr hl he hv
  have hu : g/n ≤ 0.00174 := (div_le_iff₀ hn0).mpr (by
    nlinarith [hg.2,mul_nonneg (sub_nonneg.mpr hl) hL.le])
  have hu0 := div_nonneg hg.1.le hn0.le
  have heq : e = v/(1-v)*(exp (g/n)-1) := by
    change (v*exp (g/n)-v)/(1-v) = _
    ring
  rw [heq]
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_exp_iff.mpr hu0)),?_⟩
  have hlog := log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 2*v))
  rw [log_inv,← one_div] at hlog
  have ht : v/(1-v)*(-log (2*v)) ≤ 1-2*v := by
    apply (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ v/(1-v))).trans
    field_simp
    nlinarith [sq_nonneg (1-2*v)]
  have hf : 0 ≤ f := phi_nonneg r (cj hl) le_rfl ⟨hp.le,by linarith [hv.2]⟩
  have hz := topZ_pos (by omega : 1 ≤ r) (tailE_mem hr)
  have hw := mul_le_mul_of_nonneg_right
    (show v/(1-v) ≤ 1 from (div_le_iff₀ hq).mpr (by linarith [hv.2])) (add_nonneg hz.le hf)
  calc
    _ ≤ n*(v/(1-v)*(1.001*(g/n))) := by gcongr; exact small_exp hu0 hu
    _ = 1.001*(v/(1-v)*g) := by field_simp
    _ ≤ _ := by
      unfold g
      rw [logStrip,branch,ite_eq_left hv.2]
      linarith only [hw,mul_le_mul_of_nonneg_left ht hL.le,tailZ_bound hr]

end TwoColours.Tail
