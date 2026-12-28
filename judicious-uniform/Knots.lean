module

public import Strip
public import RightStrip

@[expose] public section

open Set Real
noncomputable section
namespace TwoColours

def branch (r : ℕ) (E L v : ℝ) := if v < 1/2 then L else upperSlope r E
def logStrip (r : ℕ) (E L v : ℝ) := topZ r E - branch r E L v * log (2*v)
def initial (r : ℕ) (F E L c lam : ℝ) :=
  (ClockData.strip (r-1) (logStrip r E L) (phi r c lam) F-F)/(1-F)

structure Knots (r : ℕ) (F E L c lam : ℝ) : Prop where
  rank : 2 ≤ r
  f : F ∈ Ioo (0:ℝ) ((1-c)/2)
  e : E ∈ Ioc (1/2:ℝ) (7/10)
  slope : 0 < L
  join : c ∈ Ioo (0:ℝ) 1
  tangent : lam ∈ Icc (0:ℝ) (2*r*c/(1-c^2))
  right : upperSlope r E < (↑(r-1:ℕ):ℝ)
  left : L + max lam (2*r*c/(1+c)) < (↑(r-1:ℕ):ℝ)
  cap : initial r F E L c lam ≤ 1/2
  growth : ∀ v ∈ Ioo 0 F, let δ := initial r F E L c lam;
                           0 < 1+(↑(r-1:ℕ):ℝ)*δ/(v+(1-v)*δ)+phiP r c lam v
  test : ∀ v ∈ Ico F (1/2),
    1-exp (-((logStrip r E L v+phi r c lam v)/(↑(r-1:ℕ):ℝ))) ≤
      (1-v)*(L-phiP r c lam v)/(↑(r-1:ℕ):ℝ)

lemma zDeriv (r : ℕ) (E L : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivWithinAt (logStrip r E L) (-branch r E L v/v) (Ioi v) v := by
  have hd (a : ℝ) : HasDerivWithinAt (fun x : ℝ => topZ r E-a*log (2*x)) (-a/v) (Ioi v) v := by
    have h := ((hasDerivAt_id' v).const_mul (2:ℝ)).log (by positivity)
    refine ((h.const_mul a).const_sub (topZ r E)).hasDerivWithinAt.congr_deriv ?_
    field_simp
  unfold logStrip branch
  simp only [ite_mul,sub_ite]
  apply join_deriv
  · intro h; rw [ite_eq_left h]; exact hd _
  · intro h; rw [ite_eq_right (not_lt.mpr h)]; exact hd _

namespace Knots
variable {r : ℕ} {F E L c lam : ℝ} (k : Knots r F E L c lam)
include k
lemma half : F < 1/2 := by linarith [k.f.2,k.join.1]
lemma hi : E < 1 := by linarith [k.e.2]
lemma zc : ContinuousOn (logStrip r E L) (Icc F E) := by
  have hc (a : ℝ) : ContinuousOn (fun x : ℝ => topZ r E-a*log (2*x)) (Icc F E) :=
    continuousOn_const.sub (continuousOn_const.mul
      ((continuousOn_const.mul continuousOn_id).log fun x hx => (mul_pos
        (by norm_num : (0:ℝ) < 2) (k.f.1.trans_le hx.1)).ne'))
  unfold logStrip branch
  simp only [ite_mul,sub_ite]
  exact glue_lt ((hc L).mono (Icc_subset_Icc le_rfl k.e.1.le))
    ((hc _).mono (Icc_subset_Icc k.half.le le_rfl)) (by norm_num)

lemma high_left {v : ℝ} (hv : v ∈ Ico F (1/2)) :
    0 < logStrip r E L v + phi r c lam v := by
  have hp := k.f.1.trans_le hv.1
  have hn := log_nonpos (by positivity : 0 ≤ 2*v) (by linarith [hv.2])
  rw [logStrip,branch,ite_eq_left hv.2]
  exact add_pos_of_pos_of_nonneg
    (sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos k.slope.le hn).trans_lt
      (topZ_pos (by have := k.rank; omega) k.e)))
    (phi_nonneg r k.join k.tangent.1 ⟨hp.le,by linarith [hv.2]⟩)

def strip : Strip r where
  F := F
  E := E
  δ := initial r F E L c lam
  Z := logStrip r E L
  φ := phi r c lam
  P := phiP r c lam
  M := branch r E L
  rank := k.rank
  lo := k.f.1
  mid := k.half.trans k.e.1
  hi := k.hi
  delta := by
    have hn : 0 < (↑(r-1:ℕ):ℝ) := by
      have := k.rank
      exact_mod_cast (show 0 < r-1 by omega)
    refine ⟨div_pos (sub_pos.mpr ?_) (by linarith [k.half]),k.cap.trans_lt (by norm_num)⟩
    exact lt_mul_of_one_lt_right k.f.1 (one_lt_exp_iff.mpr
      (div_pos (k.high_left ⟨le_rfl,k.half⟩) hn))
  left := by
    have hf : 0 < 1-F := by linarith [k.half]
    rw [initial,mul_div_cancel₀ _ hf.ne']
    ring
  right := by
    have he := k.e.1
    rw [logStrip,branch,ite_eq_right (not_lt.mpr he.le),phi,
      ite_eq_right (by linarith [k.join.1]),topZ]
    ring
  zc := k.zc
  pc := phi_cont r k.join lam
  pn := fun _ hv => phi_nonneg r k.join k.tangent.1 hv
  zd := fun _ hv => zDeriv r E L (k.f.1.trans_le hv.1)
  pd := fun _ hv => phi_deriv r c lam hv
  high := by
    intro v hv
    rcases lt_or_ge v (1/2) with h|h
    · exact (k.high_left ⟨hv.1,h⟩).le
    rw [logStrip,branch,ite_eq_right (not_lt.mpr h)]
    exact (strip_right r k.join.1 lam k.e ⟨h,hv.2.le⟩).1
  fast := by
    intro v hv
    unfold branch
    split
    next h =>
      have ha := (phiP_left r k.join k.tangent.1 ⟨k.f.1.trans_le hv.1,h⟩).1
      linarith [k.left]
    next h =>
      exact (sub_le_self _ (phiP_right r k.join.1 lam k.e
        ⟨le_of_not_gt h,hv.2.le⟩).1).trans_lt k.right
  slow := by
    intro v hv
    rcases lt_or_ge v (1/2) with h|h
    · rw [branch,ite_eq_left h]
      exact k.test v ⟨hv.1,h⟩
    rw [logStrip,branch,ite_eq_right (not_lt.mpr h)]
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (strip_right r k.join.1 lam k.e ⟨h,hv.2.le⟩).2 (by positivity))
    linarith only [add_one_le_exp (-((topZ r E - upperSlope r E * log (2*v) +
      phi r c lam v) / (↑(r-1:ℕ):ℝ)))]
  leftPos := k.growth
  midPos := by
    intro v _
    unfold branch
    split
    · linarith [k.slope]
    · linarith [upperSlope_pos (by have := k.rank; omega : 1 ≤ r) k.e]
  rightPos := by
    intro v hv
    rw [phiP,ite_eq_right (by linarith [hv.1,k.e.1,k.join.1])]
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg
      (mul_nonneg (by positivity) (by linarith [hv.1,k.e.1])) (sub_pos.mpr hv.2).le)

def clock := k.strip.data.clock (by have := k.rank; omega)

lemma budget (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
    (4*v*(1-v))^r ≤ k.clock.τ v := phi_budget r k.join k.tangent.2 hv

end Knots
end TwoColours
