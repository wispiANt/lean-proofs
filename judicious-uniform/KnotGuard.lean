module

public import Knots

@[expose] public section

/-! One rational inequality at F controls the speed on the entire left
strip. The same test also bounds the initial displacement. -/
open Set Real
noncomputable section
namespace TwoColours.Knots

def reserve (H : ℕ) (F E c lam : ℝ) :=
  H*((2*E-1)^2*E/(1-E) + c^2/(1-c^2)) + lam*(1-2*F-c)

variable {r H : ℕ} {F E L c lam v : ℝ}

lemma reserve_bound (hr : 2 ≤ r) (hu : r ≤ H)
    (he : E ∈ Ioc (1/2:ℝ) (7/10)) (hc : c ∈ Ioo (0:ℝ) 1)
    (ha : 0 ≤ lam) (hf : F < (1-c)/2) (hv : v ∈ Ico F (1/2)) :
    topZ r E + phi r c lam v ≤ reserve H F E c lam := by
  have e0 : 0 < E := by linarith [he.1]
  have e1 : 0 < 1-E := by linarith [he.2]
  have cp : 0 < 1-c^2 := by nlinarith [hc.1,hc.2]
  have hr0 := Nat.cast_nonneg (α := ℝ) r
  have hz : topZ r E ≤ r*((2*E-1)^2*E/(1-E)) := by
    have z := log_le_sub_one_of_pos (show 0 < 4*E*(1-E) by positivity)
    have z' := log_le_sub_one_of_pos (show 0 < 2*E by positivity)
    apply (add_le_add (mul_le_mul_of_nonneg_left z hr0)
      (mul_le_mul_of_nonneg_left z' (upperSlope_pos (by omega : 1 ≤ r) he).le)).trans
    unfold upperSlope
    apply le_of_eq
    field_simp
    ring
  have hl : -log (1-c^2) ≤ c^2/(1-c^2) := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr cp)
    rw [log_inv] at h
    apply h.trans
    field_simp
    linarith
  have hp : phi r c lam v ≤ r*(c^2/(1-c^2)) + lam*(1-2*F-c) := by
    unfold phi
    split
    · rw [neg_mul,← mul_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left hl hr0)
        (mul_le_mul_of_nonneg_left (by linarith [hv.1]) ha)
    next h =>
      have hlog : log (1-c^2) ≤ log (4*v*(1-v)) := by
        apply log_le_log cp
        nlinarith [mul_nonneg (show 0 ≤ c-(1-2*v) by linarith)
          (show 0 ≤ c+(1-2*v) by linarith [hv.2,hc.1])]
      rw [neg_mul,← mul_neg]
      exact (mul_le_mul_of_nonneg_left ((neg_le_neg hlog).trans hl) hr0).trans
        (le_add_of_nonneg_right (mul_nonneg ha (by linarith)))
  apply (add_le_add hz hp).trans
  rw [reserve,← add_assoc,← mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity)) _

lemma gap_guard (hr : 2 ≤ r) (hu : r ≤ H) (he : E ∈ Ioc (1/2:ℝ) (7/10))
    (hc : c ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ lam) (hf : F ∈ Ioo (0:ℝ) ((1-c)/2))
    (hl : 0 < L) (ok : reserve H F E c lam ≤ L*(2-F-1/(2*F)))
    (hv : v ∈ Ico F (1/2)) :
    logStrip r E L v + phi r c lam v ≤ (1-v)*L := by
  have h0 := hf.1.trans_le hv.1
  have hf0 := hf.1
  have hlog := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 2*v by positivity))
  rw [log_inv,← one_div] at hlog
  have hdiff : 1/(2*v) - 1/(2*F) ≤ F-v := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hv.1)
      (show 0 ≤ 1-2*v*F by nlinarith [hv.1,hv.2])]
  rw [logStrip,branch,ite_eq_left hv.2]
  linarith only [(reserve_bound hr hu he hc ha hf.2 hv).trans ok,
    mul_le_mul_of_nonneg_left hlog hl.le,mul_le_mul_of_nonneg_left hdiff hl.le]

theorem of_guard {l : ℕ} (hr : 2 ≤ l) (hlo : l ≤ r) (hu : r ≤ H)
    (hf : F ∈ Ioo (0:ℝ) ((1-c)/2)) (he : E ∈ Ioc (1/2:ℝ) (7/10))
    (hl : 0 < L) (hc : c ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ lam) (ha' : lam ≤ 1)
    (ht : lam ≤ 2*l*c/(1-c^2)) (hU : upperSlope H E < (l:ℝ)-1)
    (hL : L + max lam (2*H*c/(1+c)) < (l:ℝ)-1)
    (hcap : (1+F)*L ≤ (l:ℝ)-1)
    (ok : reserve H F E c lam ≤ L*(2-F-1/(2*F))) :
    Knots r F E L c lam := by
  have hF : F < 1/2 := by linarith [hf.2,hc.1]
  have hr' : 2 ≤ r := by omega
  have hn : 0 < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
  have hln : (l:ℝ)-1 ≤ (↑(r-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
    gcongr
  have hc0 := hc.1
  have hc1 : 0 < 1-c^2 := by nlinarith [hc.2]
  have he0 : 0 < 1-E := by linarith [he.2]
  have hg (v) (hv : v ∈ Ico F (1/2)) :
      1-exp (-((logStrip r E L v+phi r c lam v)/(↑(r-1:ℕ):ℝ))) ≤
        (1-v)*L/(↑(r-1:ℕ):ℝ) := by
    have hd := div_le_div_of_nonneg_right (gap_guard hr' hu he hc ha hf hl ok hv) hn.le
    linarith only [hd,add_one_le_exp (-((logStrip r E L v+phi r c lam v)/(↑(r-1:ℕ):ℝ)))]
  have delta : initial r F E L c lam ∈ Icc (0:ℝ) (1/2) := by
    have h0 := hf.1
    have hq : 0 < 1-F := by linarith
    let t := (logStrip r E L F+phi r c lam F)/(↑(r-1:ℕ):ℝ)
    have heq : initial r F E L c lam = (F*exp t-F)/(1-F) := rfl
    rw [heq]
    constructor
    · have hp : 0 ≤ t := by
        unfold t
        apply div_nonneg _ hn.le
        rw [logStrip,branch,ite_eq_left hF]
        exact add_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hl.le
          (log_nonpos (by positivity) (by linarith))).trans (topZ_pos (by omega) he).le))
          (phi_nonneg r hc ha ⟨hf.1.le,by linarith⟩)
      exact div_nonneg (sub_nonneg.mpr (le_mul_of_one_le_right h0.le (one_le_exp_iff.mpr hp))) hq.le
    have hh := hg F ⟨le_rfl,hF⟩
    have hb : 1-exp (-t) ≤ (1-F)/(1+F) :=
      hh.trans ((div_le_div_iff₀ hn (by positivity)).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_left (hcap.trans hln) hq.le]))
    rw [exp_neg,le_div_iff₀ (by positivity : 0 < 1+F)] at hb
    field_simp at hb
    rw [div_le_iff₀ hq]
    linarith
  refine ⟨hr',hf,he,hl,hc,⟨ha,ht.trans (by gcongr)⟩,?_,?_,delta.2,?_,?_⟩
  · apply lt_of_le_of_lt _ (hU.trans_le hln)
    unfold upperSlope
    have h : 0 < 2*E-1 := by linarith [he.1]
    gcongr
  · apply lt_of_le_of_lt _ (hL.trans_le hln)
    gcongr
  · intro v hv
    dsimp only
    rw [phiP,ite_eq_left (hv.2.trans hf.2)]
    have hd := delta.1
    have hv0 := hv.1
    have hv1 : 0 < 1-v := by linarith [hv.2]
    have hh : 0 ≤ (↑(r-1:ℕ):ℝ)*initial r F E L c lam /
        (v+(1-v)*initial r F E L c lam) := by positivity
    nlinarith [hv.2]
  · intro v hv
    apply (hg v hv).trans
    have hp := (phiP_left r hc ha ⟨hf.1.trans_le hv.1,hv.2⟩).2
    have hq : 0 < 1-v := by linarith [hv.2]
    gcongr
    linarith

end TwoColours.Knots
