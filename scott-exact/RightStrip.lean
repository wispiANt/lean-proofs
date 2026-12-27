module

public import Phi

@[expose] public section

open Real Set
noncomputable section
namespace TwoColours

def upperSlope (r : ℕ) (E : ℝ) := r*(2*E-1)/(1-E)
def topZ (r : ℕ) (E : ℝ) :=
  r*log (4*E*(1-E)) + upperSlope r E * log (2*E)

variable {r : ℕ} {E v c : ℝ}

lemma upperSlope_pos (hr : 1 ≤ r) (hE : E ∈ Ioc (1/2:ℝ) (7/10)) :
    0 < upperSlope r E := by
  have h1 : 0 < 2*E-1 := by linarith [hE.1]
  have h2 : 0 < 1-E := by linarith [hE.2]
  have hr' : 0 < r := hr
  unfold upperSlope
  positivity

/-- Decompose the gap at v into two log-ratios. -/
lemma topZ_gap (r : ℕ) (hE : E ∈ Ioc (1/2:ℝ) (7/10)) (hv : v ∈ Icc (1/2) E) :
    topZ r E - upperSlope r E * log (2*v) - r*log (4*v*(1-v)) =
    (r+upperSlope r E)*log (E/v) + r*log ((1-E)/(1-v)) := by
  have hv' : 0 < v := by linarith [hv.1]
  have hv'' : 0 < 1-v := by linarith [hv.2,hE.2]
  have he : 0 < E := by linarith [hE.1]
  have he' : 0 < 1-E := by linarith [hE.2]
  rw [topZ,log_mul (mul_pos (by norm_num) he).ne' he'.ne',
    log_mul (mul_pos (by norm_num) hv').ne' hv''.ne',
    log_mul (by norm_num : (4:ℝ) ≠ 0) he.ne',log_mul (by norm_num : (4:ℝ) ≠ 0) hv'.ne',
    log_mul (by norm_num : (2:ℝ) ≠ 0) he.ne',log_mul (by norm_num : (2:ℝ) ≠ 0) hv'.ne',
    log_div he.ne' hv'.ne',log_div he'.ne' hv''.ne']
  ring

private lemma tangent_cancel (r : ℕ) (hE : E ∈ Ioc (1/2:ℝ) (7/10)) (v : ℝ) :
    (r+upperSlope r E)*(v/E-1) + r*((1-v)/(1-E)-1) = 0 := by
  have he : 0 < E := by linarith [hE.1]
  have he' : 0 < 1-E := by linarith [hE.2]
  unfold upperSlope
  field_simp
  ring

lemma topZ_pos (hr : 1 ≤ r) (hE : E ∈ Ioc (1/2:ℝ) (7/10)) : 0 < topZ r E := by
  have he : 0 < E := by linarith [hE.1]
  have he' : 0 < 1-E := by linarith [hE.2]
  let v := (1/2:ℝ)
  have hv : 0 < v := by norm_num [v]
  have hv' : 0 < 1-v := by norm_num [v]
  have hne : v/E ≠ 1 := by
    exact ne_of_lt ((div_lt_one he).mpr hE.1)
  have h1 := log_lt_sub_one_of_pos (div_pos hv he) hne
  have h2 := log_le_sub_one_of_pos (div_pos hv' he')
  rw [log_div hv.ne' he.ne'] at h1
  rw [log_div hv'.ne' he'.ne'] at h2
  have hu := upperSlope_pos hr hE
  have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1
    (show 0 < r+upperSlope r E by positivity))
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) r))
  rw [tangent_cancel r hE v] at h
  have heq := topZ_gap r hE (show v ∈ Icc (1/2) E from ⟨le_rfl,hE.1.le⟩)
  rw [log_div he.ne' hv.ne',log_div he'.ne' hv'.ne',
    show 2*v = 1 by norm_num [v], show 4*v*(1-v) = 1 by norm_num [v],log_one] at heq
  linarith only [h,heq]

variable (r) (hc : 0 < c) (lam : ℝ) (hE : E ∈ Ioc (1/2:ℝ) (7/10)) (hv : v ∈ Icc (1/2) E)
include hc hE hv

lemma phiP_right : 0 ≤ phiP r c lam v ∧ phiP r c lam v ≤ upperSlope r E := by
  have hv' : 0 < 1-v := by linarith [hv.2,hE.2]
  have he' : 0 < 1-E := by linarith [hE.2]
  rw [phiP,ite_eq_right (show ¬v < (1-c)/2 by linarith [hv.1]),upperSlope]
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (by linarith [hv.1])) hv'.le
  · rw [div_le_div_iff₀ hv' he']
    linarith only [mul_le_mul_of_nonneg_left hv.2 (Nat.cast_nonneg (α := ℝ) r)]

lemma strip_right :
    0 ≤ topZ r E - upperSlope r E * log (2*v) + phi r c lam v ∧
    topZ r E - upperSlope r E * log (2*v) + phi r c lam v ≤
      (1-v)*(upperSlope r E - phiP r c lam v) := by
  have h0 : 0 < v := by linarith [hv.1]
  have h1 : 0 < 1-v := by linarith [hv.2,hE.2]
  have h2 : 0 < E := by linarith [hE.1]
  have h3 : 0 < 1-E := by linarith [hE.2]
  have hu := phiP_right r hc lam hE hv
  have h4 := hu.1.trans hu.2
  have h5 : 0 ≤ (r:ℝ)+upperSlope r E := by positivity
  rw [phi,ite_eq_right (show ¬v < (1-c)/2 by linarith [hv.1]),neg_mul,← sub_eq_add_neg,
    topZ_gap r hE hv]
  constructor
  · have ha := add_le_add (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h0 h2)) h5)
      (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h1 h3)) (Nat.cast_nonneg (α := ℝ) r))
    rw [tangent_cancel r hE v,log_div h0.ne' h2.ne',log_div h1.ne' h3.ne'] at ha
    rw [log_div h2.ne' h0.ne',log_div h3.ne' h1.ne']
    linarith only [ha]
  · have ha := add_le_add (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h2 h0)) h5)
      (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h3 h1)) (Nat.cast_nonneg (α := ℝ) r))
    refine ha.trans ?_
    calc
      _ = (E/v-1)*(upperSlope r E - phiP r c lam v) := by
        rw [phiP,ite_eq_right (show ¬v < (1-c)/2 by linarith [hv.1])]
        field_simp
        ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hu.2)
        rw [sub_le_iff_le_add,div_le_iff₀ h0]
        nlinarith [mul_nonneg (sub_nonneg.mpr hv.1) h1.le,hE.2]

end TwoColours
