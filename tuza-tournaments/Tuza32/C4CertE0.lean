module

public import Tuza32.C4CertDefs
public import Tuza32.CertR04E0Fixed
public import Tuza32.CertR04E0Stable

@[expose] public section

/-!
# Tuza 32, `n ≡ 4 (mod 12)`, `a` even: every masked margin expression is positive

Generated coefficient certificates. `link_*`: the expression equals the CertR04 ratio (`margin_link`: one kernel-checked coefficient identity, MarginLink.lean).
`cert_*`: the CertR04 regions for `t ≥ 3` (stable `7 ≤ κ ≤ (29 + 6t)/4`; fixed `κ = 4, 5, 6`).
-/

open Finset Tuza32.Cert

noncomputable section

namespace Tuza32.Margin.R4

theorem link_e0_stable_m00 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m00_den t k ≠ 0) :
    base t k false - (0 + 0 + 0 + 0) = poly CertR04E0Stable.e0_stable_m00_num t k / poly CertR04E0Stable.e0_stable_m00_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k false false false false CertR04E0Stable.e0_stable_m00_num CertR04E0Stable.e0_stable_m00_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m00 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m00_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m00_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m00_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m00_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m00_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m00_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m00 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false false false false false := by
  show 0 < base t k false - (0 + 0 + 0 + 0)
  have hc := cert_e0_stable_m00 t k ht hk0 hk1
  rw [link_e0_stable_m00 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m01 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m01_den t k ≠ 0) :
    base t k false - (term (WWs t k false) t k false 0 + 0 + 0 + 0) = poly CertR04E0Stable.e0_stable_m01_num t k / poly CertR04E0Stable.e0_stable_m01_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k true false false false CertR04E0Stable.e0_stable_m01_num CertR04E0Stable.e0_stable_m01_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m01 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m01_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m01_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m01_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m01_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m01_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m01_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m01 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false true false false false := by
  show 0 < base t k false - (term (WWs t k false) t k false 0 + 0 + 0 + 0)
  have hc := cert_e0_stable_m01 t k ht hk0 hk1
  rw [link_e0_stable_m01 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m02 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m02_den t k ≠ 0) :
    base t k false - (0 + term (WWs t k false) t k false 1 + 0 + 0) = poly CertR04E0Stable.e0_stable_m02_num t k / poly CertR04E0Stable.e0_stable_m02_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k false true false false CertR04E0Stable.e0_stable_m02_num CertR04E0Stable.e0_stable_m02_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m02 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m02_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m02_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m02_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m02_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m02_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m02_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m02 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false false true false false := by
  show 0 < base t k false - (0 + term (WWs t k false) t k false 1 + 0 + 0)
  have hc := cert_e0_stable_m02 t k ht hk0 hk1
  rw [link_e0_stable_m02 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m04 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m04_den t k ≠ 0) :
    base t k false - (0 + 0 + term (WWs t k false) t k false 2 + 0) = poly CertR04E0Stable.e0_stable_m04_num t k / poly CertR04E0Stable.e0_stable_m04_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k false false true false CertR04E0Stable.e0_stable_m04_num CertR04E0Stable.e0_stable_m04_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m04 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m04_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m04_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m04_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m04_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m04_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m04_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m04 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false false false true false := by
  show 0 < base t k false - (0 + 0 + term (WWs t k false) t k false 2 + 0)
  have hc := cert_e0_stable_m04 t k ht hk0 hk1
  rw [link_e0_stable_m04 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m08 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m08_den t k ≠ 0) :
    base t k false - (0 + 0 + 0 + term (WWs t k false) t k false 3) = poly CertR04E0Stable.e0_stable_m08_num t k / poly CertR04E0Stable.e0_stable_m08_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k false false false true CertR04E0Stable.e0_stable_m08_num CertR04E0Stable.e0_stable_m08_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m08 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m08_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m08_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m08_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m08_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m08_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m08_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m08 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false false false false true := by
  show 0 < base t k false - (0 + 0 + 0 + term (WWs t k false) t k false 3)
  have hc := cert_e0_stable_m08 t k ht hk0 hk1
  rw [link_e0_stable_m08 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m03 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m03_den t k ≠ 0) :
    base t k false - (term (WWs t k false) t k false 0 + term (WWs t k false) t k false 1 + 0 + 0) = poly CertR04E0Stable.e0_stable_m03_num t k / poly CertR04E0Stable.e0_stable_m03_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k true true false false CertR04E0Stable.e0_stable_m03_num CertR04E0Stable.e0_stable_m03_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m03 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m03_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m03_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m03_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m03_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m03_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m03_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m03 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false true true false false := by
  show 0 < base t k false - (term (WWs t k false) t k false 0 + term (WWs t k false) t k false 1 + 0 + 0)
  have hc := cert_e0_stable_m03 t k ht hk0 hk1
  rw [link_e0_stable_m03 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m05 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m05_den t k ≠ 0) :
    base t k false - (term (WWs t k false) t k false 0 + 0 + term (WWs t k false) t k false 2 + 0) = poly CertR04E0Stable.e0_stable_m05_num t k / poly CertR04E0Stable.e0_stable_m05_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k true false true false CertR04E0Stable.e0_stable_m05_num CertR04E0Stable.e0_stable_m05_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m05 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m05_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m05_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m05_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m05_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m05_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m05_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m05 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false true false true false := by
  show 0 < base t k false - (term (WWs t k false) t k false 0 + 0 + term (WWs t k false) t k false 2 + 0)
  have hc := cert_e0_stable_m05 t k ht hk0 hk1
  rw [link_e0_stable_m05 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m09 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m09_den t k ≠ 0) :
    base t k false - (term (WWs t k false) t k false 0 + 0 + 0 + term (WWs t k false) t k false 3) = poly CertR04E0Stable.e0_stable_m09_num t k / poly CertR04E0Stable.e0_stable_m09_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k true false false true CertR04E0Stable.e0_stable_m09_num CertR04E0Stable.e0_stable_m09_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m09 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m09_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m09_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m09_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m09_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m09_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m09_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m09 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false true false false true := by
  show 0 < base t k false - (term (WWs t k false) t k false 0 + 0 + 0 + term (WWs t k false) t k false 3)
  have hc := cert_e0_stable_m09 t k ht hk0 hk1
  rw [link_e0_stable_m09 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m06 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m06_den t k ≠ 0) :
    base t k false - (0 + term (WWs t k false) t k false 1 + term (WWs t k false) t k false 2 + 0) = poly CertR04E0Stable.e0_stable_m06_num t k / poly CertR04E0Stable.e0_stable_m06_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k false true true false CertR04E0Stable.e0_stable_m06_num CertR04E0Stable.e0_stable_m06_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m06 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m06_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m06_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m06_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m06_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m06_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m06_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m06 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false false true true false := by
  show 0 < base t k false - (0 + term (WWs t k false) t k false 1 + term (WWs t k false) t k false 2 + 0)
  have hc := cert_e0_stable_m06 t k ht hk0 hk1
  rw [link_e0_stable_m06 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m10 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m10_den t k ≠ 0) :
    base t k false - (0 + term (WWs t k false) t k false 1 + 0 + term (WWs t k false) t k false 3) = poly CertR04E0Stable.e0_stable_m10_num t k / poly CertR04E0Stable.e0_stable_m10_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k false true false true CertR04E0Stable.e0_stable_m10_num CertR04E0Stable.e0_stable_m10_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m10 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m10_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m10_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m10_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m10_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m10_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m10_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m10 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false false true false true := by
  show 0 < base t k false - (0 + term (WWs t k false) t k false 1 + 0 + term (WWs t k false) t k false 3)
  have hc := cert_e0_stable_m10 t k ht hk0 hk1
  rw [link_e0_stable_m10 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m12 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m12_den t k ≠ 0) :
    base t k false - (0 + 0 + term (WWs t k false) t k false 2 + term (WWs t k false) t k false 3) = poly CertR04E0Stable.e0_stable_m12_num t k / poly CertR04E0Stable.e0_stable_m12_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k false false true true CertR04E0Stable.e0_stable_m12_num CertR04E0Stable.e0_stable_m12_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m12 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m12_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m12_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m12_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m12_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m12_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m12_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m12 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false false false true true := by
  show 0 < base t k false - (0 + 0 + term (WWs t k false) t k false 2 + term (WWs t k false) t k false 3)
  have hc := cert_e0_stable_m12 t k ht hk0 hk1
  rw [link_e0_stable_m12 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m07 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m07_den t k ≠ 0) :
    base t k false - (term (WWs t k false) t k false 0 + term (WWs t k false) t k false 1 + term (WWs t k false) t k false 2 + 0) = poly CertR04E0Stable.e0_stable_m07_num t k / poly CertR04E0Stable.e0_stable_m07_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k true true true false CertR04E0Stable.e0_stable_m07_num CertR04E0Stable.e0_stable_m07_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m07 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m07_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m07_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m07_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m07_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m07_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m07_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m07 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false true true true false := by
  show 0 < base t k false - (term (WWs t k false) t k false 0 + term (WWs t k false) t k false 1 + term (WWs t k false) t k false 2 + 0)
  have hc := cert_e0_stable_m07 t k ht hk0 hk1
  rw [link_e0_stable_m07 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m11 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m11_den t k ≠ 0) :
    base t k false - (term (WWs t k false) t k false 0 + term (WWs t k false) t k false 1 + 0 + term (WWs t k false) t k false 3) = poly CertR04E0Stable.e0_stable_m11_num t k / poly CertR04E0Stable.e0_stable_m11_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k true true false true CertR04E0Stable.e0_stable_m11_num CertR04E0Stable.e0_stable_m11_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m11 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m11_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m11_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m11_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m11_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m11_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m11_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m11 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false true true false true := by
  show 0 < base t k false - (term (WWs t k false) t k false 0 + term (WWs t k false) t k false 1 + 0 + term (WWs t k false) t k false 3)
  have hc := cert_e0_stable_m11 t k ht hk0 hk1
  rw [link_e0_stable_m11 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m13 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m13_den t k ≠ 0) :
    base t k false - (term (WWs t k false) t k false 0 + 0 + term (WWs t k false) t k false 2 + term (WWs t k false) t k false 3) = poly CertR04E0Stable.e0_stable_m13_num t k / poly CertR04E0Stable.e0_stable_m13_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k true false true true CertR04E0Stable.e0_stable_m13_num CertR04E0Stable.e0_stable_m13_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m13 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m13_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m13_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m13_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m13_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m13_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m13_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m13 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false true false true true := by
  show 0 < base t k false - (term (WWs t k false) t k false 0 + 0 + term (WWs t k false) t k false 2 + term (WWs t k false) t k false 3)
  have hc := cert_e0_stable_m13 t k ht hk0 hk1
  rw [link_e0_stable_m13 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m14 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m14_den t k ≠ 0) :
    base t k false - (0 + term (WWs t k false) t k false 1 + term (WWs t k false) t k false 2 + term (WWs t k false) t k false 3) = poly CertR04E0Stable.e0_stable_m14_num t k / poly CertR04E0Stable.e0_stable_m14_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k false true true true CertR04E0Stable.e0_stable_m14_num CertR04E0Stable.e0_stable_m14_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m14 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m14_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m14_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m14_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m14_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m14_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m14_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m14 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false false true true true := by
  show 0 < base t k false - (0 + term (WWs t k false) t k false 1 + term (WWs t k false) t k false 2 + term (WWs t k false) t k false 3)
  have hc := cert_e0_stable_m14 t k ht hk0 hk1
  rw [link_e0_stable_m14 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m15 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t)
    (hden : poly CertR04E0Stable.e0_stable_m15_den t k ≠ 0) :
    base t k false - (term (WWs t k false) t k false 0 + term (WWs t k false) t k false 1 + term (WWs t k false) t k false 2 + term (WWs t k false) t k false 3) = poly CertR04E0Stable.e0_stable_m15_num t k / poly CertR04E0Stable.e0_stable_m15_den t k := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - k : ℚ) ≠ 0 := by linarith
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact link0 t k true true true true CertR04E0Stable.e0_stable_m15_num CertR04E0Stable.e0_stable_m15_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m15 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < poly CertR04E0Stable.e0_stable_m15_num t k ∧ 0 < poly CertR04E0Stable.e0_stable_m15_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m15_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m15_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 11 with h5 | h5
    · exact CertR04E0Stable.e0_stable_m15_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR04E0Stable.e0_stable_m15_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith) (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m15 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) :
    0 < exprB (WWs t k false) t k false true true true true := by
  show 0 < base t k false - (term (WWs t k false) t k false 0 + term (WWs t k false) t k false 1 + term (WWs t k false) t k false 2 + term (WWs t k false) t k false 3)
  have hc := cert_e0_stable_m15 t k ht hk0 hk1
  rw [link_e0_stable_m15 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_stable_false (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (hk1 : 4 * k ≤ 29 + 6 * t) (b₀ b₁ b₂ b₃ : Bool) :
    0 < exprB (WWs t k false) t k false b₀ b₁ b₂ b₃ := by
  match b₀, b₁, b₂, b₃ with
  | false, false, false, false => exact pos_e0_stable_m00 t k ht hk0 hk1
  | true, false, false, false => exact pos_e0_stable_m01 t k ht hk0 hk1
  | false, true, false, false => exact pos_e0_stable_m02 t k ht hk0 hk1
  | true, true, false, false => exact pos_e0_stable_m03 t k ht hk0 hk1
  | false, false, true, false => exact pos_e0_stable_m04 t k ht hk0 hk1
  | true, false, true, false => exact pos_e0_stable_m05 t k ht hk0 hk1
  | false, true, true, false => exact pos_e0_stable_m06 t k ht hk0 hk1
  | true, true, true, false => exact pos_e0_stable_m07 t k ht hk0 hk1
  | false, false, false, true => exact pos_e0_stable_m08 t k ht hk0 hk1
  | true, false, false, true => exact pos_e0_stable_m09 t k ht hk0 hk1
  | false, true, false, true => exact pos_e0_stable_m10 t k ht hk0 hk1
  | true, true, false, true => exact pos_e0_stable_m11 t k ht hk0 hk1
  | false, false, true, true => exact pos_e0_stable_m12 t k ht hk0 hk1
  | true, false, true, true => exact pos_e0_stable_m13 t k ht hk0 hk1
  | false, true, true, true => exact pos_e0_stable_m14 t k ht hk0 hk1
  | true, true, true, true => exact pos_e0_stable_m15 t k ht hk0 hk1

theorem link_e0_k4_m00 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m00_den t ≠ 0) :
    base t 4 false - (0 + 0 + 0 + 0) = uni CertR04E0Fixed.e0_k4_m00_num t / uni CertR04E0Fixed.e0_k4_m00_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t false false false false CertR04E0Fixed.e0_k4_m00_num CertR04E0Fixed.e0_k4_m00_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m00 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m00_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m00_den t := CertR04E0Fixed.e0_k4_m00_ray t ht

theorem pos_e0_k4_m00 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false false false false false := by
  show 0 < base t 4 false - (0 + 0 + 0 + 0)
  have hc := cert_e0_k4_m00 t ht
  rw [link_e0_k4_m00 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m01 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m01_den t ≠ 0) :
    base t 4 false - (term (WW4 t false) t 4 false 0 + 0 + 0 + 0) = uni CertR04E0Fixed.e0_k4_m01_num t / uni CertR04E0Fixed.e0_k4_m01_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t true false false false CertR04E0Fixed.e0_k4_m01_num CertR04E0Fixed.e0_k4_m01_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m01 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m01_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m01_den t := CertR04E0Fixed.e0_k4_m01_ray t ht

theorem pos_e0_k4_m01 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false true false false false := by
  show 0 < base t 4 false - (term (WW4 t false) t 4 false 0 + 0 + 0 + 0)
  have hc := cert_e0_k4_m01 t ht
  rw [link_e0_k4_m01 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m02 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m02_den t ≠ 0) :
    base t 4 false - (0 + term (WW4 t false) t 4 false 1 + 0 + 0) = uni CertR04E0Fixed.e0_k4_m02_num t / uni CertR04E0Fixed.e0_k4_m02_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t false true false false CertR04E0Fixed.e0_k4_m02_num CertR04E0Fixed.e0_k4_m02_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m02 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m02_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m02_den t := CertR04E0Fixed.e0_k4_m02_ray t ht

theorem pos_e0_k4_m02 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false false true false false := by
  show 0 < base t 4 false - (0 + term (WW4 t false) t 4 false 1 + 0 + 0)
  have hc := cert_e0_k4_m02 t ht
  rw [link_e0_k4_m02 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m04 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m04_den t ≠ 0) :
    base t 4 false - (0 + 0 + term (WW4 t false) t 4 false 2 + 0) = uni CertR04E0Fixed.e0_k4_m04_num t / uni CertR04E0Fixed.e0_k4_m04_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t false false true false CertR04E0Fixed.e0_k4_m04_num CertR04E0Fixed.e0_k4_m04_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m04 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m04_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m04_den t := CertR04E0Fixed.e0_k4_m04_ray t ht

theorem pos_e0_k4_m04 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false false false true false := by
  show 0 < base t 4 false - (0 + 0 + term (WW4 t false) t 4 false 2 + 0)
  have hc := cert_e0_k4_m04 t ht
  rw [link_e0_k4_m04 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m08 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m08_den t ≠ 0) :
    base t 4 false - (0 + 0 + 0 + term (WW4 t false) t 4 false 3) = uni CertR04E0Fixed.e0_k4_m08_num t / uni CertR04E0Fixed.e0_k4_m08_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t false false false true CertR04E0Fixed.e0_k4_m08_num CertR04E0Fixed.e0_k4_m08_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m08 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m08_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m08_den t := CertR04E0Fixed.e0_k4_m08_ray t ht

theorem pos_e0_k4_m08 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false false false false true := by
  show 0 < base t 4 false - (0 + 0 + 0 + term (WW4 t false) t 4 false 3)
  have hc := cert_e0_k4_m08 t ht
  rw [link_e0_k4_m08 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m03 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m03_den t ≠ 0) :
    base t 4 false - (term (WW4 t false) t 4 false 0 + term (WW4 t false) t 4 false 1 + 0 + 0) = uni CertR04E0Fixed.e0_k4_m03_num t / uni CertR04E0Fixed.e0_k4_m03_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t true true false false CertR04E0Fixed.e0_k4_m03_num CertR04E0Fixed.e0_k4_m03_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m03 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m03_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m03_den t := CertR04E0Fixed.e0_k4_m03_ray t ht

theorem pos_e0_k4_m03 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false true true false false := by
  show 0 < base t 4 false - (term (WW4 t false) t 4 false 0 + term (WW4 t false) t 4 false 1 + 0 + 0)
  have hc := cert_e0_k4_m03 t ht
  rw [link_e0_k4_m03 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m05 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m05_den t ≠ 0) :
    base t 4 false - (term (WW4 t false) t 4 false 0 + 0 + term (WW4 t false) t 4 false 2 + 0) = uni CertR04E0Fixed.e0_k4_m05_num t / uni CertR04E0Fixed.e0_k4_m05_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t true false true false CertR04E0Fixed.e0_k4_m05_num CertR04E0Fixed.e0_k4_m05_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m05 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m05_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m05_den t := CertR04E0Fixed.e0_k4_m05_ray t ht

theorem pos_e0_k4_m05 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false true false true false := by
  show 0 < base t 4 false - (term (WW4 t false) t 4 false 0 + 0 + term (WW4 t false) t 4 false 2 + 0)
  have hc := cert_e0_k4_m05 t ht
  rw [link_e0_k4_m05 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m09 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m09_den t ≠ 0) :
    base t 4 false - (term (WW4 t false) t 4 false 0 + 0 + 0 + term (WW4 t false) t 4 false 3) = uni CertR04E0Fixed.e0_k4_m09_num t / uni CertR04E0Fixed.e0_k4_m09_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t true false false true CertR04E0Fixed.e0_k4_m09_num CertR04E0Fixed.e0_k4_m09_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m09 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m09_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m09_den t := CertR04E0Fixed.e0_k4_m09_ray t ht

theorem pos_e0_k4_m09 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false true false false true := by
  show 0 < base t 4 false - (term (WW4 t false) t 4 false 0 + 0 + 0 + term (WW4 t false) t 4 false 3)
  have hc := cert_e0_k4_m09 t ht
  rw [link_e0_k4_m09 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m06 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m06_den t ≠ 0) :
    base t 4 false - (0 + term (WW4 t false) t 4 false 1 + term (WW4 t false) t 4 false 2 + 0) = uni CertR04E0Fixed.e0_k4_m06_num t / uni CertR04E0Fixed.e0_k4_m06_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t false true true false CertR04E0Fixed.e0_k4_m06_num CertR04E0Fixed.e0_k4_m06_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m06 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m06_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m06_den t := CertR04E0Fixed.e0_k4_m06_ray t ht

theorem pos_e0_k4_m06 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false false true true false := by
  show 0 < base t 4 false - (0 + term (WW4 t false) t 4 false 1 + term (WW4 t false) t 4 false 2 + 0)
  have hc := cert_e0_k4_m06 t ht
  rw [link_e0_k4_m06 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m10 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m10_den t ≠ 0) :
    base t 4 false - (0 + term (WW4 t false) t 4 false 1 + 0 + term (WW4 t false) t 4 false 3) = uni CertR04E0Fixed.e0_k4_m10_num t / uni CertR04E0Fixed.e0_k4_m10_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t false true false true CertR04E0Fixed.e0_k4_m10_num CertR04E0Fixed.e0_k4_m10_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m10 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m10_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m10_den t := CertR04E0Fixed.e0_k4_m10_ray t ht

theorem pos_e0_k4_m10 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false false true false true := by
  show 0 < base t 4 false - (0 + term (WW4 t false) t 4 false 1 + 0 + term (WW4 t false) t 4 false 3)
  have hc := cert_e0_k4_m10 t ht
  rw [link_e0_k4_m10 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m12 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m12_den t ≠ 0) :
    base t 4 false - (0 + 0 + term (WW4 t false) t 4 false 2 + term (WW4 t false) t 4 false 3) = uni CertR04E0Fixed.e0_k4_m12_num t / uni CertR04E0Fixed.e0_k4_m12_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t false false true true CertR04E0Fixed.e0_k4_m12_num CertR04E0Fixed.e0_k4_m12_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m12 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m12_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m12_den t := CertR04E0Fixed.e0_k4_m12_ray t ht

theorem pos_e0_k4_m12 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false false false true true := by
  show 0 < base t 4 false - (0 + 0 + term (WW4 t false) t 4 false 2 + term (WW4 t false) t 4 false 3)
  have hc := cert_e0_k4_m12 t ht
  rw [link_e0_k4_m12 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m07 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m07_den t ≠ 0) :
    base t 4 false - (term (WW4 t false) t 4 false 0 + term (WW4 t false) t 4 false 1 + term (WW4 t false) t 4 false 2 + 0) = uni CertR04E0Fixed.e0_k4_m07_num t / uni CertR04E0Fixed.e0_k4_m07_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t true true true false CertR04E0Fixed.e0_k4_m07_num CertR04E0Fixed.e0_k4_m07_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m07 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m07_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m07_den t := CertR04E0Fixed.e0_k4_m07_ray t ht

theorem pos_e0_k4_m07 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false true true true false := by
  show 0 < base t 4 false - (term (WW4 t false) t 4 false 0 + term (WW4 t false) t 4 false 1 + term (WW4 t false) t 4 false 2 + 0)
  have hc := cert_e0_k4_m07 t ht
  rw [link_e0_k4_m07 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m11 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m11_den t ≠ 0) :
    base t 4 false - (term (WW4 t false) t 4 false 0 + term (WW4 t false) t 4 false 1 + 0 + term (WW4 t false) t 4 false 3) = uni CertR04E0Fixed.e0_k4_m11_num t / uni CertR04E0Fixed.e0_k4_m11_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t true true false true CertR04E0Fixed.e0_k4_m11_num CertR04E0Fixed.e0_k4_m11_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m11 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m11_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m11_den t := CertR04E0Fixed.e0_k4_m11_ray t ht

theorem pos_e0_k4_m11 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false true true false true := by
  show 0 < base t 4 false - (term (WW4 t false) t 4 false 0 + term (WW4 t false) t 4 false 1 + 0 + term (WW4 t false) t 4 false 3)
  have hc := cert_e0_k4_m11 t ht
  rw [link_e0_k4_m11 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m13 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m13_den t ≠ 0) :
    base t 4 false - (term (WW4 t false) t 4 false 0 + 0 + term (WW4 t false) t 4 false 2 + term (WW4 t false) t 4 false 3) = uni CertR04E0Fixed.e0_k4_m13_num t / uni CertR04E0Fixed.e0_k4_m13_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t true false true true CertR04E0Fixed.e0_k4_m13_num CertR04E0Fixed.e0_k4_m13_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m13 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m13_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m13_den t := CertR04E0Fixed.e0_k4_m13_ray t ht

theorem pos_e0_k4_m13 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false true false true true := by
  show 0 < base t 4 false - (term (WW4 t false) t 4 false 0 + 0 + term (WW4 t false) t 4 false 2 + term (WW4 t false) t 4 false 3)
  have hc := cert_e0_k4_m13 t ht
  rw [link_e0_k4_m13 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m14 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m14_den t ≠ 0) :
    base t 4 false - (0 + term (WW4 t false) t 4 false 1 + term (WW4 t false) t 4 false 2 + term (WW4 t false) t 4 false 3) = uni CertR04E0Fixed.e0_k4_m14_num t / uni CertR04E0Fixed.e0_k4_m14_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t false true true true CertR04E0Fixed.e0_k4_m14_num CertR04E0Fixed.e0_k4_m14_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m14 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m14_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m14_den t := CertR04E0Fixed.e0_k4_m14_ray t ht

theorem pos_e0_k4_m14 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false false true true true := by
  show 0 < base t 4 false - (0 + term (WW4 t false) t 4 false 1 + term (WW4 t false) t 4 false 2 + term (WW4 t false) t 4 false 3)
  have hc := cert_e0_k4_m14 t ht
  rw [link_e0_k4_m14 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k4_m15 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k4_m15_den t ≠ 0) :
    base t 4 false - (term (WW4 t false) t 4 false 0 + term (WW4 t false) t 4 false 1 + term (WW4 t false) t 4 false 2 + term (WW4 t false) t 4 false 3) = uni CertR04E0Fixed.e0_k4_m15_num t / uni CertR04E0Fixed.e0_k4_m15_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 4 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 4 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 4 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 4 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK40 t true true true true CertR04E0Fixed.e0_k4_m15_num CertR04E0Fixed.e0_k4_m15_den hN ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k4_m15 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k4_m15_num t ∧ 0 < uni CertR04E0Fixed.e0_k4_m15_den t := CertR04E0Fixed.e0_k4_m15_ray t ht

theorem pos_e0_k4_m15 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WW4 t false) t 4 false true true true true := by
  show 0 < base t 4 false - (term (WW4 t false) t 4 false 0 + term (WW4 t false) t 4 false 1 + term (WW4 t false) t 4 false 2 + term (WW4 t false) t 4 false 3)
  have hc := cert_e0_k4_m15 t ht
  rw [link_e0_k4_m15 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_k4_false (t : ℚ) (ht : 3 ≤ t) (b₀ b₁ b₂ b₃ : Bool) :
    0 < exprB (WW4 t false) t 4 false b₀ b₁ b₂ b₃ := by
  match b₀, b₁, b₂, b₃ with
  | false, false, false, false => exact pos_e0_k4_m00 t ht
  | true, false, false, false => exact pos_e0_k4_m01 t ht
  | false, true, false, false => exact pos_e0_k4_m02 t ht
  | true, true, false, false => exact pos_e0_k4_m03 t ht
  | false, false, true, false => exact pos_e0_k4_m04 t ht
  | true, false, true, false => exact pos_e0_k4_m05 t ht
  | false, true, true, false => exact pos_e0_k4_m06 t ht
  | true, true, true, false => exact pos_e0_k4_m07 t ht
  | false, false, false, true => exact pos_e0_k4_m08 t ht
  | true, false, false, true => exact pos_e0_k4_m09 t ht
  | false, true, false, true => exact pos_e0_k4_m10 t ht
  | true, true, false, true => exact pos_e0_k4_m11 t ht
  | false, false, true, true => exact pos_e0_k4_m12 t ht
  | true, false, true, true => exact pos_e0_k4_m13 t ht
  | false, true, true, true => exact pos_e0_k4_m14 t ht
  | true, true, true, true => exact pos_e0_k4_m15 t ht

theorem link_e0_k5_m00 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m00_den t ≠ 0) :
    base t 5 false - (0 + 0 + 0 + 0) = uni CertR04E0Fixed.e0_k5_m00_num t / uni CertR04E0Fixed.e0_k5_m00_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t false false false false CertR04E0Fixed.e0_k5_m00_num CertR04E0Fixed.e0_k5_m00_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m00 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m00_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m00_den t := CertR04E0Fixed.e0_k5_m00_ray t ht

theorem pos_e0_k5_m00 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false false false false false := by
  show 0 < base t 5 false - (0 + 0 + 0 + 0)
  have hc := cert_e0_k5_m00 t ht
  rw [link_e0_k5_m00 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m01 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m01_den t ≠ 0) :
    base t 5 false - (term (WWs t 5 false) t 5 false 0 + 0 + 0 + 0) = uni CertR04E0Fixed.e0_k5_m01_num t / uni CertR04E0Fixed.e0_k5_m01_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t true false false false CertR04E0Fixed.e0_k5_m01_num CertR04E0Fixed.e0_k5_m01_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m01 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m01_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m01_den t := CertR04E0Fixed.e0_k5_m01_ray t ht

theorem pos_e0_k5_m01 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false true false false false := by
  show 0 < base t 5 false - (term (WWs t 5 false) t 5 false 0 + 0 + 0 + 0)
  have hc := cert_e0_k5_m01 t ht
  rw [link_e0_k5_m01 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m02 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m02_den t ≠ 0) :
    base t 5 false - (0 + term (WWs t 5 false) t 5 false 1 + 0 + 0) = uni CertR04E0Fixed.e0_k5_m02_num t / uni CertR04E0Fixed.e0_k5_m02_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t false true false false CertR04E0Fixed.e0_k5_m02_num CertR04E0Fixed.e0_k5_m02_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m02 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m02_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m02_den t := CertR04E0Fixed.e0_k5_m02_ray t ht

theorem pos_e0_k5_m02 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false false true false false := by
  show 0 < base t 5 false - (0 + term (WWs t 5 false) t 5 false 1 + 0 + 0)
  have hc := cert_e0_k5_m02 t ht
  rw [link_e0_k5_m02 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m04 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m04_den t ≠ 0) :
    base t 5 false - (0 + 0 + term (WWs t 5 false) t 5 false 2 + 0) = uni CertR04E0Fixed.e0_k5_m04_num t / uni CertR04E0Fixed.e0_k5_m04_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t false false true false CertR04E0Fixed.e0_k5_m04_num CertR04E0Fixed.e0_k5_m04_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m04 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m04_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m04_den t := CertR04E0Fixed.e0_k5_m04_ray t ht

theorem pos_e0_k5_m04 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false false false true false := by
  show 0 < base t 5 false - (0 + 0 + term (WWs t 5 false) t 5 false 2 + 0)
  have hc := cert_e0_k5_m04 t ht
  rw [link_e0_k5_m04 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m08 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m08_den t ≠ 0) :
    base t 5 false - (0 + 0 + 0 + term (WWs t 5 false) t 5 false 3) = uni CertR04E0Fixed.e0_k5_m08_num t / uni CertR04E0Fixed.e0_k5_m08_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t false false false true CertR04E0Fixed.e0_k5_m08_num CertR04E0Fixed.e0_k5_m08_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m08 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m08_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m08_den t := CertR04E0Fixed.e0_k5_m08_ray t ht

theorem pos_e0_k5_m08 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false false false false true := by
  show 0 < base t 5 false - (0 + 0 + 0 + term (WWs t 5 false) t 5 false 3)
  have hc := cert_e0_k5_m08 t ht
  rw [link_e0_k5_m08 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m03 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m03_den t ≠ 0) :
    base t 5 false - (term (WWs t 5 false) t 5 false 0 + term (WWs t 5 false) t 5 false 1 + 0 + 0) = uni CertR04E0Fixed.e0_k5_m03_num t / uni CertR04E0Fixed.e0_k5_m03_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t true true false false CertR04E0Fixed.e0_k5_m03_num CertR04E0Fixed.e0_k5_m03_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m03 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m03_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m03_den t := CertR04E0Fixed.e0_k5_m03_ray t ht

theorem pos_e0_k5_m03 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false true true false false := by
  show 0 < base t 5 false - (term (WWs t 5 false) t 5 false 0 + term (WWs t 5 false) t 5 false 1 + 0 + 0)
  have hc := cert_e0_k5_m03 t ht
  rw [link_e0_k5_m03 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m05 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m05_den t ≠ 0) :
    base t 5 false - (term (WWs t 5 false) t 5 false 0 + 0 + term (WWs t 5 false) t 5 false 2 + 0) = uni CertR04E0Fixed.e0_k5_m05_num t / uni CertR04E0Fixed.e0_k5_m05_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t true false true false CertR04E0Fixed.e0_k5_m05_num CertR04E0Fixed.e0_k5_m05_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m05 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m05_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m05_den t := CertR04E0Fixed.e0_k5_m05_ray t ht

theorem pos_e0_k5_m05 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false true false true false := by
  show 0 < base t 5 false - (term (WWs t 5 false) t 5 false 0 + 0 + term (WWs t 5 false) t 5 false 2 + 0)
  have hc := cert_e0_k5_m05 t ht
  rw [link_e0_k5_m05 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m09 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m09_den t ≠ 0) :
    base t 5 false - (term (WWs t 5 false) t 5 false 0 + 0 + 0 + term (WWs t 5 false) t 5 false 3) = uni CertR04E0Fixed.e0_k5_m09_num t / uni CertR04E0Fixed.e0_k5_m09_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t true false false true CertR04E0Fixed.e0_k5_m09_num CertR04E0Fixed.e0_k5_m09_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m09 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m09_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m09_den t := CertR04E0Fixed.e0_k5_m09_ray t ht

theorem pos_e0_k5_m09 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false true false false true := by
  show 0 < base t 5 false - (term (WWs t 5 false) t 5 false 0 + 0 + 0 + term (WWs t 5 false) t 5 false 3)
  have hc := cert_e0_k5_m09 t ht
  rw [link_e0_k5_m09 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m06 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m06_den t ≠ 0) :
    base t 5 false - (0 + term (WWs t 5 false) t 5 false 1 + term (WWs t 5 false) t 5 false 2 + 0) = uni CertR04E0Fixed.e0_k5_m06_num t / uni CertR04E0Fixed.e0_k5_m06_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t false true true false CertR04E0Fixed.e0_k5_m06_num CertR04E0Fixed.e0_k5_m06_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m06 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m06_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m06_den t := CertR04E0Fixed.e0_k5_m06_ray t ht

theorem pos_e0_k5_m06 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false false true true false := by
  show 0 < base t 5 false - (0 + term (WWs t 5 false) t 5 false 1 + term (WWs t 5 false) t 5 false 2 + 0)
  have hc := cert_e0_k5_m06 t ht
  rw [link_e0_k5_m06 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m10 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m10_den t ≠ 0) :
    base t 5 false - (0 + term (WWs t 5 false) t 5 false 1 + 0 + term (WWs t 5 false) t 5 false 3) = uni CertR04E0Fixed.e0_k5_m10_num t / uni CertR04E0Fixed.e0_k5_m10_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t false true false true CertR04E0Fixed.e0_k5_m10_num CertR04E0Fixed.e0_k5_m10_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m10 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m10_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m10_den t := CertR04E0Fixed.e0_k5_m10_ray t ht

theorem pos_e0_k5_m10 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false false true false true := by
  show 0 < base t 5 false - (0 + term (WWs t 5 false) t 5 false 1 + 0 + term (WWs t 5 false) t 5 false 3)
  have hc := cert_e0_k5_m10 t ht
  rw [link_e0_k5_m10 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m12 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m12_den t ≠ 0) :
    base t 5 false - (0 + 0 + term (WWs t 5 false) t 5 false 2 + term (WWs t 5 false) t 5 false 3) = uni CertR04E0Fixed.e0_k5_m12_num t / uni CertR04E0Fixed.e0_k5_m12_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t false false true true CertR04E0Fixed.e0_k5_m12_num CertR04E0Fixed.e0_k5_m12_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m12 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m12_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m12_den t := CertR04E0Fixed.e0_k5_m12_ray t ht

theorem pos_e0_k5_m12 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false false false true true := by
  show 0 < base t 5 false - (0 + 0 + term (WWs t 5 false) t 5 false 2 + term (WWs t 5 false) t 5 false 3)
  have hc := cert_e0_k5_m12 t ht
  rw [link_e0_k5_m12 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m07 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m07_den t ≠ 0) :
    base t 5 false - (term (WWs t 5 false) t 5 false 0 + term (WWs t 5 false) t 5 false 1 + term (WWs t 5 false) t 5 false 2 + 0) = uni CertR04E0Fixed.e0_k5_m07_num t / uni CertR04E0Fixed.e0_k5_m07_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t true true true false CertR04E0Fixed.e0_k5_m07_num CertR04E0Fixed.e0_k5_m07_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m07 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m07_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m07_den t := CertR04E0Fixed.e0_k5_m07_ray t ht

theorem pos_e0_k5_m07 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false true true true false := by
  show 0 < base t 5 false - (term (WWs t 5 false) t 5 false 0 + term (WWs t 5 false) t 5 false 1 + term (WWs t 5 false) t 5 false 2 + 0)
  have hc := cert_e0_k5_m07 t ht
  rw [link_e0_k5_m07 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m11 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m11_den t ≠ 0) :
    base t 5 false - (term (WWs t 5 false) t 5 false 0 + term (WWs t 5 false) t 5 false 1 + 0 + term (WWs t 5 false) t 5 false 3) = uni CertR04E0Fixed.e0_k5_m11_num t / uni CertR04E0Fixed.e0_k5_m11_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t true true false true CertR04E0Fixed.e0_k5_m11_num CertR04E0Fixed.e0_k5_m11_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m11 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m11_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m11_den t := CertR04E0Fixed.e0_k5_m11_ray t ht

theorem pos_e0_k5_m11 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false true true false true := by
  show 0 < base t 5 false - (term (WWs t 5 false) t 5 false 0 + term (WWs t 5 false) t 5 false 1 + 0 + term (WWs t 5 false) t 5 false 3)
  have hc := cert_e0_k5_m11 t ht
  rw [link_e0_k5_m11 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m13 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m13_den t ≠ 0) :
    base t 5 false - (term (WWs t 5 false) t 5 false 0 + 0 + term (WWs t 5 false) t 5 false 2 + term (WWs t 5 false) t 5 false 3) = uni CertR04E0Fixed.e0_k5_m13_num t / uni CertR04E0Fixed.e0_k5_m13_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t true false true true CertR04E0Fixed.e0_k5_m13_num CertR04E0Fixed.e0_k5_m13_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m13 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m13_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m13_den t := CertR04E0Fixed.e0_k5_m13_ray t ht

theorem pos_e0_k5_m13 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false true false true true := by
  show 0 < base t 5 false - (term (WWs t 5 false) t 5 false 0 + 0 + term (WWs t 5 false) t 5 false 2 + term (WWs t 5 false) t 5 false 3)
  have hc := cert_e0_k5_m13 t ht
  rw [link_e0_k5_m13 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m14 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m14_den t ≠ 0) :
    base t 5 false - (0 + term (WWs t 5 false) t 5 false 1 + term (WWs t 5 false) t 5 false 2 + term (WWs t 5 false) t 5 false 3) = uni CertR04E0Fixed.e0_k5_m14_num t / uni CertR04E0Fixed.e0_k5_m14_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t false true true true CertR04E0Fixed.e0_k5_m14_num CertR04E0Fixed.e0_k5_m14_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m14 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m14_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m14_den t := CertR04E0Fixed.e0_k5_m14_ray t ht

theorem pos_e0_k5_m14 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false false true true true := by
  show 0 < base t 5 false - (0 + term (WWs t 5 false) t 5 false 1 + term (WWs t 5 false) t 5 false 2 + term (WWs t 5 false) t 5 false 3)
  have hc := cert_e0_k5_m14 t ht
  rw [link_e0_k5_m14 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k5_m15 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k5_m15_den t ≠ 0) :
    base t 5 false - (term (WWs t 5 false) t 5 false 0 + term (WWs t 5 false) t 5 false 1 + term (WWs t 5 false) t 5 false 2 + term (WWs t 5 false) t 5 false 3) = uni CertR04E0Fixed.e0_k5_m15_num t / uni CertR04E0Fixed.e0_k5_m15_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 5 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 5 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 5 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 5 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 5 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK50 t true true true true CertR04E0Fixed.e0_k5_m15_num CertR04E0Fixed.e0_k5_m15_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k5_m15 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k5_m15_num t ∧ 0 < uni CertR04E0Fixed.e0_k5_m15_den t := CertR04E0Fixed.e0_k5_m15_ray t ht

theorem pos_e0_k5_m15 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 5 false) t 5 false true true true true := by
  show 0 < base t 5 false - (term (WWs t 5 false) t 5 false 0 + term (WWs t 5 false) t 5 false 1 + term (WWs t 5 false) t 5 false 2 + term (WWs t 5 false) t 5 false 3)
  have hc := cert_e0_k5_m15 t ht
  rw [link_e0_k5_m15 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_k5_false (t : ℚ) (ht : 3 ≤ t) (b₀ b₁ b₂ b₃ : Bool) :
    0 < exprB (WWs t 5 false) t 5 false b₀ b₁ b₂ b₃ := by
  match b₀, b₁, b₂, b₃ with
  | false, false, false, false => exact pos_e0_k5_m00 t ht
  | true, false, false, false => exact pos_e0_k5_m01 t ht
  | false, true, false, false => exact pos_e0_k5_m02 t ht
  | true, true, false, false => exact pos_e0_k5_m03 t ht
  | false, false, true, false => exact pos_e0_k5_m04 t ht
  | true, false, true, false => exact pos_e0_k5_m05 t ht
  | false, true, true, false => exact pos_e0_k5_m06 t ht
  | true, true, true, false => exact pos_e0_k5_m07 t ht
  | false, false, false, true => exact pos_e0_k5_m08 t ht
  | true, false, false, true => exact pos_e0_k5_m09 t ht
  | false, true, false, true => exact pos_e0_k5_m10 t ht
  | true, true, false, true => exact pos_e0_k5_m11 t ht
  | false, false, true, true => exact pos_e0_k5_m12 t ht
  | true, false, true, true => exact pos_e0_k5_m13 t ht
  | false, true, true, true => exact pos_e0_k5_m14 t ht
  | true, true, true, true => exact pos_e0_k5_m15 t ht

theorem link_e0_k6_m00 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m00_den t ≠ 0) :
    base t 6 false - (0 + 0 + 0 + 0) = uni CertR04E0Fixed.e0_k6_m00_num t / uni CertR04E0Fixed.e0_k6_m00_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t false false false false CertR04E0Fixed.e0_k6_m00_num CertR04E0Fixed.e0_k6_m00_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m00 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m00_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m00_den t := CertR04E0Fixed.e0_k6_m00_ray t ht

theorem pos_e0_k6_m00 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false false false false false := by
  show 0 < base t 6 false - (0 + 0 + 0 + 0)
  have hc := cert_e0_k6_m00 t ht
  rw [link_e0_k6_m00 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m01 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m01_den t ≠ 0) :
    base t 6 false - (term (WWs t 6 false) t 6 false 0 + 0 + 0 + 0) = uni CertR04E0Fixed.e0_k6_m01_num t / uni CertR04E0Fixed.e0_k6_m01_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t true false false false CertR04E0Fixed.e0_k6_m01_num CertR04E0Fixed.e0_k6_m01_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m01 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m01_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m01_den t := CertR04E0Fixed.e0_k6_m01_ray t ht

theorem pos_e0_k6_m01 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false true false false false := by
  show 0 < base t 6 false - (term (WWs t 6 false) t 6 false 0 + 0 + 0 + 0)
  have hc := cert_e0_k6_m01 t ht
  rw [link_e0_k6_m01 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m02 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m02_den t ≠ 0) :
    base t 6 false - (0 + term (WWs t 6 false) t 6 false 1 + 0 + 0) = uni CertR04E0Fixed.e0_k6_m02_num t / uni CertR04E0Fixed.e0_k6_m02_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t false true false false CertR04E0Fixed.e0_k6_m02_num CertR04E0Fixed.e0_k6_m02_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m02 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m02_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m02_den t := CertR04E0Fixed.e0_k6_m02_ray t ht

theorem pos_e0_k6_m02 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false false true false false := by
  show 0 < base t 6 false - (0 + term (WWs t 6 false) t 6 false 1 + 0 + 0)
  have hc := cert_e0_k6_m02 t ht
  rw [link_e0_k6_m02 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m04 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m04_den t ≠ 0) :
    base t 6 false - (0 + 0 + term (WWs t 6 false) t 6 false 2 + 0) = uni CertR04E0Fixed.e0_k6_m04_num t / uni CertR04E0Fixed.e0_k6_m04_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t false false true false CertR04E0Fixed.e0_k6_m04_num CertR04E0Fixed.e0_k6_m04_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m04 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m04_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m04_den t := CertR04E0Fixed.e0_k6_m04_ray t ht

theorem pos_e0_k6_m04 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false false false true false := by
  show 0 < base t 6 false - (0 + 0 + term (WWs t 6 false) t 6 false 2 + 0)
  have hc := cert_e0_k6_m04 t ht
  rw [link_e0_k6_m04 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m08 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m08_den t ≠ 0) :
    base t 6 false - (0 + 0 + 0 + term (WWs t 6 false) t 6 false 3) = uni CertR04E0Fixed.e0_k6_m08_num t / uni CertR04E0Fixed.e0_k6_m08_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t false false false true CertR04E0Fixed.e0_k6_m08_num CertR04E0Fixed.e0_k6_m08_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m08 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m08_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m08_den t := CertR04E0Fixed.e0_k6_m08_ray t ht

theorem pos_e0_k6_m08 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false false false false true := by
  show 0 < base t 6 false - (0 + 0 + 0 + term (WWs t 6 false) t 6 false 3)
  have hc := cert_e0_k6_m08 t ht
  rw [link_e0_k6_m08 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m03 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m03_den t ≠ 0) :
    base t 6 false - (term (WWs t 6 false) t 6 false 0 + term (WWs t 6 false) t 6 false 1 + 0 + 0) = uni CertR04E0Fixed.e0_k6_m03_num t / uni CertR04E0Fixed.e0_k6_m03_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t true true false false CertR04E0Fixed.e0_k6_m03_num CertR04E0Fixed.e0_k6_m03_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m03 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m03_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m03_den t := CertR04E0Fixed.e0_k6_m03_ray t ht

theorem pos_e0_k6_m03 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false true true false false := by
  show 0 < base t 6 false - (term (WWs t 6 false) t 6 false 0 + term (WWs t 6 false) t 6 false 1 + 0 + 0)
  have hc := cert_e0_k6_m03 t ht
  rw [link_e0_k6_m03 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m05 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m05_den t ≠ 0) :
    base t 6 false - (term (WWs t 6 false) t 6 false 0 + 0 + term (WWs t 6 false) t 6 false 2 + 0) = uni CertR04E0Fixed.e0_k6_m05_num t / uni CertR04E0Fixed.e0_k6_m05_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t true false true false CertR04E0Fixed.e0_k6_m05_num CertR04E0Fixed.e0_k6_m05_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m05 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m05_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m05_den t := CertR04E0Fixed.e0_k6_m05_ray t ht

theorem pos_e0_k6_m05 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false true false true false := by
  show 0 < base t 6 false - (term (WWs t 6 false) t 6 false 0 + 0 + term (WWs t 6 false) t 6 false 2 + 0)
  have hc := cert_e0_k6_m05 t ht
  rw [link_e0_k6_m05 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m09 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m09_den t ≠ 0) :
    base t 6 false - (term (WWs t 6 false) t 6 false 0 + 0 + 0 + term (WWs t 6 false) t 6 false 3) = uni CertR04E0Fixed.e0_k6_m09_num t / uni CertR04E0Fixed.e0_k6_m09_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t true false false true CertR04E0Fixed.e0_k6_m09_num CertR04E0Fixed.e0_k6_m09_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m09 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m09_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m09_den t := CertR04E0Fixed.e0_k6_m09_ray t ht

theorem pos_e0_k6_m09 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false true false false true := by
  show 0 < base t 6 false - (term (WWs t 6 false) t 6 false 0 + 0 + 0 + term (WWs t 6 false) t 6 false 3)
  have hc := cert_e0_k6_m09 t ht
  rw [link_e0_k6_m09 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m06 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m06_den t ≠ 0) :
    base t 6 false - (0 + term (WWs t 6 false) t 6 false 1 + term (WWs t 6 false) t 6 false 2 + 0) = uni CertR04E0Fixed.e0_k6_m06_num t / uni CertR04E0Fixed.e0_k6_m06_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t false true true false CertR04E0Fixed.e0_k6_m06_num CertR04E0Fixed.e0_k6_m06_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m06 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m06_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m06_den t := CertR04E0Fixed.e0_k6_m06_ray t ht

theorem pos_e0_k6_m06 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false false true true false := by
  show 0 < base t 6 false - (0 + term (WWs t 6 false) t 6 false 1 + term (WWs t 6 false) t 6 false 2 + 0)
  have hc := cert_e0_k6_m06 t ht
  rw [link_e0_k6_m06 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m10 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m10_den t ≠ 0) :
    base t 6 false - (0 + term (WWs t 6 false) t 6 false 1 + 0 + term (WWs t 6 false) t 6 false 3) = uni CertR04E0Fixed.e0_k6_m10_num t / uni CertR04E0Fixed.e0_k6_m10_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t false true false true CertR04E0Fixed.e0_k6_m10_num CertR04E0Fixed.e0_k6_m10_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m10 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m10_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m10_den t := CertR04E0Fixed.e0_k6_m10_ray t ht

theorem pos_e0_k6_m10 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false false true false true := by
  show 0 < base t 6 false - (0 + term (WWs t 6 false) t 6 false 1 + 0 + term (WWs t 6 false) t 6 false 3)
  have hc := cert_e0_k6_m10 t ht
  rw [link_e0_k6_m10 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m12 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m12_den t ≠ 0) :
    base t 6 false - (0 + 0 + term (WWs t 6 false) t 6 false 2 + term (WWs t 6 false) t 6 false 3) = uni CertR04E0Fixed.e0_k6_m12_num t / uni CertR04E0Fixed.e0_k6_m12_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t false false true true CertR04E0Fixed.e0_k6_m12_num CertR04E0Fixed.e0_k6_m12_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m12 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m12_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m12_den t := CertR04E0Fixed.e0_k6_m12_ray t ht

theorem pos_e0_k6_m12 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false false false true true := by
  show 0 < base t 6 false - (0 + 0 + term (WWs t 6 false) t 6 false 2 + term (WWs t 6 false) t 6 false 3)
  have hc := cert_e0_k6_m12 t ht
  rw [link_e0_k6_m12 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m07 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m07_den t ≠ 0) :
    base t 6 false - (term (WWs t 6 false) t 6 false 0 + term (WWs t 6 false) t 6 false 1 + term (WWs t 6 false) t 6 false 2 + 0) = uni CertR04E0Fixed.e0_k6_m07_num t / uni CertR04E0Fixed.e0_k6_m07_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t true true true false CertR04E0Fixed.e0_k6_m07_num CertR04E0Fixed.e0_k6_m07_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m07 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m07_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m07_den t := CertR04E0Fixed.e0_k6_m07_ray t ht

theorem pos_e0_k6_m07 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false true true true false := by
  show 0 < base t 6 false - (term (WWs t 6 false) t 6 false 0 + term (WWs t 6 false) t 6 false 1 + term (WWs t 6 false) t 6 false 2 + 0)
  have hc := cert_e0_k6_m07 t ht
  rw [link_e0_k6_m07 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m11 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m11_den t ≠ 0) :
    base t 6 false - (term (WWs t 6 false) t 6 false 0 + term (WWs t 6 false) t 6 false 1 + 0 + term (WWs t 6 false) t 6 false 3) = uni CertR04E0Fixed.e0_k6_m11_num t / uni CertR04E0Fixed.e0_k6_m11_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t true true false true CertR04E0Fixed.e0_k6_m11_num CertR04E0Fixed.e0_k6_m11_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m11 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m11_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m11_den t := CertR04E0Fixed.e0_k6_m11_ray t ht

theorem pos_e0_k6_m11 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false true true false true := by
  show 0 < base t 6 false - (term (WWs t 6 false) t 6 false 0 + term (WWs t 6 false) t 6 false 1 + 0 + term (WWs t 6 false) t 6 false 3)
  have hc := cert_e0_k6_m11 t ht
  rw [link_e0_k6_m11 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m13 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m13_den t ≠ 0) :
    base t 6 false - (term (WWs t 6 false) t 6 false 0 + 0 + term (WWs t 6 false) t 6 false 2 + term (WWs t 6 false) t 6 false 3) = uni CertR04E0Fixed.e0_k6_m13_num t / uni CertR04E0Fixed.e0_k6_m13_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t true false true true CertR04E0Fixed.e0_k6_m13_num CertR04E0Fixed.e0_k6_m13_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m13 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m13_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m13_den t := CertR04E0Fixed.e0_k6_m13_ray t ht

theorem pos_e0_k6_m13 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false true false true true := by
  show 0 < base t 6 false - (term (WWs t 6 false) t 6 false 0 + 0 + term (WWs t 6 false) t 6 false 2 + term (WWs t 6 false) t 6 false 3)
  have hc := cert_e0_k6_m13 t ht
  rw [link_e0_k6_m13 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m14 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m14_den t ≠ 0) :
    base t 6 false - (0 + term (WWs t 6 false) t 6 false 1 + term (WWs t 6 false) t 6 false 2 + term (WWs t 6 false) t 6 false 3) = uni CertR04E0Fixed.e0_k6_m14_num t / uni CertR04E0Fixed.e0_k6_m14_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t false true true true CertR04E0Fixed.e0_k6_m14_num CertR04E0Fixed.e0_k6_m14_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m14 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m14_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m14_den t := CertR04E0Fixed.e0_k6_m14_ray t ht

theorem pos_e0_k6_m14 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false false true true true := by
  show 0 < base t 6 false - (0 + term (WWs t 6 false) t 6 false 1 + term (WWs t 6 false) t 6 false 2 + term (WWs t 6 false) t 6 false 3)
  have hc := cert_e0_k6_m14 t ht
  rw [link_e0_k6_m14 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k6_m15 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR04E0Fixed.e0_k6_m15_den t ≠ 0) :
    base t 6 false - (term (WWs t 6 false) t 6 false 0 + term (WWs t 6 false) t 6 false 1 + term (WWs t 6 false) t 6 false 2 + term (WWs t 6 false) t 6 false 3) = uni CertR04E0Fixed.e0_k6_m15_num t / uni CertR04E0Fixed.e0_k6_m15_den t := by
  have hN := (Ntot_pos t (by linarith)).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by linarith
  have hq : (9 * t + 17 - 6 : ℚ) ≠ 0 := by linarith
  have ha1 : aa t 6 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 6 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 6 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 6 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  exact linkK60 t true true true true CertR04E0Fixed.e0_k6_m15_num CertR04E0Fixed.e0_k6_m15_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k6_m15 (t : ℚ) (ht : 3 ≤ t) :
    0 < uni CertR04E0Fixed.e0_k6_m15_num t ∧ 0 < uni CertR04E0Fixed.e0_k6_m15_den t := CertR04E0Fixed.e0_k6_m15_ray t ht

theorem pos_e0_k6_m15 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB (WWs t 6 false) t 6 false true true true true := by
  show 0 < base t 6 false - (term (WWs t 6 false) t 6 false 0 + term (WWs t 6 false) t 6 false 1 + term (WWs t 6 false) t 6 false 2 + term (WWs t 6 false) t 6 false 3)
  have hc := cert_e0_k6_m15 t ht
  rw [link_e0_k6_m15 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_k6_false (t : ℚ) (ht : 3 ≤ t) (b₀ b₁ b₂ b₃ : Bool) :
    0 < exprB (WWs t 6 false) t 6 false b₀ b₁ b₂ b₃ := by
  match b₀, b₁, b₂, b₃ with
  | false, false, false, false => exact pos_e0_k6_m00 t ht
  | true, false, false, false => exact pos_e0_k6_m01 t ht
  | false, true, false, false => exact pos_e0_k6_m02 t ht
  | true, true, false, false => exact pos_e0_k6_m03 t ht
  | false, false, true, false => exact pos_e0_k6_m04 t ht
  | true, false, true, false => exact pos_e0_k6_m05 t ht
  | false, true, true, false => exact pos_e0_k6_m06 t ht
  | true, true, true, false => exact pos_e0_k6_m07 t ht
  | false, false, false, true => exact pos_e0_k6_m08 t ht
  | true, false, false, true => exact pos_e0_k6_m09 t ht
  | false, true, false, true => exact pos_e0_k6_m10 t ht
  | true, true, false, true => exact pos_e0_k6_m11 t ht
  | false, false, true, true => exact pos_e0_k6_m12 t ht
  | true, false, true, true => exact pos_e0_k6_m13 t ht
  | false, true, true, true => exact pos_e0_k6_m14 t ht
  | true, true, true, true => exact pos_e0_k6_m15 t ht

end Tuza32.Margin.R4

end
