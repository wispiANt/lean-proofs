module

public import Tuza32.C0WW
public import Tuza32.CertR00

@[expose] public section

/-!
# Tuza 32, `n ≡ 0 (mod 12)`, parity `e = 0`: the margin expressions and their CertR00 certificates

Generated coefficient certificates. `link_*` proves each masked expression equals the CertR00 ratio `num/den`
(`margin_link`: one kernel-checked coefficient identity, MarginLink.lean); `cert_*` covers the domain `t ≥ 0` with the CertR00 regions: `κ = 2` (`k2`), and
`3 ≤ κ ≤ (6t + 19)/4` (`stable`, the bound is Lemma B).
-/

open Tuza32.Cert

noncomputable section

namespace Tuza32.Margin.C0

theorem sumW (t k : ℚ) (e : Bool) (ht : 0 ≤ t) (hk : k < 9 * t + 17) :
    ∑ i ∈ Finset.range 4, WWc t k e i = rho t * ∑ i ∈ Finset.range 4, NN t k e i := by
  have hW := (WD_pos t k ht hk).ne'
  have hN := (Ntot_pos t ht).ne'
  cases e <;>
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, WWc, NN, rho, nD]
    generalize hX : WD t k = X at hW ⊢
    generalize hZ : Ntot t = Z at hN ⊢
    field_simp
    subst hX hZ
    simp only [aa, bb, WN, WD, Ntot]
    ring

theorem link_e0_k2_m00 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m00_den t ≠ 0) :
    base t 2 false - (0 + 0 + 0 + 0) = uni CertR00.e0_k2_m00_num t / uni CertR00.e0_k2_m00_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false false false false CertR00.e0_k2_m00_num CertR00.e0_k2_m00_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m00 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m00_num t ∧ 0 < uni CertR00.e0_k2_m00_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m00_early t ht h3
  · exact CertR00.e0_k2_m00_ray t h3

theorem pos_e0_k2_m00 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false false false false false := by
  show 0 < base t 2 false - (0 + 0 + 0 + 0)
  have hc := cert_e0_k2_m00 t ht
  rw [link_e0_k2_m00 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m01 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m01_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + 0 + 0 + 0) = uni CertR00.e0_k2_m01_num t / uni CertR00.e0_k2_m01_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true false false false CertR00.e0_k2_m01_num CertR00.e0_k2_m01_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m01 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m01_num t ∧ 0 < uni CertR00.e0_k2_m01_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m01_early t ht h3
  · exact CertR00.e0_k2_m01_ray t h3

theorem pos_e0_k2_m01 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false true false false false := by
  show 0 < base t 2 false - (term t 2 false 0 + 0 + 0 + 0)
  have hc := cert_e0_k2_m01 t ht
  rw [link_e0_k2_m01 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m02 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m02_den t ≠ 0) :
    base t 2 false - (0 + term t 2 false 1 + 0 + 0) = uni CertR00.e0_k2_m02_num t / uni CertR00.e0_k2_m02_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false true false false CertR00.e0_k2_m02_num CertR00.e0_k2_m02_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m02 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m02_num t ∧ 0 < uni CertR00.e0_k2_m02_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m02_early t ht h3
  · exact CertR00.e0_k2_m02_ray t h3

theorem pos_e0_k2_m02 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false false true false false := by
  show 0 < base t 2 false - (0 + term t 2 false 1 + 0 + 0)
  have hc := cert_e0_k2_m02 t ht
  rw [link_e0_k2_m02 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m04 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m04_den t ≠ 0) :
    base t 2 false - (0 + 0 + term t 2 false 2 + 0) = uni CertR00.e0_k2_m04_num t / uni CertR00.e0_k2_m04_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false false true false CertR00.e0_k2_m04_num CertR00.e0_k2_m04_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m04 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m04_num t ∧ 0 < uni CertR00.e0_k2_m04_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m04_early t ht h3
  · exact CertR00.e0_k2_m04_ray t h3

theorem pos_e0_k2_m04 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false false false true false := by
  show 0 < base t 2 false - (0 + 0 + term t 2 false 2 + 0)
  have hc := cert_e0_k2_m04 t ht
  rw [link_e0_k2_m04 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m08 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m08_den t ≠ 0) :
    base t 2 false - (0 + 0 + 0 + term t 2 false 3) = uni CertR00.e0_k2_m08_num t / uni CertR00.e0_k2_m08_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false false false true CertR00.e0_k2_m08_num CertR00.e0_k2_m08_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m08 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m08_num t ∧ 0 < uni CertR00.e0_k2_m08_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m08_early t ht h3
  · exact CertR00.e0_k2_m08_ray t h3

theorem pos_e0_k2_m08 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false false false false true := by
  show 0 < base t 2 false - (0 + 0 + 0 + term t 2 false 3)
  have hc := cert_e0_k2_m08 t ht
  rw [link_e0_k2_m08 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m03 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m03_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + term t 2 false 1 + 0 + 0) = uni CertR00.e0_k2_m03_num t / uni CertR00.e0_k2_m03_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true true false false CertR00.e0_k2_m03_num CertR00.e0_k2_m03_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m03 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m03_num t ∧ 0 < uni CertR00.e0_k2_m03_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m03_early t ht h3
  · exact CertR00.e0_k2_m03_ray t h3

theorem pos_e0_k2_m03 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false true true false false := by
  show 0 < base t 2 false - (term t 2 false 0 + term t 2 false 1 + 0 + 0)
  have hc := cert_e0_k2_m03 t ht
  rw [link_e0_k2_m03 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m05 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m05_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + 0 + term t 2 false 2 + 0) = uni CertR00.e0_k2_m05_num t / uni CertR00.e0_k2_m05_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true false true false CertR00.e0_k2_m05_num CertR00.e0_k2_m05_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m05 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m05_num t ∧ 0 < uni CertR00.e0_k2_m05_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m05_early t ht h3
  · exact CertR00.e0_k2_m05_ray t h3

theorem pos_e0_k2_m05 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false true false true false := by
  show 0 < base t 2 false - (term t 2 false 0 + 0 + term t 2 false 2 + 0)
  have hc := cert_e0_k2_m05 t ht
  rw [link_e0_k2_m05 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m09 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m09_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + 0 + 0 + term t 2 false 3) = uni CertR00.e0_k2_m09_num t / uni CertR00.e0_k2_m09_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true false false true CertR00.e0_k2_m09_num CertR00.e0_k2_m09_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m09 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m09_num t ∧ 0 < uni CertR00.e0_k2_m09_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m09_early t ht h3
  · exact CertR00.e0_k2_m09_ray t h3

theorem pos_e0_k2_m09 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false true false false true := by
  show 0 < base t 2 false - (term t 2 false 0 + 0 + 0 + term t 2 false 3)
  have hc := cert_e0_k2_m09 t ht
  rw [link_e0_k2_m09 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m06 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m06_den t ≠ 0) :
    base t 2 false - (0 + term t 2 false 1 + term t 2 false 2 + 0) = uni CertR00.e0_k2_m06_num t / uni CertR00.e0_k2_m06_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false true true false CertR00.e0_k2_m06_num CertR00.e0_k2_m06_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m06 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m06_num t ∧ 0 < uni CertR00.e0_k2_m06_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m06_early t ht h3
  · exact CertR00.e0_k2_m06_ray t h3

theorem pos_e0_k2_m06 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false false true true false := by
  show 0 < base t 2 false - (0 + term t 2 false 1 + term t 2 false 2 + 0)
  have hc := cert_e0_k2_m06 t ht
  rw [link_e0_k2_m06 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m10 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m10_den t ≠ 0) :
    base t 2 false - (0 + term t 2 false 1 + 0 + term t 2 false 3) = uni CertR00.e0_k2_m10_num t / uni CertR00.e0_k2_m10_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false true false true CertR00.e0_k2_m10_num CertR00.e0_k2_m10_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m10 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m10_num t ∧ 0 < uni CertR00.e0_k2_m10_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m10_early t ht h3
  · exact CertR00.e0_k2_m10_ray t h3

theorem pos_e0_k2_m10 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false false true false true := by
  show 0 < base t 2 false - (0 + term t 2 false 1 + 0 + term t 2 false 3)
  have hc := cert_e0_k2_m10 t ht
  rw [link_e0_k2_m10 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m12 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m12_den t ≠ 0) :
    base t 2 false - (0 + 0 + term t 2 false 2 + term t 2 false 3) = uni CertR00.e0_k2_m12_num t / uni CertR00.e0_k2_m12_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false false true true CertR00.e0_k2_m12_num CertR00.e0_k2_m12_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m12 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m12_num t ∧ 0 < uni CertR00.e0_k2_m12_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m12_early t ht h3
  · exact CertR00.e0_k2_m12_ray t h3

theorem pos_e0_k2_m12 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false false false true true := by
  show 0 < base t 2 false - (0 + 0 + term t 2 false 2 + term t 2 false 3)
  have hc := cert_e0_k2_m12 t ht
  rw [link_e0_k2_m12 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m07 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m07_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + term t 2 false 1 + term t 2 false 2 + 0) = uni CertR00.e0_k2_m07_num t / uni CertR00.e0_k2_m07_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true true true false CertR00.e0_k2_m07_num CertR00.e0_k2_m07_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m07 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m07_num t ∧ 0 < uni CertR00.e0_k2_m07_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m07_early t ht h3
  · exact CertR00.e0_k2_m07_ray t h3

theorem pos_e0_k2_m07 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false true true true false := by
  show 0 < base t 2 false - (term t 2 false 0 + term t 2 false 1 + term t 2 false 2 + 0)
  have hc := cert_e0_k2_m07 t ht
  rw [link_e0_k2_m07 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m11 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m11_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + term t 2 false 1 + 0 + term t 2 false 3) = uni CertR00.e0_k2_m11_num t / uni CertR00.e0_k2_m11_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true true false true CertR00.e0_k2_m11_num CertR00.e0_k2_m11_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m11 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m11_num t ∧ 0 < uni CertR00.e0_k2_m11_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m11_early t ht h3
  · exact CertR00.e0_k2_m11_ray t h3

theorem pos_e0_k2_m11 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false true true false true := by
  show 0 < base t 2 false - (term t 2 false 0 + term t 2 false 1 + 0 + term t 2 false 3)
  have hc := cert_e0_k2_m11 t ht
  rw [link_e0_k2_m11 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m13 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m13_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + 0 + term t 2 false 2 + term t 2 false 3) = uni CertR00.e0_k2_m13_num t / uni CertR00.e0_k2_m13_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true false true true CertR00.e0_k2_m13_num CertR00.e0_k2_m13_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m13 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m13_num t ∧ 0 < uni CertR00.e0_k2_m13_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m13_early t ht h3
  · exact CertR00.e0_k2_m13_ray t h3

theorem pos_e0_k2_m13 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false true false true true := by
  show 0 < base t 2 false - (term t 2 false 0 + 0 + term t 2 false 2 + term t 2 false 3)
  have hc := cert_e0_k2_m13 t ht
  rw [link_e0_k2_m13 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m14 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m14_den t ≠ 0) :
    base t 2 false - (0 + term t 2 false 1 + term t 2 false 2 + term t 2 false 3) = uni CertR00.e0_k2_m14_num t / uni CertR00.e0_k2_m14_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false true true true CertR00.e0_k2_m14_num CertR00.e0_k2_m14_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m14 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m14_num t ∧ 0 < uni CertR00.e0_k2_m14_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m14_early t ht h3
  · exact CertR00.e0_k2_m14_ray t h3

theorem pos_e0_k2_m14 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false false true true true := by
  show 0 < base t 2 false - (0 + term t 2 false 1 + term t 2 false 2 + term t 2 false 3)
  have hc := cert_e0_k2_m14 t ht
  rw [link_e0_k2_m14 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m15 (t : ℚ) (ht : 0 ≤ t)
    (hden : uni CertR00.e0_k2_m15_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + term t 2 false 1 + term t 2 false 2 + term t 2 false 3) = uni CertR00.e0_k2_m15_num t / uni CertR00.e0_k2_m15_den t := by
  have hW := (WD_pos t (2 : ℚ) ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t (2 : ℚ) false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t (2 : ℚ) false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t (2 : ℚ) false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t (2 : ℚ) false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true true true true CertR00.e0_k2_m15_num CertR00.e0_k2_m15_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k2_m15 (t : ℚ) (ht : 0 ≤ t) :
    0 < uni CertR00.e0_k2_m15_num t ∧ 0 < uni CertR00.e0_k2_m15_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_k2_m15_early t ht h3
  · exact CertR00.e0_k2_m15_ray t h3

theorem pos_e0_k2_m15 (t : ℚ) (ht : 0 ≤ t) :
    0 < exprB t 2 false true true true true := by
  show 0 < base t 2 false - (term t 2 false 0 + term t 2 false 1 + term t 2 false 2 + term t 2 false 3)
  have hc := cert_e0_k2_m15 t ht
  rw [link_e0_k2_m15 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert2_pos_false (t : ℚ) (ht : 0 ≤ t) (b₀ b₁ b₂ b₃ : Bool) : 0 < exprB t 2 false b₀ b₁ b₂ b₃ := by
  match b₀, b₁, b₂, b₃ with
  | false, false, false, false => exact pos_e0_k2_m00 t ht
  | true, false, false, false => exact pos_e0_k2_m01 t ht
  | false, true, false, false => exact pos_e0_k2_m02 t ht
  | true, true, false, false => exact pos_e0_k2_m03 t ht
  | false, false, true, false => exact pos_e0_k2_m04 t ht
  | true, false, true, false => exact pos_e0_k2_m05 t ht
  | false, true, true, false => exact pos_e0_k2_m06 t ht
  | true, true, true, false => exact pos_e0_k2_m07 t ht
  | false, false, false, true => exact pos_e0_k2_m08 t ht
  | true, false, false, true => exact pos_e0_k2_m09 t ht
  | false, true, false, true => exact pos_e0_k2_m10 t ht
  | true, true, false, true => exact pos_e0_k2_m11 t ht
  | false, false, true, true => exact pos_e0_k2_m12 t ht
  | true, false, true, true => exact pos_e0_k2_m13 t ht
  | false, true, true, true => exact pos_e0_k2_m14 t ht
  | true, true, true, true => exact pos_e0_k2_m15 t ht

theorem link_e0_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m00_den t k ≠ 0) :
    base t k false - (0 + 0 + 0 + 0) = poly CertR00.e0_stable_m00_num t k / poly CertR00.e0_stable_m00_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false false false CertR00.e0_stable_m00_num CertR00.e0_stable_m00_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m00_num t k ∧ 0 < poly CertR00.e0_stable_m00_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m00_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m00_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m00_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m00_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m00_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false false false false false := by
  show 0 < base t k false - (0 + 0 + 0 + 0)
  have hc := cert_e0_stable_m00 t k ht hk0 hk1
  rw [link_e0_stable_m00 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m01_den t k ≠ 0) :
    base t k false - (term t k false 0 + 0 + 0 + 0) = poly CertR00.e0_stable_m01_num t k / poly CertR00.e0_stable_m01_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false false false CertR00.e0_stable_m01_num CertR00.e0_stable_m01_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m01_num t k ∧ 0 < poly CertR00.e0_stable_m01_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m01_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m01_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m01_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m01_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m01_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false true false false false := by
  show 0 < base t k false - (term t k false 0 + 0 + 0 + 0)
  have hc := cert_e0_stable_m01 t k ht hk0 hk1
  rw [link_e0_stable_m01 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m02_den t k ≠ 0) :
    base t k false - (0 + term t k false 1 + 0 + 0) = poly CertR00.e0_stable_m02_num t k / poly CertR00.e0_stable_m02_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true false false CertR00.e0_stable_m02_num CertR00.e0_stable_m02_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m02_num t k ∧ 0 < poly CertR00.e0_stable_m02_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m02_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m02_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m02_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m02_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m02_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false false true false false := by
  show 0 < base t k false - (0 + term t k false 1 + 0 + 0)
  have hc := cert_e0_stable_m02 t k ht hk0 hk1
  rw [link_e0_stable_m02 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m04_den t k ≠ 0) :
    base t k false - (0 + 0 + term t k false 2 + 0) = poly CertR00.e0_stable_m04_num t k / poly CertR00.e0_stable_m04_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false true false CertR00.e0_stable_m04_num CertR00.e0_stable_m04_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m04_num t k ∧ 0 < poly CertR00.e0_stable_m04_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m04_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m04_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m04_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m04_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m04_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false false false true false := by
  show 0 < base t k false - (0 + 0 + term t k false 2 + 0)
  have hc := cert_e0_stable_m04 t k ht hk0 hk1
  rw [link_e0_stable_m04 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m08_den t k ≠ 0) :
    base t k false - (0 + 0 + 0 + term t k false 3) = poly CertR00.e0_stable_m08_num t k / poly CertR00.e0_stable_m08_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false false true CertR00.e0_stable_m08_num CertR00.e0_stable_m08_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m08_num t k ∧ 0 < poly CertR00.e0_stable_m08_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m08_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m08_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m08_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m08_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m08_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false false false false true := by
  show 0 < base t k false - (0 + 0 + 0 + term t k false 3)
  have hc := cert_e0_stable_m08 t k ht hk0 hk1
  rw [link_e0_stable_m08 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m03_den t k ≠ 0) :
    base t k false - (term t k false 0 + term t k false 1 + 0 + 0) = poly CertR00.e0_stable_m03_num t k / poly CertR00.e0_stable_m03_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true false false CertR00.e0_stable_m03_num CertR00.e0_stable_m03_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m03_num t k ∧ 0 < poly CertR00.e0_stable_m03_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m03_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m03_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m03_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m03_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m03_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false true true false false := by
  show 0 < base t k false - (term t k false 0 + term t k false 1 + 0 + 0)
  have hc := cert_e0_stable_m03 t k ht hk0 hk1
  rw [link_e0_stable_m03 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m05_den t k ≠ 0) :
    base t k false - (term t k false 0 + 0 + term t k false 2 + 0) = poly CertR00.e0_stable_m05_num t k / poly CertR00.e0_stable_m05_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false true false CertR00.e0_stable_m05_num CertR00.e0_stable_m05_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m05_num t k ∧ 0 < poly CertR00.e0_stable_m05_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m05_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m05_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m05_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m05_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m05_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false true false true false := by
  show 0 < base t k false - (term t k false 0 + 0 + term t k false 2 + 0)
  have hc := cert_e0_stable_m05 t k ht hk0 hk1
  rw [link_e0_stable_m05 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m09_den t k ≠ 0) :
    base t k false - (term t k false 0 + 0 + 0 + term t k false 3) = poly CertR00.e0_stable_m09_num t k / poly CertR00.e0_stable_m09_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false false true CertR00.e0_stable_m09_num CertR00.e0_stable_m09_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m09_num t k ∧ 0 < poly CertR00.e0_stable_m09_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m09_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m09_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m09_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m09_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m09_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false true false false true := by
  show 0 < base t k false - (term t k false 0 + 0 + 0 + term t k false 3)
  have hc := cert_e0_stable_m09 t k ht hk0 hk1
  rw [link_e0_stable_m09 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m06_den t k ≠ 0) :
    base t k false - (0 + term t k false 1 + term t k false 2 + 0) = poly CertR00.e0_stable_m06_num t k / poly CertR00.e0_stable_m06_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true true false CertR00.e0_stable_m06_num CertR00.e0_stable_m06_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m06_num t k ∧ 0 < poly CertR00.e0_stable_m06_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m06_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m06_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m06_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m06_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m06_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false false true true false := by
  show 0 < base t k false - (0 + term t k false 1 + term t k false 2 + 0)
  have hc := cert_e0_stable_m06 t k ht hk0 hk1
  rw [link_e0_stable_m06 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m10_den t k ≠ 0) :
    base t k false - (0 + term t k false 1 + 0 + term t k false 3) = poly CertR00.e0_stable_m10_num t k / poly CertR00.e0_stable_m10_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true false true CertR00.e0_stable_m10_num CertR00.e0_stable_m10_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m10_num t k ∧ 0 < poly CertR00.e0_stable_m10_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m10_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m10_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m10_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m10_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m10_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false false true false true := by
  show 0 < base t k false - (0 + term t k false 1 + 0 + term t k false 3)
  have hc := cert_e0_stable_m10 t k ht hk0 hk1
  rw [link_e0_stable_m10 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m12_den t k ≠ 0) :
    base t k false - (0 + 0 + term t k false 2 + term t k false 3) = poly CertR00.e0_stable_m12_num t k / poly CertR00.e0_stable_m12_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false true true CertR00.e0_stable_m12_num CertR00.e0_stable_m12_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m12_num t k ∧ 0 < poly CertR00.e0_stable_m12_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m12_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m12_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m12_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m12_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m12_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false false false true true := by
  show 0 < base t k false - (0 + 0 + term t k false 2 + term t k false 3)
  have hc := cert_e0_stable_m12 t k ht hk0 hk1
  rw [link_e0_stable_m12 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m07_den t k ≠ 0) :
    base t k false - (term t k false 0 + term t k false 1 + term t k false 2 + 0) = poly CertR00.e0_stable_m07_num t k / poly CertR00.e0_stable_m07_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true true false CertR00.e0_stable_m07_num CertR00.e0_stable_m07_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m07_num t k ∧ 0 < poly CertR00.e0_stable_m07_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m07_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m07_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m07_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m07_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m07_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false true true true false := by
  show 0 < base t k false - (term t k false 0 + term t k false 1 + term t k false 2 + 0)
  have hc := cert_e0_stable_m07 t k ht hk0 hk1
  rw [link_e0_stable_m07 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m11_den t k ≠ 0) :
    base t k false - (term t k false 0 + term t k false 1 + 0 + term t k false 3) = poly CertR00.e0_stable_m11_num t k / poly CertR00.e0_stable_m11_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true false true CertR00.e0_stable_m11_num CertR00.e0_stable_m11_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m11_num t k ∧ 0 < poly CertR00.e0_stable_m11_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m11_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m11_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m11_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m11_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m11_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false true true false true := by
  show 0 < base t k false - (term t k false 0 + term t k false 1 + 0 + term t k false 3)
  have hc := cert_e0_stable_m11 t k ht hk0 hk1
  rw [link_e0_stable_m11 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m13_den t k ≠ 0) :
    base t k false - (term t k false 0 + 0 + term t k false 2 + term t k false 3) = poly CertR00.e0_stable_m13_num t k / poly CertR00.e0_stable_m13_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false true true CertR00.e0_stable_m13_num CertR00.e0_stable_m13_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m13_num t k ∧ 0 < poly CertR00.e0_stable_m13_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m13_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m13_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m13_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m13_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m13_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false true false true true := by
  show 0 < base t k false - (term t k false 0 + 0 + term t k false 2 + term t k false 3)
  have hc := cert_e0_stable_m13 t k ht hk0 hk1
  rw [link_e0_stable_m13 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m14_den t k ≠ 0) :
    base t k false - (0 + term t k false 1 + term t k false 2 + term t k false 3) = poly CertR00.e0_stable_m14_num t k / poly CertR00.e0_stable_m14_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true true true CertR00.e0_stable_m14_num CertR00.e0_stable_m14_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m14_num t k ∧ 0 < poly CertR00.e0_stable_m14_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m14_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m14_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m14_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m14_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m14_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false false true true true := by
  show 0 < base t k false - (0 + term t k false 1 + term t k false 2 + term t k false 3)
  have hc := cert_e0_stable_m14 t k ht hk0 hk1
  rw [link_e0_stable_m14 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (hden : poly CertR00.e0_stable_m15_den t k ≠ 0) :
    base t k false - (term t k false 0 + term t k false 1 + term t k false 2 + term t k false 3) = poly CertR00.e0_stable_m15_num t k / poly CertR00.e0_stable_m15_den t k := by
  have hW := (WD_pos t k ht (by linarith)).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true true true CertR00.e0_stable_m15_num CertR00.e0_stable_m15_den hN hW ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < poly CertR00.e0_stable_m15_num t k ∧ 0 < poly CertR00.e0_stable_m15_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR00.e0_stable_m15_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m15_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m15_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR00.e0_stable_m15_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR00.e0_stable_m15_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19) :
    0 < exprB t k false true true true true := by
  show 0 < base t k false - (term t k false 0 + term t k false 1 + term t k false 2 + term t k false 3)
  have hc := cert_e0_stable_m15 t k ht hk0 hk1
  rw [link_e0_stable_m15 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_false (t k : ℚ) (ht : 0 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 19)
    (b₀ b₁ b₂ b₃ : Bool) : 0 < exprB t k false b₀ b₁ b₂ b₃ := by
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

end Tuza32.Margin.C0

end
