module

public import Tuza32.MarginStates
public import Tuza32.MarginLink
public import Tuza32.CertR06

@[expose] public section

/-!
# Tuza 32, `n ≡ 6 (mod 12)`: the margin expressions and their certificates

Generated coefficient certificates. `exprB t k e b₀ b₁ b₂ b₃` is the weak-duality certificate
(residue 6: `d = 3t + 4` dipoles, no special cluster): `base` minus the terms `εᵢ Uᵢ`
selected by the mask, with `t` the number of 12-groups, `k = κ` and `e` the parity of `a`.
`link_*` proves each expression equals the CertR06 ratio `num/den` (`margin_link`: one kernel-checked coefficient identity, MarginLink.lean); `cert_*` covers
the whole domain `0 ≤ t`, `κ ∈ [klo, kmax(t)]` by the CertR06 regions; `cert_pos` collects them.
-/

open Finset Tuza32.Cert

noncomputable section

namespace Tuza32.Margin.R6

/-- `a = 2d + 2κ + e` with `d = 3t + 4`. -/
def aa (t k : ℚ) : Bool → ℚ
  | false => 6 * t + 8 + 2 * k
  | true => 6 * t + 9 + 2 * k
/-- `b = 2m + 1 - a` with `m = 6t + 8`. -/
def bb (t k : ℚ) : Bool → ℚ
  | false => 6 * t + 9 - 2 * k
  | true => 6 * t + 8 - 2 * k
def mm (t : ℚ) : ℚ := 6 * t + 8
/-- `C(2m+1, 3)`. -/
def Ntot (t : ℚ) : ℚ := (12 * t + 17) * (12 * t + 16) * (12 * t + 15) / 6
/-- `ρ = |D| / C(2m+1,3)` with `|D| = 24t² + 62t + 40`. -/
def rho (t : ℚ) : ℚ := (24 * t ^ 2 + 62 * t + 40) / Ntot t
/-- The lower bound on `t(T - x)`. -/
def LL (t k : ℚ) (e : Bool) : ℚ :=
  (2 * mm t + 1) * mm t * (mm t - 1) / 2 + (2 * mm t + 1) * (aa t k e - mm t - 1) ^ 2 / 2
/-- `g(n) = m(m+1)/2`. -/
def gg (t : ℚ) : ℚ := mm t * (mm t + 1) / 2
def base (t k : ℚ) (e : Bool) : ℚ := mm t + rho t * LL t k e - (gg t - 1)
/-- `Nᵢ`: the number of 3-sets with `i` vertices in `O`. -/
def NN (t k : ℚ) (e : Bool) : ℕ → ℚ
  | 0 => bb t k e * (bb t k e - 1) * (bb t k e - 2) / 6
  | 1 => aa t k e * bb t k e * (bb t k e - 1) / 2
  | 2 => aa t k e * (aa t k e - 1) * bb t k e / 2
  | _ => aa t k e * (aa t k e - 1) * (aa t k e - 2) / 6
/-- `Uᵢ ≥ 1 - ℓᵢ`. -/
def UU (t k : ℚ) (e : Bool) : ℕ → ℚ
  | 0 => (bb t k e + 1) / (4 * (bb t k e - 2))
  | 1 => bb t k e / (2 * (bb t k e - 1))
  | 2 => aa t k e / (2 * (aa t k e - 1))
  | _ => (aa t k e + 1) / (4 * (aa t k e - 2))
/-- The weights: `6t + 8` u-triangles, `6t + 8` diagonal triangles, `24t² + 50t + 24` others. -/
def WW (t k : ℚ) (e : Bool) (i : ℕ) : ℚ :=
  (6 * t + 8) * wU (3 * t + 4) k e i + (6 * t + 8) * wD (3 * t + 4) k i +
    (24 * t ^ 2 + 50 * t + 24) * wG (3 * t + 4) k i
def eps (t k : ℚ) (e : Bool) (i : ℕ) : ℚ := WW t k e i - rho t * NN t k e i
def term (t k : ℚ) (e : Bool) (i : ℕ) : ℚ := eps t k e i * UU t k e i
/-- The certificate for a mask of selected terms. -/
def exprB (t k : ℚ) (e b₀ b₁ b₂ b₃ : Bool) : ℚ :=
  base t k e - ((if b₀ then term t k e 0 else 0) + (if b₁ then term t k e 1 else 0) +
    (if b₂ then term t k e 2 else 0) + (if b₃ then term t k e 3 else 0))

lemma D2_ne (t : ℚ) (ht : 0 ≤ t) : D2 (3 * t + 4) ≠ 0 := by
  unfold D2
  have h1 : (0 : ℚ) < 3 * t + 4 := by linarith
  have h2 : (0 : ℚ) < 3 * t + 4 - 1 := by linarith
  exact (mul_pos h1 h2).ne'

lemma D3_ne (t : ℚ) (ht : 0 ≤ t) : D3 (3 * t + 4) ≠ 0 := by
  unfold D3
  have h1 : (0 : ℚ) < 3 * t + 4 := by linarith
  have h2 : (0 : ℚ) < 3 * t + 4 - 1 := by linarith
  have h3 : (0 : ℚ) < 3 * t + 4 - 2 := by linarith
  exact (mul_pos (mul_pos h1 h2) h3).ne'

lemma Ntot_pos (t : ℚ) (ht : 0 ≤ t) : 0 < Ntot t := by
  unfold Ntot
  have h1 : (0 : ℚ) < 12 * t + 17 := by linarith
  have h2 : (0 : ℚ) < 12 * t + 16 := by linarith
  have h3 : (0 : ℚ) < 12 * t + 15 := by linarith
  positivity

lemma rho_nonneg (t : ℚ) (ht : 0 ≤ t) : 0 ≤ rho t := by
  unfold rho
  have := Ntot_pos t ht
  have : (0 : ℚ) ≤ 24 * t ^ 2 + 62 * t + 40 := by nlinarith
  positivity

theorem sumW (t k : ℚ) (e : Bool) (ht : 0 ≤ t) :
    ∑ i ∈ range 4, WW t k e i = rho t * ∑ i ∈ range 4, NN t k e i := by
  have hD2 := D2_ne t ht
  have hD3 := D3_ne t ht
  have hN := (Ntot_pos t ht).ne'
  cases e <;>
  · simp only [sum_range_succ, sum_range_zero, zero_add, WW, NN, rho, wU, wD, wG]
    generalize hX : D2 (3 * t + 4) = X at hD2 ⊢
    generalize hY : D3 (3 * t + 4) = Y at hD3 ⊢
    generalize hZ : Ntot t = Z at hN ⊢
    field_simp
    subst hX hY hZ
    simp only [aa, bb, F2, F3, D2, D3, Ntot]
    ring

theorem exprB_eq (t k : ℚ) (e : Bool) :
    base t k e - ∑ i ∈ range 4, (if 0 < eps t k e i then eps t k e i * UU t k e i else 0) =
      exprB t k e (decide (0 < eps t k e 0)) (decide (0 < eps t k e 1)) (decide (0 < eps t k e 2))
        (decide (0 < eps t k e 3)) := by
  simp only [exprB, term, sum_range_succ, sum_range_zero, zero_add, decide_eq_true_eq]

/-! ### Links by coefficient arithmetic (`margin_link`, MarginLink.lean) -/

def lA : Bool → BP
  | false => [[8, 6], [2]]
  | true => [[9, 6], [2]]
def lB : Bool → BP
  | false => [[9, 6], [-2]]
  | true => [[8, 6], [-2]]
def lM : BP := [[8, 6]]
def lRN : BP := [[240, 372, 144]]
def lRD : BP := [[4080, 9204, 6912, 1728]]
def lWD : BP := [[192, 624, 648, 216]]
def lW : Bool → ℕ → BP
  | false, 0 => [[960, 4608, 8652, 7974, 3618, 648], [-848, -3292, -4656, -2862, -648], [248, 738, 702, 216], [-24, -50, -24]]
  | false, 1 => [[3264, 15360, 28188, 25326, 11178, 1944], [-528, -2412, -3888, -2646, -648], [-360, -966, -810, -216], [72, 150, 72]]
  | false, 2 => [[2880, 13824, 25956, 23922, 10854, 1944], [912, 3660, 5184, 3078, 648], [-24, -282, -486, -216], [-72, -150, -72]]
  | false, 3 => [[576, 3072, 6420, 6570, 3294, 648], [464, 2044, 3360, 2430, 648], [136, 510, 594, 216], [24, 50, 24]]
  | true, 0 => [[576, 3072, 6420, 6570, 3294, 648], [-624, -2596, -3972, -2646, -648], [216, 666, 666, 216], [-24, -50, -24]]
  | true, 1 => [[2880, 13824, 25956, 23922, 10854, 1944], [-816, -3252, -4644, -2862, -648], [-264, -750, -702, -216], [72, 150, 72]]
  | true, 2 => [[3264, 15360, 28188, 25326, 11178, 1944], [816, 3252, 4644, 2862, 648], [-120, -498, -594, -216], [-72, -150, -72]]
  | true, 3 => [[960, 4608, 8652, 7974, 3618, 648], [624, 2596, 3972, 2646, 648], [168, 582, 630, 216], [24, 50, 24]]
  | _, _ => []
def dat (e : Bool) : MData := ⟨lA e, lB e, lM, lRN, lRD, lWD, lW e 0, lW e 1, lW e 2, lW e 3⟩

theorem aa_poly (t k : ℚ) (e : Bool) : aa t k e = poly (lA e) t k := by
  cases e <;> (simp only [aa, bb, mm, lA, lB, lM, poly, uni, ev]; push_cast; ring)
theorem bb_poly (t k : ℚ) (e : Bool) : bb t k e = poly (lB e) t k := by
  cases e <;> (simp only [aa, bb, mm, lA, lB, lM, poly, uni, ev]; push_cast; ring)
theorem mm_poly (t k : ℚ) : mm t = poly lM t k := by
  simp only [aa, bb, mm, lA, lB, lM, poly, uni, ev]; push_cast; ring
theorem RD_poly (t k : ℚ) : poly lRD t k = 6 * Ntot t := by
  simp only [lRD, Ntot, poly, uni, ev]; push_cast; ring
theorem rho_poly (t k : ℚ) : rho t = poly lRN t k / poly lRD t k := by
  rw [rho, Ntot, div_div_eq_mul_div]
  congr 1 <;> (simp only [lRN, lRD, poly, uni, ev]; push_cast; ring)
theorem WD_poly (t k : ℚ) : poly lWD t k = 8 * D3 (3 * t + 4) := by
  simp only [lWD, D3, poly, uni, ev]; push_cast; ring
theorem WW_poly_0_0 (t k : ℚ) (ht : 0 ≤ t) :
    WW t k false 0 = poly (lW false 0) t k / poly lWD t k := by
  have hD2 := D2_ne t ht
  have hD3 := D3_ne t ht
  rw [WD_poly, eq_div_iff (mul_ne_zero (by norm_num) hD3)]
  simp only [WW, wU, wD, wG]
  generalize hX : D2 (3 * t + 4) = X at hD2 ⊢
  generalize hY : D3 (3 * t + 4) = Y at hD3 ⊢
  field_simp
  subst hX hY
  simp only [F2, F3, D2, D3, lW, poly, uni, ev]
  push_cast
  ring
theorem WW_poly_0_1 (t k : ℚ) (ht : 0 ≤ t) :
    WW t k false 1 = poly (lW false 1) t k / poly lWD t k := by
  have hD2 := D2_ne t ht
  have hD3 := D3_ne t ht
  rw [WD_poly, eq_div_iff (mul_ne_zero (by norm_num) hD3)]
  simp only [WW, wU, wD, wG]
  generalize hX : D2 (3 * t + 4) = X at hD2 ⊢
  generalize hY : D3 (3 * t + 4) = Y at hD3 ⊢
  field_simp
  subst hX hY
  simp only [F2, F3, D2, D3, lW, poly, uni, ev]
  push_cast
  ring
theorem WW_poly_0_2 (t k : ℚ) (ht : 0 ≤ t) :
    WW t k false 2 = poly (lW false 2) t k / poly lWD t k := by
  have hD2 := D2_ne t ht
  have hD3 := D3_ne t ht
  rw [WD_poly, eq_div_iff (mul_ne_zero (by norm_num) hD3)]
  simp only [WW, wU, wD, wG]
  generalize hX : D2 (3 * t + 4) = X at hD2 ⊢
  generalize hY : D3 (3 * t + 4) = Y at hD3 ⊢
  field_simp
  subst hX hY
  simp only [F2, F3, D2, D3, lW, poly, uni, ev]
  push_cast
  ring
theorem WW_poly_0_3 (t k : ℚ) (ht : 0 ≤ t) :
    WW t k false 3 = poly (lW false 3) t k / poly lWD t k := by
  have hD2 := D2_ne t ht
  have hD3 := D3_ne t ht
  rw [WD_poly, eq_div_iff (mul_ne_zero (by norm_num) hD3)]
  simp only [WW, wU, wD, wG]
  generalize hX : D2 (3 * t + 4) = X at hD2 ⊢
  generalize hY : D3 (3 * t + 4) = Y at hD3 ⊢
  field_simp
  subst hX hY
  simp only [F2, F3, D2, D3, lW, poly, uni, ev]
  push_cast
  ring
theorem WW_poly_1_0 (t k : ℚ) (ht : 0 ≤ t) :
    WW t k true 0 = poly (lW true 0) t k / poly lWD t k := by
  have hD2 := D2_ne t ht
  have hD3 := D3_ne t ht
  rw [WD_poly, eq_div_iff (mul_ne_zero (by norm_num) hD3)]
  simp only [WW, wU, wD, wG]
  generalize hX : D2 (3 * t + 4) = X at hD2 ⊢
  generalize hY : D3 (3 * t + 4) = Y at hD3 ⊢
  field_simp
  subst hX hY
  simp only [F2, F3, D2, D3, lW, poly, uni, ev]
  push_cast
  ring
theorem WW_poly_1_1 (t k : ℚ) (ht : 0 ≤ t) :
    WW t k true 1 = poly (lW true 1) t k / poly lWD t k := by
  have hD2 := D2_ne t ht
  have hD3 := D3_ne t ht
  rw [WD_poly, eq_div_iff (mul_ne_zero (by norm_num) hD3)]
  simp only [WW, wU, wD, wG]
  generalize hX : D2 (3 * t + 4) = X at hD2 ⊢
  generalize hY : D3 (3 * t + 4) = Y at hD3 ⊢
  field_simp
  subst hX hY
  simp only [F2, F3, D2, D3, lW, poly, uni, ev]
  push_cast
  ring
theorem WW_poly_1_2 (t k : ℚ) (ht : 0 ≤ t) :
    WW t k true 2 = poly (lW true 2) t k / poly lWD t k := by
  have hD2 := D2_ne t ht
  have hD3 := D3_ne t ht
  rw [WD_poly, eq_div_iff (mul_ne_zero (by norm_num) hD3)]
  simp only [WW, wU, wD, wG]
  generalize hX : D2 (3 * t + 4) = X at hD2 ⊢
  generalize hY : D3 (3 * t + 4) = Y at hD3 ⊢
  field_simp
  subst hX hY
  simp only [F2, F3, D2, D3, lW, poly, uni, ev]
  push_cast
  ring
theorem WW_poly_1_3 (t k : ℚ) (ht : 0 ≤ t) :
    WW t k true 3 = poly (lW true 3) t k / poly lWD t k := by
  have hD2 := D2_ne t ht
  have hD3 := D3_ne t ht
  rw [WD_poly, eq_div_iff (mul_ne_zero (by norm_num) hD3)]
  simp only [WW, wU, wD, wG]
  generalize hX : D2 (3 * t + 4) = X at hD2 ⊢
  generalize hY : D3 (3 * t + 4) = Y at hD3 ⊢
  field_simp
  subst hX hY
  simp only [F2, F3, D2, D3, lW, poly, uni, ev]
  push_cast
  ring

theorem link0 (t k : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : BP) (ht : 0 ≤ t)
    (ha1 : aa t k false - 1 ≠ 0) (ha2 : aa t k false - 2 ≠ 0) (hb1 : bb t k false - 1 ≠ 0)
    (hb2 : bb t k false - 2 ≠ 0) (hden : poly den t k ≠ 0)
    (hc : marginCheck (dat false) b₀ b₁ b₂ b₃ num den = true) :
    exprB t k false b₀ b₁ b₂ b₃ = poly num t k / poly den t k := by
  have hg : exprB t k false b₀ b₁ b₂ b₃ = gExpr (aa t k false) (bb t k false) (mm t) (rho t)
      (WW t k false 0) (WW t k false 1) (WW t k false 2) (WW t k false 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t k, rho_poly t k, WW_poly_0_0 t k ht, WW_poly_0_1 t k ht,
    WW_poly_0_2 t k ht, WW_poly_0_3 t k ht]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t k ≠ 0 := by
    rw [RD_poly]; exact mul_ne_zero (by norm_num) (Ntot_pos t ht).ne'
  have hwd : poly lWD t k ≠ 0 := by
    rw [WD_poly]; exact mul_ne_zero (by norm_num) (D3_ne t ht)
  exact margin_link (dat false) t k b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2 hb1 hb2 hden hc

theorem link1 (t k : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : BP) (ht : 0 ≤ t)
    (ha1 : aa t k true - 1 ≠ 0) (ha2 : aa t k true - 2 ≠ 0) (hb1 : bb t k true - 1 ≠ 0)
    (hb2 : bb t k true - 2 ≠ 0) (hden : poly den t k ≠ 0)
    (hc : marginCheck (dat true) b₀ b₁ b₂ b₃ num den = true) :
    exprB t k true b₀ b₁ b₂ b₃ = poly num t k / poly den t k := by
  have hg : exprB t k true b₀ b₁ b₂ b₃ = gExpr (aa t k true) (bb t k true) (mm t) (rho t)
      (WW t k true 0) (WW t k true 1) (WW t k true 2) (WW t k true 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t k, rho_poly t k, WW_poly_1_0 t k ht, WW_poly_1_1 t k ht,
    WW_poly_1_2 t k ht, WW_poly_1_3 t k ht]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t k ≠ 0 := by
    rw [RD_poly]; exact mul_ne_zero (by norm_num) (Ntot_pos t ht).ne'
  have hwd : poly lWD t k ≠ 0 := by
    rw [WD_poly]; exact mul_ne_zero (by norm_num) (D3_ne t ht)
  exact margin_link (dat true) t k b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2 hb1 hb2 hden hc


theorem link_e0_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m00_den t k ≠ 0) :
    base t k false - (0 + 0 + 0 + 0) = poly CertR06.e0_stable_m00_num t k / poly CertR06.e0_stable_m00_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false false false CertR06.e0_stable_m00_num CertR06.e0_stable_m00_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m00_num t k ∧ 0 < poly CertR06.e0_stable_m00_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m00_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m00_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m00_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m00_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m00_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false false false false false := by
  show 0 < base t k false - (0 + 0 + 0 + 0)
  have hc := cert_e0_stable_m00 t k ht hk0 hk1
  rw [link_e0_stable_m00 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m01_den t k ≠ 0) :
    base t k false - (term t k false 0 + 0 + 0 + 0) = poly CertR06.e0_stable_m01_num t k / poly CertR06.e0_stable_m01_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false false false CertR06.e0_stable_m01_num CertR06.e0_stable_m01_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m01_num t k ∧ 0 < poly CertR06.e0_stable_m01_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m01_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m01_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m01_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m01_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m01_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false true false false false := by
  show 0 < base t k false - (term t k false 0 + 0 + 0 + 0)
  have hc := cert_e0_stable_m01 t k ht hk0 hk1
  rw [link_e0_stable_m01 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m02_den t k ≠ 0) :
    base t k false - (0 + term t k false 1 + 0 + 0) = poly CertR06.e0_stable_m02_num t k / poly CertR06.e0_stable_m02_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true false false CertR06.e0_stable_m02_num CertR06.e0_stable_m02_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m02_num t k ∧ 0 < poly CertR06.e0_stable_m02_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m02_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m02_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m02_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m02_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m02_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false false true false false := by
  show 0 < base t k false - (0 + term t k false 1 + 0 + 0)
  have hc := cert_e0_stable_m02 t k ht hk0 hk1
  rw [link_e0_stable_m02 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m03_den t k ≠ 0) :
    base t k false - (term t k false 0 + term t k false 1 + 0 + 0) = poly CertR06.e0_stable_m03_num t k / poly CertR06.e0_stable_m03_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true false false CertR06.e0_stable_m03_num CertR06.e0_stable_m03_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m03_num t k ∧ 0 < poly CertR06.e0_stable_m03_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m03_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m03_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m03_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m03_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m03_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false true true false false := by
  show 0 < base t k false - (term t k false 0 + term t k false 1 + 0 + 0)
  have hc := cert_e0_stable_m03 t k ht hk0 hk1
  rw [link_e0_stable_m03 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m04_den t k ≠ 0) :
    base t k false - (0 + 0 + term t k false 2 + 0) = poly CertR06.e0_stable_m04_num t k / poly CertR06.e0_stable_m04_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false true false CertR06.e0_stable_m04_num CertR06.e0_stable_m04_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m04_num t k ∧ 0 < poly CertR06.e0_stable_m04_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m04_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m04_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m04_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m04_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m04_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false false false true false := by
  show 0 < base t k false - (0 + 0 + term t k false 2 + 0)
  have hc := cert_e0_stable_m04 t k ht hk0 hk1
  rw [link_e0_stable_m04 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m05_den t k ≠ 0) :
    base t k false - (term t k false 0 + 0 + term t k false 2 + 0) = poly CertR06.e0_stable_m05_num t k / poly CertR06.e0_stable_m05_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false true false CertR06.e0_stable_m05_num CertR06.e0_stable_m05_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m05_num t k ∧ 0 < poly CertR06.e0_stable_m05_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m05_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m05_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m05_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m05_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m05_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false true false true false := by
  show 0 < base t k false - (term t k false 0 + 0 + term t k false 2 + 0)
  have hc := cert_e0_stable_m05 t k ht hk0 hk1
  rw [link_e0_stable_m05 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m06_den t k ≠ 0) :
    base t k false - (0 + term t k false 1 + term t k false 2 + 0) = poly CertR06.e0_stable_m06_num t k / poly CertR06.e0_stable_m06_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true true false CertR06.e0_stable_m06_num CertR06.e0_stable_m06_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m06_num t k ∧ 0 < poly CertR06.e0_stable_m06_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m06_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m06_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m06_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m06_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m06_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false false true true false := by
  show 0 < base t k false - (0 + term t k false 1 + term t k false 2 + 0)
  have hc := cert_e0_stable_m06 t k ht hk0 hk1
  rw [link_e0_stable_m06 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m07_den t k ≠ 0) :
    base t k false - (term t k false 0 + term t k false 1 + term t k false 2 + 0) = poly CertR06.e0_stable_m07_num t k / poly CertR06.e0_stable_m07_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true true false CertR06.e0_stable_m07_num CertR06.e0_stable_m07_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m07_num t k ∧ 0 < poly CertR06.e0_stable_m07_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m07_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m07_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m07_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m07_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m07_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false true true true false := by
  show 0 < base t k false - (term t k false 0 + term t k false 1 + term t k false 2 + 0)
  have hc := cert_e0_stable_m07 t k ht hk0 hk1
  rw [link_e0_stable_m07 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m08_den t k ≠ 0) :
    base t k false - (0 + 0 + 0 + term t k false 3) = poly CertR06.e0_stable_m08_num t k / poly CertR06.e0_stable_m08_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false false true CertR06.e0_stable_m08_num CertR06.e0_stable_m08_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m08_num t k ∧ 0 < poly CertR06.e0_stable_m08_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m08_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m08_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m08_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m08_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m08_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false false false false true := by
  show 0 < base t k false - (0 + 0 + 0 + term t k false 3)
  have hc := cert_e0_stable_m08 t k ht hk0 hk1
  rw [link_e0_stable_m08 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m09_den t k ≠ 0) :
    base t k false - (term t k false 0 + 0 + 0 + term t k false 3) = poly CertR06.e0_stable_m09_num t k / poly CertR06.e0_stable_m09_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false false true CertR06.e0_stable_m09_num CertR06.e0_stable_m09_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m09_num t k ∧ 0 < poly CertR06.e0_stable_m09_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m09_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m09_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m09_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m09_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m09_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false true false false true := by
  show 0 < base t k false - (term t k false 0 + 0 + 0 + term t k false 3)
  have hc := cert_e0_stable_m09 t k ht hk0 hk1
  rw [link_e0_stable_m09 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m10_den t k ≠ 0) :
    base t k false - (0 + term t k false 1 + 0 + term t k false 3) = poly CertR06.e0_stable_m10_num t k / poly CertR06.e0_stable_m10_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true false true CertR06.e0_stable_m10_num CertR06.e0_stable_m10_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m10_num t k ∧ 0 < poly CertR06.e0_stable_m10_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m10_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m10_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m10_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m10_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m10_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false false true false true := by
  show 0 < base t k false - (0 + term t k false 1 + 0 + term t k false 3)
  have hc := cert_e0_stable_m10 t k ht hk0 hk1
  rw [link_e0_stable_m10 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m11_den t k ≠ 0) :
    base t k false - (term t k false 0 + term t k false 1 + 0 + term t k false 3) = poly CertR06.e0_stable_m11_num t k / poly CertR06.e0_stable_m11_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true false true CertR06.e0_stable_m11_num CertR06.e0_stable_m11_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m11_num t k ∧ 0 < poly CertR06.e0_stable_m11_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m11_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m11_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m11_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m11_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m11_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false true true false true := by
  show 0 < base t k false - (term t k false 0 + term t k false 1 + 0 + term t k false 3)
  have hc := cert_e0_stable_m11 t k ht hk0 hk1
  rw [link_e0_stable_m11 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m12_den t k ≠ 0) :
    base t k false - (0 + 0 + term t k false 2 + term t k false 3) = poly CertR06.e0_stable_m12_num t k / poly CertR06.e0_stable_m12_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false true true CertR06.e0_stable_m12_num CertR06.e0_stable_m12_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m12_num t k ∧ 0 < poly CertR06.e0_stable_m12_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m12_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m12_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m12_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m12_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m12_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false false false true true := by
  show 0 < base t k false - (0 + 0 + term t k false 2 + term t k false 3)
  have hc := cert_e0_stable_m12 t k ht hk0 hk1
  rw [link_e0_stable_m12 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m13_den t k ≠ 0) :
    base t k false - (term t k false 0 + 0 + term t k false 2 + term t k false 3) = poly CertR06.e0_stable_m13_num t k / poly CertR06.e0_stable_m13_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false true true CertR06.e0_stable_m13_num CertR06.e0_stable_m13_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m13_num t k ∧ 0 < poly CertR06.e0_stable_m13_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m13_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m13_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m13_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m13_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m13_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false true false true true := by
  show 0 < base t k false - (term t k false 0 + 0 + term t k false 2 + term t k false 3)
  have hc := cert_e0_stable_m13 t k ht hk0 hk1
  rw [link_e0_stable_m13 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m14_den t k ≠ 0) :
    base t k false - (0 + term t k false 1 + term t k false 2 + term t k false 3) = poly CertR06.e0_stable_m14_num t k / poly CertR06.e0_stable_m14_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true true true CertR06.e0_stable_m14_num CertR06.e0_stable_m14_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m14_num t k ∧ 0 < poly CertR06.e0_stable_m14_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m14_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m14_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m14_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m14_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m14_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false false true true true := by
  show 0 < base t k false - (0 + term t k false 1 + term t k false 2 + term t k false 3)
  have hc := cert_e0_stable_m14 t k ht hk0 hk1
  rw [link_e0_stable_m14 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
    (hden : poly CertR06.e0_stable_m15_den t k ≠ 0) :
    base t k false - (term t k false 0 + term t k false 1 + term t k false 2 + term t k false 3) = poly CertR06.e0_stable_m15_num t k / poly CertR06.e0_stable_m15_den t k := by
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true true true CertR06.e0_stable_m15_num CertR06.e0_stable_m15_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < poly CertR06.e0_stable_m15_num t k ∧ 0 < poly CertR06.e0_stable_m15_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e0_stable_m15_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m15_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m15_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 5 with h5 | h5
    · exact CertR06.e0_stable_m15_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e0_stable_m15_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5) :
    0 < exprB t k false true true true true := by
  show 0 < base t k false - (term t k false 0 + term t k false 1 + term t k false 2 + term t k false 3)
  have hc := cert_e0_stable_m15 t k ht hk0 hk1
  rw [link_e0_stable_m15 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_false (t k : ℚ) (ht : 0 ≤ t) (hk0 : 1 ≤ k) (hk1 : 2 * k ≤ 3 * t + 5)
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

theorem link_e1_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m00_den t k ≠ 0) :
    base t k true - (0 + 0 + 0 + 0) = poly CertR06.e1_stable_m00_num t k / poly CertR06.e1_stable_m00_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false false false false CertR06.e1_stable_m00_num CertR06.e1_stable_m00_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m00_num t k ∧ 0 < poly CertR06.e1_stable_m00_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m00_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m00_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m00_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m00_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m00_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true false false false false := by
  show 0 < base t k true - (0 + 0 + 0 + 0)
  have hc := cert_e1_stable_m00 t k ht hk0 hk1
  rw [link_e1_stable_m00 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m01_den t k ≠ 0) :
    base t k true - (term t k true 0 + 0 + 0 + 0) = poly CertR06.e1_stable_m01_num t k / poly CertR06.e1_stable_m01_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true false false false CertR06.e1_stable_m01_num CertR06.e1_stable_m01_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m01_num t k ∧ 0 < poly CertR06.e1_stable_m01_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m01_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m01_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m01_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m01_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m01_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true true false false false := by
  show 0 < base t k true - (term t k true 0 + 0 + 0 + 0)
  have hc := cert_e1_stable_m01 t k ht hk0 hk1
  rw [link_e1_stable_m01 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m02_den t k ≠ 0) :
    base t k true - (0 + term t k true 1 + 0 + 0) = poly CertR06.e1_stable_m02_num t k / poly CertR06.e1_stable_m02_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false true false false CertR06.e1_stable_m02_num CertR06.e1_stable_m02_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m02_num t k ∧ 0 < poly CertR06.e1_stable_m02_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m02_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m02_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m02_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m02_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m02_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true false true false false := by
  show 0 < base t k true - (0 + term t k true 1 + 0 + 0)
  have hc := cert_e1_stable_m02 t k ht hk0 hk1
  rw [link_e1_stable_m02 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m03_den t k ≠ 0) :
    base t k true - (term t k true 0 + term t k true 1 + 0 + 0) = poly CertR06.e1_stable_m03_num t k / poly CertR06.e1_stable_m03_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true true false false CertR06.e1_stable_m03_num CertR06.e1_stable_m03_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m03_num t k ∧ 0 < poly CertR06.e1_stable_m03_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m03_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m03_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m03_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m03_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m03_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true true true false false := by
  show 0 < base t k true - (term t k true 0 + term t k true 1 + 0 + 0)
  have hc := cert_e1_stable_m03 t k ht hk0 hk1
  rw [link_e1_stable_m03 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m04_den t k ≠ 0) :
    base t k true - (0 + 0 + term t k true 2 + 0) = poly CertR06.e1_stable_m04_num t k / poly CertR06.e1_stable_m04_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false false true false CertR06.e1_stable_m04_num CertR06.e1_stable_m04_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m04_num t k ∧ 0 < poly CertR06.e1_stable_m04_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m04_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m04_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m04_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m04_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m04_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true false false true false := by
  show 0 < base t k true - (0 + 0 + term t k true 2 + 0)
  have hc := cert_e1_stable_m04 t k ht hk0 hk1
  rw [link_e1_stable_m04 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m05_den t k ≠ 0) :
    base t k true - (term t k true 0 + 0 + term t k true 2 + 0) = poly CertR06.e1_stable_m05_num t k / poly CertR06.e1_stable_m05_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true false true false CertR06.e1_stable_m05_num CertR06.e1_stable_m05_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m05_num t k ∧ 0 < poly CertR06.e1_stable_m05_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m05_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m05_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m05_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m05_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m05_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true true false true false := by
  show 0 < base t k true - (term t k true 0 + 0 + term t k true 2 + 0)
  have hc := cert_e1_stable_m05 t k ht hk0 hk1
  rw [link_e1_stable_m05 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m06_den t k ≠ 0) :
    base t k true - (0 + term t k true 1 + term t k true 2 + 0) = poly CertR06.e1_stable_m06_num t k / poly CertR06.e1_stable_m06_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false true true false CertR06.e1_stable_m06_num CertR06.e1_stable_m06_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m06_num t k ∧ 0 < poly CertR06.e1_stable_m06_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m06_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m06_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m06_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m06_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m06_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true false true true false := by
  show 0 < base t k true - (0 + term t k true 1 + term t k true 2 + 0)
  have hc := cert_e1_stable_m06 t k ht hk0 hk1
  rw [link_e1_stable_m06 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m07_den t k ≠ 0) :
    base t k true - (term t k true 0 + term t k true 1 + term t k true 2 + 0) = poly CertR06.e1_stable_m07_num t k / poly CertR06.e1_stable_m07_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true true true false CertR06.e1_stable_m07_num CertR06.e1_stable_m07_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m07_num t k ∧ 0 < poly CertR06.e1_stable_m07_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m07_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m07_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m07_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m07_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m07_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true true true true false := by
  show 0 < base t k true - (term t k true 0 + term t k true 1 + term t k true 2 + 0)
  have hc := cert_e1_stable_m07 t k ht hk0 hk1
  rw [link_e1_stable_m07 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m08_den t k ≠ 0) :
    base t k true - (0 + 0 + 0 + term t k true 3) = poly CertR06.e1_stable_m08_num t k / poly CertR06.e1_stable_m08_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false false false true CertR06.e1_stable_m08_num CertR06.e1_stable_m08_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m08_num t k ∧ 0 < poly CertR06.e1_stable_m08_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m08_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m08_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m08_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m08_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m08_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true false false false true := by
  show 0 < base t k true - (0 + 0 + 0 + term t k true 3)
  have hc := cert_e1_stable_m08 t k ht hk0 hk1
  rw [link_e1_stable_m08 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m09_den t k ≠ 0) :
    base t k true - (term t k true 0 + 0 + 0 + term t k true 3) = poly CertR06.e1_stable_m09_num t k / poly CertR06.e1_stable_m09_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true false false true CertR06.e1_stable_m09_num CertR06.e1_stable_m09_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m09_num t k ∧ 0 < poly CertR06.e1_stable_m09_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m09_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m09_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m09_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m09_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m09_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true true false false true := by
  show 0 < base t k true - (term t k true 0 + 0 + 0 + term t k true 3)
  have hc := cert_e1_stable_m09 t k ht hk0 hk1
  rw [link_e1_stable_m09 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m10_den t k ≠ 0) :
    base t k true - (0 + term t k true 1 + 0 + term t k true 3) = poly CertR06.e1_stable_m10_num t k / poly CertR06.e1_stable_m10_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false true false true CertR06.e1_stable_m10_num CertR06.e1_stable_m10_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m10_num t k ∧ 0 < poly CertR06.e1_stable_m10_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m10_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m10_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m10_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m10_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m10_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true false true false true := by
  show 0 < base t k true - (0 + term t k true 1 + 0 + term t k true 3)
  have hc := cert_e1_stable_m10 t k ht hk0 hk1
  rw [link_e1_stable_m10 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m11_den t k ≠ 0) :
    base t k true - (term t k true 0 + term t k true 1 + 0 + term t k true 3) = poly CertR06.e1_stable_m11_num t k / poly CertR06.e1_stable_m11_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true true false true CertR06.e1_stable_m11_num CertR06.e1_stable_m11_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m11_num t k ∧ 0 < poly CertR06.e1_stable_m11_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m11_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m11_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m11_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m11_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m11_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true true true false true := by
  show 0 < base t k true - (term t k true 0 + term t k true 1 + 0 + term t k true 3)
  have hc := cert_e1_stable_m11 t k ht hk0 hk1
  rw [link_e1_stable_m11 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m12_den t k ≠ 0) :
    base t k true - (0 + 0 + term t k true 2 + term t k true 3) = poly CertR06.e1_stable_m12_num t k / poly CertR06.e1_stable_m12_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false false true true CertR06.e1_stable_m12_num CertR06.e1_stable_m12_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m12_num t k ∧ 0 < poly CertR06.e1_stable_m12_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m12_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m12_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m12_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m12_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m12_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true false false true true := by
  show 0 < base t k true - (0 + 0 + term t k true 2 + term t k true 3)
  have hc := cert_e1_stable_m12 t k ht hk0 hk1
  rw [link_e1_stable_m12 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m13_den t k ≠ 0) :
    base t k true - (term t k true 0 + 0 + term t k true 2 + term t k true 3) = poly CertR06.e1_stable_m13_num t k / poly CertR06.e1_stable_m13_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true false true true CertR06.e1_stable_m13_num CertR06.e1_stable_m13_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m13_num t k ∧ 0 < poly CertR06.e1_stable_m13_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m13_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m13_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m13_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m13_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m13_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true true false true true := by
  show 0 < base t k true - (term t k true 0 + 0 + term t k true 2 + term t k true 3)
  have hc := cert_e1_stable_m13 t k ht hk0 hk1
  rw [link_e1_stable_m13 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m14_den t k ≠ 0) :
    base t k true - (0 + term t k true 1 + term t k true 2 + term t k true 3) = poly CertR06.e1_stable_m14_num t k / poly CertR06.e1_stable_m14_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false true true true CertR06.e1_stable_m14_num CertR06.e1_stable_m14_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m14_num t k ∧ 0 < poly CertR06.e1_stable_m14_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m14_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m14_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m14_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m14_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m14_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true false true true true := by
  show 0 < base t k true - (0 + term t k true 1 + term t k true 2 + term t k true 3)
  have hc := cert_e1_stable_m14 t k ht hk0 hk1
  rw [link_e1_stable_m14 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (hden : poly CertR06.e1_stable_m15_den t k ≠ 0) :
    base t k true - (term t k true 0 + term t k true 1 + term t k true 2 + term t k true 3) = poly CertR06.e1_stable_m15_num t k / poly CertR06.e1_stable_m15_den t k := by
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true true true true CertR06.e1_stable_m15_num CertR06.e1_stable_m15_den ht ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < poly CertR06.e1_stable_m15_num t k ∧ 0 < poly CertR06.e1_stable_m15_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR06.e1_stable_m15_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
      (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m15_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m15_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 4 with h5 | h5
    · exact CertR06.e1_stable_m15_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR06.e1_stable_m15_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4) :
    0 < exprB t k true true true true true := by
  show 0 < base t k true - (term t k true 0 + term t k true 1 + term t k true 2 + term t k true 3)
  have hc := cert_e1_stable_m15 t k ht hk0 hk1
  rw [link_e1_stable_m15 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_true (t k : ℚ) (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk1 : 2 * k ≤ 3 * t + 4)
    (b₀ b₁ b₂ b₃ : Bool) : 0 < exprB t k true b₀ b₁ b₂ b₃ := by
  match b₀, b₁, b₂, b₃ with
  | false, false, false, false => exact pos_e1_stable_m00 t k ht hk0 hk1
  | true, false, false, false => exact pos_e1_stable_m01 t k ht hk0 hk1
  | false, true, false, false => exact pos_e1_stable_m02 t k ht hk0 hk1
  | true, true, false, false => exact pos_e1_stable_m03 t k ht hk0 hk1
  | false, false, true, false => exact pos_e1_stable_m04 t k ht hk0 hk1
  | true, false, true, false => exact pos_e1_stable_m05 t k ht hk0 hk1
  | false, true, true, false => exact pos_e1_stable_m06 t k ht hk0 hk1
  | true, true, true, false => exact pos_e1_stable_m07 t k ht hk0 hk1
  | false, false, false, true => exact pos_e1_stable_m08 t k ht hk0 hk1
  | true, false, false, true => exact pos_e1_stable_m09 t k ht hk0 hk1
  | false, true, false, true => exact pos_e1_stable_m10 t k ht hk0 hk1
  | true, true, false, true => exact pos_e1_stable_m11 t k ht hk0 hk1
  | false, false, true, true => exact pos_e1_stable_m12 t k ht hk0 hk1
  | true, false, true, true => exact pos_e1_stable_m13 t k ht hk0 hk1
  | false, true, true, true => exact pos_e1_stable_m14 t k ht hk0 hk1
  | true, true, true, true => exact pos_e1_stable_m15 t k ht hk0 hk1

end Tuza32.Margin.R6

end
