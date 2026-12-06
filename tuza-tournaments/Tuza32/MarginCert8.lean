module

public import Tuza32.MarginLink
public import Tuza32.CertR08

@[expose] public section

/-!
# Tuza 32, `n ≡ 8 (mod 12)`: the margin expressions and their certificates

Generated coefficient certificates. `n = 12t + 20`, `d = 3t + 3` dipoles, one tripole (`p = 3` special pairs),
`m = 6t + 9`, `a = 2d + 2κ + e` (`k = κ`, `e` the parity of `a`). `WW t k e i` are the exact
state-averaged type weights for residue 8 (closed form over the
common denominator `WDen`); Margin8Weights.lean proves they are the design's weights.
`exprB` is the weak-duality certificate; `link_*` equates it to the CertR08 ratio
(`margin_link`: one kernel-checked coefficient identity, MarginLink.lean); `cert_*` covers `t ≥ 3` with `κ = 2` (fixed) or `3 ≤ κ ≤ kmax(t)` (stable).
-/

open Finset Tuza32.Cert

noncomputable section

namespace Tuza32.Margin.R8

/-- `a = 2d + 2κ + e` with `d = 3t + 3`. -/
def aa (t k : ℚ) : Bool → ℚ
  | false => 6 * t + 6 + 2 * k
  | true => 6 * t + 7 + 2 * k
/-- `b = 2m + 1 - a`. -/
def bb (t k : ℚ) : Bool → ℚ
  | false => 6 * t + 13 - 2 * k
  | true => 6 * t + 12 - 2 * k
def mm (t : ℚ) : ℚ := 6 * t + 9
/-- `C(2m+1, 3)`. -/
def Ntot (t : ℚ) : ℚ := (12 * t + 19) * (12 * t + 18) * (12 * t + 17) / 6
/-- `ρ = |B| / C(2m+1,3)`, `|B| = 24t² + 70t + 51`. -/
def rho (t : ℚ) : ℚ := (24 * t ^ 2 + 70 * t + 51) / Ntot t
def LL (t k : ℚ) (e : Bool) : ℚ :=
  (2 * mm t + 1) * mm t * (mm t - 1) / 2 + (2 * mm t + 1) * (aa t k e - mm t - 1) ^ 2 / 2
def gg (t : ℚ) : ℚ := mm t * (mm t + 1) / 2
def base (t k : ℚ) (e : Bool) : ℚ := mm t + rho t * LL t k e - (gg t - 1)
def NN (t k : ℚ) (e : Bool) : ℕ → ℚ
  | 0 => bb t k e * (bb t k e - 1) * (bb t k e - 2) / 6
  | 1 => aa t k e * bb t k e * (bb t k e - 1) / 2
  | 2 => aa t k e * (aa t k e - 1) * bb t k e / 2
  | _ => aa t k e * (aa t k e - 1) * (aa t k e - 2) / 6
def UU (t k : ℚ) (e : Bool) : ℕ → ℚ
  | 0 => (bb t k e + 1) / (4 * (bb t k e - 2))
  | 1 => bb t k e / (2 * (bb t k e - 1))
  | 2 => aa t k e / (2 * (aa t k e - 1))
  | _ => (aa t k e + 1) / (4 * (aa t k e - 2))
/-- Common denominator `8 D3(d) (3d - κ + 5)`. -/
def WDen (t k : ℚ) : ℚ := 8 * ((3 * t + 3) * (3 * t + 2) * (3 * t + 1)) * (9 * t + 14 - k)

def WP_e0_0 (t k : ℚ) : ℚ :=
  24*k^4*t^2 + 22*k^4*t + 4*k^4 - 432*k^3*t^3 - 1128*k^3*t^2 - 752*k^3*t - 132*k^3 + 2592*k^2*t^4 + 11340*k^2*t^3 + 16428*k^2*t^2 + 8798*k^2*t + 1448*k^2 - 6480*k*t^5 - 39960*k*t^4 - 91728*k*t^3 - 95340*k*t^2 - 43096*k*t - 6600*k + 5832*t^6 + 46494*t^5 + 147312*t^4 + 234162*t^3 + 192936*t^2 + 75840*t + 10800
def WP_e0_1 (t k : ℚ) : ℚ :=
  -72*k^4*t^2 - 66*k^4*t - 12*k^4 + 864*k^3*t^3 + 2520*k^3*t^2 + 1728*k^3*t + 300*k^3 - 1296*k^2*t^4 - 9828*k^2*t^3 - 18900*k^2*t^2 - 11226*k^2*t - 1848*k^2 - 7776*k*t^5 - 33048*k*t^4 - 43200*k*t^3 - 16668*k*t^2 - 312*k*t + 216*k + 17496*t^6 + 124902*t^5 + 347328*t^4 + 476010*t^3 + 337032*t^2 + 118080*t + 15984
def WP_e0_2 (t k : ℚ) : ℚ :=
  72*k^4*t^2 + 66*k^4*t + 12*k^4 - 432*k^3*t^3 - 1656*k^3*t^2 - 1200*k^3*t - 204*k^3 - 2592*k^2*t^4 - 5724*k^2*t^3 - 1404*k^2*t^2 + 858*k^2*t + 120*k^2 + 3888*k*t^5 + 29160*k*t^4 + 63288*k*t^3 + 54684*k*t^2 + 22032*k*t + 3576*k + 17496*t^6 + 104490*t^5 + 241704*t^4 + 281286*t^3 + 175968*t^2 + 54432*t + 6192
def WP_e0_3 (t k : ℚ) : ℚ :=
  -24*k^4*t^2 - 22*k^4*t - 4*k^4 + 264*k^3*t^2 + 224*k^3*t + 36*k^3 + 1296*k^2*t^4 + 4212*k^2*t^3 + 3876*k^2*t^2 + 1570*k^2*t + 280*k^2 + 5184*k*t^5 + 18360*k*t^4 + 24048*k*t^3 + 15660*k*t^2 + 4552*k*t + 360*k + 5832*t^6 + 26082*t^5 + 48816*t^4 + 49806*t^3 + 28776*t^2 + 9216*t + 1296
def WP_e1_0 (t k : ℚ) : ℚ :=
  24*k^4*t^2 + 22*k^4*t + 4*k^4 - 432*k^3*t^3 - 1092*k^3*t^2 - 722*k^3*t - 126*k^3 + 2592*k^2*t^4 + 10800*k^2*t^3 + 15078*k^2*t^2 + 7922*k^2*t + 1286*k^2 - 6480*k*t^5 - 37692*k*t^4 - 82062*k*t^3 - 81642*k*t^2 - 35812*k*t - 5364*k + 5832*t^6 + 43578*t^5 + 129654*t^4 + 194310*t^3 + 152022*t^2 + 57372*t + 7920
def WP_e1_1 (t k : ℚ) : ℚ :=
  -72*k^4*t^2 - 66*k^4*t - 12*k^4 + 864*k^3*t^3 + 2412*k^3*t^2 + 1638*k^3*t + 282*k^3 - 1296*k^2*t^4 - 8640*k^2*t^3 - 15714*k^2*t^2 - 9126*k^2*t - 1458*k^2 - 7776*k*t^5 - 34668*k*t^4 - 53190*k*t^3 - 34146*k*t^2 - 10452*k*t - 1572*k + 17496*t^6 + 121986*t^5 + 335502*t^4 + 462078*t^3 + 333918*t^2 + 119916*t + 16560
def WP_e1_2 (t k : ℚ) : ℚ :=
  72*k^4*t^2 + 66*k^4*t + 12*k^4 - 432*k^3*t^3 - 1548*k^3*t^2 - 1110*k^3*t - 186*k^3 - 2592*k^2*t^4 - 6480*k^2*t^3 - 3726*k^2*t^2 - 714*k^2*t - 174*k^2 + 3888*k*t^5 + 26892*k*t^4 + 58806*k*t^3 + 54018*k*t^2 + 23124*k*t + 3876*k + 17496*t^6 + 107406*t^5 + 259362*t^4 + 315954*t^3 + 204354*t^2 + 64980*t + 7632
def WP_e1_3 (t k : ℚ) : ℚ :=
  -24*k^4*t^2 - 22*k^4*t - 4*k^4 + 228*k^3*t^2 + 194*k^3*t + 30*k^3 + 1296*k^2*t^4 + 4320*k^2*t^3 + 4362*k^2*t^2 + 1918*k^2*t + 346*k^2 + 5184*k*t^5 + 19980*k*t^4 + 28854*k*t^3 + 20106*k*t^2 + 6316*k*t + 612*k + 5832*t^6 + 28998*t^5 + 60642*t^4 + 68922*t^3 + 44418*t^2 + 15300*t + 2160

/-- The numerators of the weights. -/
def WP (t k : ℚ) : Bool → ℕ → ℚ
  | false, 0 => WP_e0_0 t k
  | false, 1 => WP_e0_1 t k
  | false, 2 => WP_e0_2 t k
  | false, _ => WP_e0_3 t k
  | true, 0 => WP_e1_0 t k
  | true, 1 => WP_e1_1 t k
  | true, 2 => WP_e1_2 t k
  | true, _ => WP_e1_3 t k
def WW (t k : ℚ) (e : Bool) (i : ℕ) : ℚ := WP t k e i / WDen t k
def eps (t k : ℚ) (e : Bool) (i : ℕ) : ℚ := WW t k e i - rho t * NN t k e i
def term (t k : ℚ) (e : Bool) (i : ℕ) : ℚ := eps t k e i * UU t k e i
def exprB (t k : ℚ) (e b₀ b₁ b₂ b₃ : Bool) : ℚ :=
  base t k e - ((if b₀ then term t k e 0 else 0) + (if b₁ then term t k e 1 else 0) +
    (if b₂ then term t k e 2 else 0) + (if b₃ then term t k e 3 else 0))

lemma WDen_ne (t k : ℚ) (ht : 0 ≤ t) (hk : k < 9 * t + 14) : WDen t k ≠ 0 := by
  unfold WDen
  have h1 : (0 : ℚ) < 3 * t + 3 := by linarith
  have h2 : (0 : ℚ) < 3 * t + 2 := by linarith
  have h3 : (0 : ℚ) < 3 * t + 1 := by linarith
  have h4 : (0 : ℚ) < 9 * t + 14 - k := by linarith
  positivity

lemma Ntot_pos (t : ℚ) (ht : 0 ≤ t) : 0 < Ntot t := by
  unfold Ntot
  have h1 : (0 : ℚ) < 12 * t + 19 := by linarith
  have h2 : (0 : ℚ) < 12 * t + 18 := by linarith
  have h3 : (0 : ℚ) < 12 * t + 17 := by linarith
  positivity

lemma rho_nonneg (t : ℚ) (ht : 0 ≤ t) : 0 ≤ rho t := by
  unfold rho
  have := Ntot_pos t ht
  have : (0 : ℚ) ≤ 24 * t ^ 2 + 70 * t + 51 := by positivity
  positivity

theorem sumW (t k : ℚ) (e : Bool) (ht : 0 ≤ t) (hk : k < 9 * t + 14) :
    ∑ i ∈ range 4, WW t k e i = rho t * ∑ i ∈ range 4, NN t k e i := by
  have hX := WDen_ne t k ht hk
  have hN := (Ntot_pos t ht).ne'
  cases e <;>
  · simp only [sum_range_succ, sum_range_zero, zero_add, WW, NN, rho, WP]
    generalize hX' : WDen t k = X at hX ⊢
    generalize hZ : Ntot t = Z at hN ⊢
    field_simp
    subst hX' hZ
    simp only [aa, bb, WDen, Ntot, WP_e0_0, WP_e0_1, WP_e0_2, WP_e0_3, WP_e1_0, WP_e1_1, WP_e1_2,
      WP_e1_3]
    ring

theorem exprB_eq (t k : ℚ) (e : Bool) :
    base t k e - ∑ i ∈ range 4, (if 0 < eps t k e i then eps t k e i * UU t k e i else 0) =
      exprB t k e (decide (0 < eps t k e 0)) (decide (0 < eps t k e 1)) (decide (0 < eps t k e 2))
        (decide (0 < eps t k e 3)) := by
  simp only [exprB, term, sum_range_succ, sum_range_zero, zero_add, decide_eq_true_eq]

/-! ### Links by coefficient arithmetic (`margin_link`, MarginLink.lean) -/

def lA : Bool → BP
  | false => [[6, 6], [2]]
  | true => [[7, 6], [2]]
def lB : Bool → BP
  | false => [[13, 6], [-2]]
  | true => [[12, 6], [-2]]
def lM : BP := [[9, 6]]
def lRN : BP := [[306, 420, 144]]
def lRD : BP := [[5814, 11652, 7776, 1728]]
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
def lWD : BP := [[672, 4128, 8424, 6912, 1944], [-48, -264, -432, -216]]
def lW : Bool → ℕ → BP
  | false, 0 => [[10800, 75840, 192936, 234162, 147312, 46494, 5832], [-6600, -43096, -95340, -91728, -39960, -6480], [1448, 8798, 16428, 11340, 2592], [-132, -752, -1128, -432], [4, 22, 24]]
  | false, 1 => [[15984, 118080, 337032, 476010, 347328, 124902, 17496], [216, -312, -16668, -43200, -33048, -7776], [-1848, -11226, -18900, -9828, -1296], [300, 1728, 2520, 864], [-12, -66, -72]]
  | false, 2 => [[6192, 54432, 175968, 281286, 241704, 104490, 17496], [3576, 22032, 54684, 63288, 29160, 3888], [120, 858, -1404, -5724, -2592], [-204, -1200, -1656, -432], [12, 66, 72]]
  | false, 3 => [[1296, 9216, 28776, 49806, 48816, 26082, 5832], [360, 4552, 15660, 24048, 18360, 5184], [280, 1570, 3876, 4212, 1296], [36, 224, 264], [-4, -22, -24]]
  | true, 0 => [[7920, 57372, 152022, 194310, 129654, 43578, 5832], [-5364, -35812, -81642, -82062, -37692, -6480], [1286, 7922, 15078, 10800, 2592], [-126, -722, -1092, -432], [4, 22, 24]]
  | true, 1 => [[16560, 119916, 333918, 462078, 335502, 121986, 17496], [-1572, -10452, -34146, -53190, -34668, -7776], [-1458, -9126, -15714, -8640, -1296], [282, 1638, 2412, 864], [-12, -66, -72]]
  | true, 2 => [[7632, 64980, 204354, 315954, 259362, 107406, 17496], [3876, 23124, 54018, 58806, 26892, 3888], [-174, -714, -3726, -6480, -2592], [-186, -1110, -1548, -432], [12, 66, 72]]
  | true, 3 => [[2160, 15300, 44418, 68922, 60642, 28998, 5832], [612, 6316, 20106, 28854, 19980, 5184], [346, 1918, 4362, 4320, 1296], [30, 194, 228], [-4, -22, -24]]
  | _, _ => []
theorem WD_poly (t k : ℚ) : poly lWD t k = WDen t k := by
  simp only [lWD, WDen, poly, uni, ev]; push_cast; ring
theorem W_poly_0_0 (t k : ℚ) :
    WW t k false 0 = poly (lW false 0) t k / poly lWD t k := by
  show WP_e0_0 t k / WDen t k = _
  congr 1 <;> (simp only [WP_e0_0, WDen, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_0_1 (t k : ℚ) :
    WW t k false 1 = poly (lW false 1) t k / poly lWD t k := by
  show WP_e0_1 t k / WDen t k = _
  congr 1 <;> (simp only [WP_e0_1, WDen, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_0_2 (t k : ℚ) :
    WW t k false 2 = poly (lW false 2) t k / poly lWD t k := by
  show WP_e0_2 t k / WDen t k = _
  congr 1 <;> (simp only [WP_e0_2, WDen, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_0_3 (t k : ℚ) :
    WW t k false 3 = poly (lW false 3) t k / poly lWD t k := by
  show WP_e0_3 t k / WDen t k = _
  congr 1 <;> (simp only [WP_e0_3, WDen, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_1_0 (t k : ℚ) :
    WW t k true 0 = poly (lW true 0) t k / poly lWD t k := by
  show WP_e1_0 t k / WDen t k = _
  congr 1 <;> (simp only [WP_e1_0, WDen, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_1_1 (t k : ℚ) :
    WW t k true 1 = poly (lW true 1) t k / poly lWD t k := by
  show WP_e1_1 t k / WDen t k = _
  congr 1 <;> (simp only [WP_e1_1, WDen, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_1_2 (t k : ℚ) :
    WW t k true 2 = poly (lW true 2) t k / poly lWD t k := by
  show WP_e1_2 t k / WDen t k = _
  congr 1 <;> (simp only [WP_e1_2, WDen, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_1_3 (t k : ℚ) :
    WW t k true 3 = poly (lW true 3) t k / poly lWD t k := by
  show WP_e1_3 t k / WDen t k = _
  congr 1 <;> (simp only [WP_e1_3, WDen, lW, lWD, poly, uni, ev]; push_cast; ring)
def dat (e : Bool) : MData := ⟨lA e, lB e, lM, lRN, lRD, lWD, lW e 0, lW e 1, lW e 2, lW e 3⟩

theorem link0 (t k : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : BP) (hN : Ntot t ≠ 0) (hX : WDen t k ≠ 0)
    (ha1 : aa t k false - 1 ≠ 0) (ha2 : aa t k false - 2 ≠ 0) (hb1 : bb t k false - 1 ≠ 0)
    (hb2 : bb t k false - 2 ≠ 0) (hden : poly den t k ≠ 0)
    (hc : marginCheck (dat false) b₀ b₁ b₂ b₃ num den = true) :
    exprB t k false b₀ b₁ b₂ b₃ = poly num t k / poly den t k := by
  have hg : exprB t k false b₀ b₁ b₂ b₃ = gExpr (aa t k false) (bb t k false) (mm t) (rho t)
      (WW t k false 0) (WW t k false 1) (WW t k false 2) (WW t k false 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t k, rho_poly t k, W_poly_0_0 t k, W_poly_0_1 t k, W_poly_0_2 t k, W_poly_0_3 t k]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t k ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t k ≠ 0 := by rw [WD_poly]; exact hX
  exact margin_link (dat false) t k b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2 hb1 hb2 hden hc

theorem link1 (t k : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : BP) (hN : Ntot t ≠ 0) (hX : WDen t k ≠ 0)
    (ha1 : aa t k true - 1 ≠ 0) (ha2 : aa t k true - 2 ≠ 0) (hb1 : bb t k true - 1 ≠ 0)
    (hb2 : bb t k true - 2 ≠ 0) (hden : poly den t k ≠ 0)
    (hc : marginCheck (dat true) b₀ b₁ b₂ b₃ num den = true) :
    exprB t k true b₀ b₁ b₂ b₃ = poly num t k / poly den t k := by
  have hg : exprB t k true b₀ b₁ b₂ b₃ = gExpr (aa t k true) (bb t k true) (mm t) (rho t)
      (WW t k true 0) (WW t k true 1) (WW t k true 2) (WW t k true 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t k, rho_poly t k, W_poly_1_0 t k, W_poly_1_1 t k, W_poly_1_2 t k, W_poly_1_3 t k]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t k ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t k ≠ 0 := by rw [WD_poly]; exact hX
  exact margin_link (dat true) t k b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2 hb1 hb2 hden hc

theorem linkK0 (t : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : List ℤ) (hN : Ntot t ≠ 0) (hX : WDen t 2 ≠ 0)
    (ha1 : aa t 2 false - 1 ≠ 0) (ha2 : aa t 2 false - 2 ≠ 0) (hb1 : bb t 2 false - 1 ≠ 0)
    (hb2 : bb t 2 false - 2 ≠ 0) (hden : uni den t ≠ 0)
    (hc : marginCheck ((dat false).at 2) b₀ b₁ b₂ b₃ [num] [den] = true) :
    exprB t 2 false b₀ b₁ b₂ b₃ = uni num t / uni den t := by
  have hg : exprB t 2 false b₀ b₁ b₂ b₃ = gExpr (aa t 2 false) (bb t 2 false) (mm t) (rho t)
      (WW t 2 false 0) (WW t 2 false 1) (WW t 2 false 2) (WW t 2 false 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t 2, rho_poly t 2, W_poly_0_0 t 2, W_poly_0_1 t 2, W_poly_0_2 t 2, W_poly_0_3 t 2]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t 2 ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t 2 ≠ 0 := by rw [WD_poly]; exact hX
  exact margin_link_at (dat false) 2 t 2 (by norm_num) b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2
    hb1 hb2 hden hc

theorem linkK1 (t : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : List ℤ) (hN : Ntot t ≠ 0) (hX : WDen t 2 ≠ 0)
    (ha1 : aa t 2 true - 1 ≠ 0) (ha2 : aa t 2 true - 2 ≠ 0) (hb1 : bb t 2 true - 1 ≠ 0)
    (hb2 : bb t 2 true - 2 ≠ 0) (hden : uni den t ≠ 0)
    (hc : marginCheck ((dat true).at 2) b₀ b₁ b₂ b₃ [num] [den] = true) :
    exprB t 2 true b₀ b₁ b₂ b₃ = uni num t / uni den t := by
  have hg : exprB t 2 true b₀ b₁ b₂ b₃ = gExpr (aa t 2 true) (bb t 2 true) (mm t) (rho t)
      (WW t 2 true 0) (WW t 2 true 1) (WW t 2 true 2) (WW t 2 true 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t 2, rho_poly t 2, W_poly_1_0 t 2, W_poly_1_1 t 2, W_poly_1_2 t 2, W_poly_1_3 t 2]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t 2 ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t 2 ≠ 0 := by rw [WD_poly]; exact hX
  exact margin_link_at (dat true) 2 t 2 (by norm_num) b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2
    hb1 hb2 hden hc

theorem link_e0_k2_m00 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m00_den t ≠ 0) :
    base t 2 false - (0 + 0 + 0 + 0) = uni CertR08.e0_k2_m00_num t / uni CertR08.e0_k2_m00_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false false false false CertR08.e0_k2_m00_num CertR08.e0_k2_m00_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m00 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false false false false false := by
  show 0 < base t 2 false - (0 + 0 + 0 + 0)
  have hc := CertR08.e0_k2_m00_ray t ht
  rw [link_e0_k2_m00 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m01 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m01_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + 0 + 0 + 0) = uni CertR08.e0_k2_m01_num t / uni CertR08.e0_k2_m01_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true false false false CertR08.e0_k2_m01_num CertR08.e0_k2_m01_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m01 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false true false false false := by
  show 0 < base t 2 false - (term t 2 false 0 + 0 + 0 + 0)
  have hc := CertR08.e0_k2_m01_ray t ht
  rw [link_e0_k2_m01 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m02 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m02_den t ≠ 0) :
    base t 2 false - (0 + term t 2 false 1 + 0 + 0) = uni CertR08.e0_k2_m02_num t / uni CertR08.e0_k2_m02_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false true false false CertR08.e0_k2_m02_num CertR08.e0_k2_m02_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m02 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false false true false false := by
  show 0 < base t 2 false - (0 + term t 2 false 1 + 0 + 0)
  have hc := CertR08.e0_k2_m02_ray t ht
  rw [link_e0_k2_m02 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m03 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m03_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + term t 2 false 1 + 0 + 0) = uni CertR08.e0_k2_m03_num t / uni CertR08.e0_k2_m03_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true true false false CertR08.e0_k2_m03_num CertR08.e0_k2_m03_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m03 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false true true false false := by
  show 0 < base t 2 false - (term t 2 false 0 + term t 2 false 1 + 0 + 0)
  have hc := CertR08.e0_k2_m03_ray t ht
  rw [link_e0_k2_m03 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m04 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m04_den t ≠ 0) :
    base t 2 false - (0 + 0 + term t 2 false 2 + 0) = uni CertR08.e0_k2_m04_num t / uni CertR08.e0_k2_m04_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false false true false CertR08.e0_k2_m04_num CertR08.e0_k2_m04_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m04 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false false false true false := by
  show 0 < base t 2 false - (0 + 0 + term t 2 false 2 + 0)
  have hc := CertR08.e0_k2_m04_ray t ht
  rw [link_e0_k2_m04 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m05 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m05_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + 0 + term t 2 false 2 + 0) = uni CertR08.e0_k2_m05_num t / uni CertR08.e0_k2_m05_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true false true false CertR08.e0_k2_m05_num CertR08.e0_k2_m05_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m05 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false true false true false := by
  show 0 < base t 2 false - (term t 2 false 0 + 0 + term t 2 false 2 + 0)
  have hc := CertR08.e0_k2_m05_ray t ht
  rw [link_e0_k2_m05 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m06 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m06_den t ≠ 0) :
    base t 2 false - (0 + term t 2 false 1 + term t 2 false 2 + 0) = uni CertR08.e0_k2_m06_num t / uni CertR08.e0_k2_m06_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false true true false CertR08.e0_k2_m06_num CertR08.e0_k2_m06_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m06 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false false true true false := by
  show 0 < base t 2 false - (0 + term t 2 false 1 + term t 2 false 2 + 0)
  have hc := CertR08.e0_k2_m06_ray t ht
  rw [link_e0_k2_m06 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m07 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m07_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + term t 2 false 1 + term t 2 false 2 + 0) = uni CertR08.e0_k2_m07_num t / uni CertR08.e0_k2_m07_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true true true false CertR08.e0_k2_m07_num CertR08.e0_k2_m07_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m07 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false true true true false := by
  show 0 < base t 2 false - (term t 2 false 0 + term t 2 false 1 + term t 2 false 2 + 0)
  have hc := CertR08.e0_k2_m07_ray t ht
  rw [link_e0_k2_m07 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m08 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m08_den t ≠ 0) :
    base t 2 false - (0 + 0 + 0 + term t 2 false 3) = uni CertR08.e0_k2_m08_num t / uni CertR08.e0_k2_m08_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false false false true CertR08.e0_k2_m08_num CertR08.e0_k2_m08_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m08 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false false false false true := by
  show 0 < base t 2 false - (0 + 0 + 0 + term t 2 false 3)
  have hc := CertR08.e0_k2_m08_ray t ht
  rw [link_e0_k2_m08 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m09 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m09_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + 0 + 0 + term t 2 false 3) = uni CertR08.e0_k2_m09_num t / uni CertR08.e0_k2_m09_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true false false true CertR08.e0_k2_m09_num CertR08.e0_k2_m09_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m09 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false true false false true := by
  show 0 < base t 2 false - (term t 2 false 0 + 0 + 0 + term t 2 false 3)
  have hc := CertR08.e0_k2_m09_ray t ht
  rw [link_e0_k2_m09 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m10 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m10_den t ≠ 0) :
    base t 2 false - (0 + term t 2 false 1 + 0 + term t 2 false 3) = uni CertR08.e0_k2_m10_num t / uni CertR08.e0_k2_m10_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false true false true CertR08.e0_k2_m10_num CertR08.e0_k2_m10_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m10 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false false true false true := by
  show 0 < base t 2 false - (0 + term t 2 false 1 + 0 + term t 2 false 3)
  have hc := CertR08.e0_k2_m10_ray t ht
  rw [link_e0_k2_m10 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m11 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m11_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + term t 2 false 1 + 0 + term t 2 false 3) = uni CertR08.e0_k2_m11_num t / uni CertR08.e0_k2_m11_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true true false true CertR08.e0_k2_m11_num CertR08.e0_k2_m11_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m11 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false true true false true := by
  show 0 < base t 2 false - (term t 2 false 0 + term t 2 false 1 + 0 + term t 2 false 3)
  have hc := CertR08.e0_k2_m11_ray t ht
  rw [link_e0_k2_m11 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m12 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m12_den t ≠ 0) :
    base t 2 false - (0 + 0 + term t 2 false 2 + term t 2 false 3) = uni CertR08.e0_k2_m12_num t / uni CertR08.e0_k2_m12_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false false true true CertR08.e0_k2_m12_num CertR08.e0_k2_m12_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m12 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false false false true true := by
  show 0 < base t 2 false - (0 + 0 + term t 2 false 2 + term t 2 false 3)
  have hc := CertR08.e0_k2_m12_ray t ht
  rw [link_e0_k2_m12 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m13 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m13_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + 0 + term t 2 false 2 + term t 2 false 3) = uni CertR08.e0_k2_m13_num t / uni CertR08.e0_k2_m13_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true false true true CertR08.e0_k2_m13_num CertR08.e0_k2_m13_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m13 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false true false true true := by
  show 0 < base t 2 false - (term t 2 false 0 + 0 + term t 2 false 2 + term t 2 false 3)
  have hc := CertR08.e0_k2_m13_ray t ht
  rw [link_e0_k2_m13 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m14 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m14_den t ≠ 0) :
    base t 2 false - (0 + term t 2 false 1 + term t 2 false 2 + term t 2 false 3) = uni CertR08.e0_k2_m14_num t / uni CertR08.e0_k2_m14_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t false true true true CertR08.e0_k2_m14_num CertR08.e0_k2_m14_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m14 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false false true true true := by
  show 0 < base t 2 false - (0 + term t 2 false 1 + term t 2 false 2 + term t 2 false 3)
  have hc := CertR08.e0_k2_m14_ray t ht
  rw [link_e0_k2_m14 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k2_m15 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e0_k2_m15_den t ≠ 0) :
    base t 2 false - (term t 2 false 0 + term t 2 false 1 + term t 2 false 2 + term t 2 false 3) = uni CertR08.e0_k2_m15_num t / uni CertR08.e0_k2_m15_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK0 t true true true true CertR08.e0_k2_m15_num CertR08.e0_k2_m15_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e0_k2_m15 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 false true true true true := by
  show 0 < base t 2 false - (term t 2 false 0 + term t 2 false 1 + term t 2 false 2 + term t 2 false 3)
  have hc := CertR08.e0_k2_m15_ray t ht
  rw [link_e0_k2_m15 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_false_k2 (t : ℚ) (ht : 3 ≤ t) (b₀ b₁ b₂ b₃ : Bool) :
    0 < exprB t 2 false b₀ b₁ b₂ b₃ := by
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

theorem link_e0_stable_m00 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m00_den t k ≠ 0) :
    base t k false - (0 + 0 + 0 + 0) = poly CertR08.e0_stable_m00_num t k / poly CertR08.e0_stable_m00_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false false false CertR08.e0_stable_m00_num CertR08.e0_stable_m00_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m00 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m00_num t k ∧ 0 < poly CertR08.e0_stable_m00_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m00_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m00_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m00_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m00_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m00 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false false false false false := by
  show 0 < base t k false - (0 + 0 + 0 + 0)
  have hc := cert_e0_stable_m00 t k ht hk0 hk1
  rw [link_e0_stable_m00 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m01 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m01_den t k ≠ 0) :
    base t k false - (term t k false 0 + 0 + 0 + 0) = poly CertR08.e0_stable_m01_num t k / poly CertR08.e0_stable_m01_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false false false CertR08.e0_stable_m01_num CertR08.e0_stable_m01_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m01 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m01_num t k ∧ 0 < poly CertR08.e0_stable_m01_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m01_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m01_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m01_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m01_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m01 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false true false false false := by
  show 0 < base t k false - (term t k false 0 + 0 + 0 + 0)
  have hc := cert_e0_stable_m01 t k ht hk0 hk1
  rw [link_e0_stable_m01 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m02 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m02_den t k ≠ 0) :
    base t k false - (0 + term t k false 1 + 0 + 0) = poly CertR08.e0_stable_m02_num t k / poly CertR08.e0_stable_m02_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true false false CertR08.e0_stable_m02_num CertR08.e0_stable_m02_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m02 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m02_num t k ∧ 0 < poly CertR08.e0_stable_m02_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m02_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m02_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m02_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m02_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m02 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false false true false false := by
  show 0 < base t k false - (0 + term t k false 1 + 0 + 0)
  have hc := cert_e0_stable_m02 t k ht hk0 hk1
  rw [link_e0_stable_m02 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m03 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m03_den t k ≠ 0) :
    base t k false - (term t k false 0 + term t k false 1 + 0 + 0) = poly CertR08.e0_stable_m03_num t k / poly CertR08.e0_stable_m03_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true false false CertR08.e0_stable_m03_num CertR08.e0_stable_m03_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m03 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m03_num t k ∧ 0 < poly CertR08.e0_stable_m03_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m03_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m03_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m03_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m03_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m03 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false true true false false := by
  show 0 < base t k false - (term t k false 0 + term t k false 1 + 0 + 0)
  have hc := cert_e0_stable_m03 t k ht hk0 hk1
  rw [link_e0_stable_m03 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m04 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m04_den t k ≠ 0) :
    base t k false - (0 + 0 + term t k false 2 + 0) = poly CertR08.e0_stable_m04_num t k / poly CertR08.e0_stable_m04_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false true false CertR08.e0_stable_m04_num CertR08.e0_stable_m04_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m04 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m04_num t k ∧ 0 < poly CertR08.e0_stable_m04_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m04_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m04_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m04_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m04_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m04 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false false false true false := by
  show 0 < base t k false - (0 + 0 + term t k false 2 + 0)
  have hc := cert_e0_stable_m04 t k ht hk0 hk1
  rw [link_e0_stable_m04 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m05 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m05_den t k ≠ 0) :
    base t k false - (term t k false 0 + 0 + term t k false 2 + 0) = poly CertR08.e0_stable_m05_num t k / poly CertR08.e0_stable_m05_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false true false CertR08.e0_stable_m05_num CertR08.e0_stable_m05_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m05 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m05_num t k ∧ 0 < poly CertR08.e0_stable_m05_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m05_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m05_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m05_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m05_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m05 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false true false true false := by
  show 0 < base t k false - (term t k false 0 + 0 + term t k false 2 + 0)
  have hc := cert_e0_stable_m05 t k ht hk0 hk1
  rw [link_e0_stable_m05 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m06 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m06_den t k ≠ 0) :
    base t k false - (0 + term t k false 1 + term t k false 2 + 0) = poly CertR08.e0_stable_m06_num t k / poly CertR08.e0_stable_m06_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true true false CertR08.e0_stable_m06_num CertR08.e0_stable_m06_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m06 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m06_num t k ∧ 0 < poly CertR08.e0_stable_m06_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m06_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m06_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m06_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m06_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m06 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false false true true false := by
  show 0 < base t k false - (0 + term t k false 1 + term t k false 2 + 0)
  have hc := cert_e0_stable_m06 t k ht hk0 hk1
  rw [link_e0_stable_m06 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m07 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m07_den t k ≠ 0) :
    base t k false - (term t k false 0 + term t k false 1 + term t k false 2 + 0) = poly CertR08.e0_stable_m07_num t k / poly CertR08.e0_stable_m07_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true true false CertR08.e0_stable_m07_num CertR08.e0_stable_m07_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m07 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m07_num t k ∧ 0 < poly CertR08.e0_stable_m07_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m07_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m07_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m07_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m07_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m07 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false true true true false := by
  show 0 < base t k false - (term t k false 0 + term t k false 1 + term t k false 2 + 0)
  have hc := cert_e0_stable_m07 t k ht hk0 hk1
  rw [link_e0_stable_m07 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m08 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m08_den t k ≠ 0) :
    base t k false - (0 + 0 + 0 + term t k false 3) = poly CertR08.e0_stable_m08_num t k / poly CertR08.e0_stable_m08_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false false true CertR08.e0_stable_m08_num CertR08.e0_stable_m08_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m08 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m08_num t k ∧ 0 < poly CertR08.e0_stable_m08_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m08_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m08_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m08_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m08_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m08 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false false false false true := by
  show 0 < base t k false - (0 + 0 + 0 + term t k false 3)
  have hc := cert_e0_stable_m08 t k ht hk0 hk1
  rw [link_e0_stable_m08 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m09 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m09_den t k ≠ 0) :
    base t k false - (term t k false 0 + 0 + 0 + term t k false 3) = poly CertR08.e0_stable_m09_num t k / poly CertR08.e0_stable_m09_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false false true CertR08.e0_stable_m09_num CertR08.e0_stable_m09_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m09 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m09_num t k ∧ 0 < poly CertR08.e0_stable_m09_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m09_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m09_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m09_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m09_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m09 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false true false false true := by
  show 0 < base t k false - (term t k false 0 + 0 + 0 + term t k false 3)
  have hc := cert_e0_stable_m09 t k ht hk0 hk1
  rw [link_e0_stable_m09 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m10 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m10_den t k ≠ 0) :
    base t k false - (0 + term t k false 1 + 0 + term t k false 3) = poly CertR08.e0_stable_m10_num t k / poly CertR08.e0_stable_m10_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true false true CertR08.e0_stable_m10_num CertR08.e0_stable_m10_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m10 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m10_num t k ∧ 0 < poly CertR08.e0_stable_m10_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m10_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m10_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m10_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m10_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m10 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false false true false true := by
  show 0 < base t k false - (0 + term t k false 1 + 0 + term t k false 3)
  have hc := cert_e0_stable_m10 t k ht hk0 hk1
  rw [link_e0_stable_m10 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m11 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m11_den t k ≠ 0) :
    base t k false - (term t k false 0 + term t k false 1 + 0 + term t k false 3) = poly CertR08.e0_stable_m11_num t k / poly CertR08.e0_stable_m11_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true false true CertR08.e0_stable_m11_num CertR08.e0_stable_m11_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m11 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m11_num t k ∧ 0 < poly CertR08.e0_stable_m11_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m11_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m11_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m11_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m11_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m11 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false true true false true := by
  show 0 < base t k false - (term t k false 0 + term t k false 1 + 0 + term t k false 3)
  have hc := cert_e0_stable_m11 t k ht hk0 hk1
  rw [link_e0_stable_m11 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m12 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m12_den t k ≠ 0) :
    base t k false - (0 + 0 + term t k false 2 + term t k false 3) = poly CertR08.e0_stable_m12_num t k / poly CertR08.e0_stable_m12_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false true true CertR08.e0_stable_m12_num CertR08.e0_stable_m12_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m12 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m12_num t k ∧ 0 < poly CertR08.e0_stable_m12_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m12_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m12_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m12_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m12_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m12 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false false false true true := by
  show 0 < base t k false - (0 + 0 + term t k false 2 + term t k false 3)
  have hc := cert_e0_stable_m12 t k ht hk0 hk1
  rw [link_e0_stable_m12 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m13 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m13_den t k ≠ 0) :
    base t k false - (term t k false 0 + 0 + term t k false 2 + term t k false 3) = poly CertR08.e0_stable_m13_num t k / poly CertR08.e0_stable_m13_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false true true CertR08.e0_stable_m13_num CertR08.e0_stable_m13_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m13 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m13_num t k ∧ 0 < poly CertR08.e0_stable_m13_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m13_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m13_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m13_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m13_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m13 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false true false true true := by
  show 0 < base t k false - (term t k false 0 + 0 + term t k false 2 + term t k false 3)
  have hc := cert_e0_stable_m13 t k ht hk0 hk1
  rw [link_e0_stable_m13 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m14 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m14_den t k ≠ 0) :
    base t k false - (0 + term t k false 1 + term t k false 2 + term t k false 3) = poly CertR08.e0_stable_m14_num t k / poly CertR08.e0_stable_m14_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true true true CertR08.e0_stable_m14_num CertR08.e0_stable_m14_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m14 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m14_num t k ∧ 0 < poly CertR08.e0_stable_m14_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m14_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m14_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m14_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m14_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m14 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false false true true true := by
  show 0 < base t k false - (0 + term t k false 1 + term t k false 2 + term t k false 3)
  have hc := cert_e0_stable_m14 t k ht hk0 hk1
  rw [link_e0_stable_m14 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m15 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
    (hden : poly CertR08.e0_stable_m15_den t k ≠ 0) :
    base t k false - (term t k false 0 + term t k false 1 + term t k false 2 + term t k false 3) = poly CertR08.e0_stable_m15_num t k / poly CertR08.e0_stable_m15_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true true true CertR08.e0_stable_m15_num CertR08.e0_stable_m15_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m15 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < poly CertR08.e0_stable_m15_num t k ∧ 0 < poly CertR08.e0_stable_m15_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m15_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m15_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e0_stable_m15_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e0_stable_m15_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m15 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17) :
    0 < exprB t k false true true true true := by
  show 0 < base t k false - (term t k false 0 + term t k false 1 + term t k false 2 + term t k false 3)
  have hc := cert_e0_stable_m15 t k ht hk0 hk1
  rw [link_e0_stable_m15 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_false_stable (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 17)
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

theorem link_e1_k2_m00 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m00_den t ≠ 0) :
    base t 2 true - (0 + 0 + 0 + 0) = uni CertR08.e1_k2_m00_num t / uni CertR08.e1_k2_m00_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t false false false false CertR08.e1_k2_m00_num CertR08.e1_k2_m00_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m00 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true false false false false := by
  show 0 < base t 2 true - (0 + 0 + 0 + 0)
  have hc := CertR08.e1_k2_m00_ray t ht
  rw [link_e1_k2_m00 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m01 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m01_den t ≠ 0) :
    base t 2 true - (term t 2 true 0 + 0 + 0 + 0) = uni CertR08.e1_k2_m01_num t / uni CertR08.e1_k2_m01_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t true false false false CertR08.e1_k2_m01_num CertR08.e1_k2_m01_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m01 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true true false false false := by
  show 0 < base t 2 true - (term t 2 true 0 + 0 + 0 + 0)
  have hc := CertR08.e1_k2_m01_ray t ht
  rw [link_e1_k2_m01 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m02 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m02_den t ≠ 0) :
    base t 2 true - (0 + term t 2 true 1 + 0 + 0) = uni CertR08.e1_k2_m02_num t / uni CertR08.e1_k2_m02_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t false true false false CertR08.e1_k2_m02_num CertR08.e1_k2_m02_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m02 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true false true false false := by
  show 0 < base t 2 true - (0 + term t 2 true 1 + 0 + 0)
  have hc := CertR08.e1_k2_m02_ray t ht
  rw [link_e1_k2_m02 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m03 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m03_den t ≠ 0) :
    base t 2 true - (term t 2 true 0 + term t 2 true 1 + 0 + 0) = uni CertR08.e1_k2_m03_num t / uni CertR08.e1_k2_m03_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t true true false false CertR08.e1_k2_m03_num CertR08.e1_k2_m03_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m03 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true true true false false := by
  show 0 < base t 2 true - (term t 2 true 0 + term t 2 true 1 + 0 + 0)
  have hc := CertR08.e1_k2_m03_ray t ht
  rw [link_e1_k2_m03 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m04 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m04_den t ≠ 0) :
    base t 2 true - (0 + 0 + term t 2 true 2 + 0) = uni CertR08.e1_k2_m04_num t / uni CertR08.e1_k2_m04_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t false false true false CertR08.e1_k2_m04_num CertR08.e1_k2_m04_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m04 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true false false true false := by
  show 0 < base t 2 true - (0 + 0 + term t 2 true 2 + 0)
  have hc := CertR08.e1_k2_m04_ray t ht
  rw [link_e1_k2_m04 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m05 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m05_den t ≠ 0) :
    base t 2 true - (term t 2 true 0 + 0 + term t 2 true 2 + 0) = uni CertR08.e1_k2_m05_num t / uni CertR08.e1_k2_m05_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t true false true false CertR08.e1_k2_m05_num CertR08.e1_k2_m05_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m05 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true true false true false := by
  show 0 < base t 2 true - (term t 2 true 0 + 0 + term t 2 true 2 + 0)
  have hc := CertR08.e1_k2_m05_ray t ht
  rw [link_e1_k2_m05 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m06 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m06_den t ≠ 0) :
    base t 2 true - (0 + term t 2 true 1 + term t 2 true 2 + 0) = uni CertR08.e1_k2_m06_num t / uni CertR08.e1_k2_m06_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t false true true false CertR08.e1_k2_m06_num CertR08.e1_k2_m06_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m06 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true false true true false := by
  show 0 < base t 2 true - (0 + term t 2 true 1 + term t 2 true 2 + 0)
  have hc := CertR08.e1_k2_m06_ray t ht
  rw [link_e1_k2_m06 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m07 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m07_den t ≠ 0) :
    base t 2 true - (term t 2 true 0 + term t 2 true 1 + term t 2 true 2 + 0) = uni CertR08.e1_k2_m07_num t / uni CertR08.e1_k2_m07_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t true true true false CertR08.e1_k2_m07_num CertR08.e1_k2_m07_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m07 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true true true true false := by
  show 0 < base t 2 true - (term t 2 true 0 + term t 2 true 1 + term t 2 true 2 + 0)
  have hc := CertR08.e1_k2_m07_ray t ht
  rw [link_e1_k2_m07 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m08 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m08_den t ≠ 0) :
    base t 2 true - (0 + 0 + 0 + term t 2 true 3) = uni CertR08.e1_k2_m08_num t / uni CertR08.e1_k2_m08_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t false false false true CertR08.e1_k2_m08_num CertR08.e1_k2_m08_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m08 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true false false false true := by
  show 0 < base t 2 true - (0 + 0 + 0 + term t 2 true 3)
  have hc := CertR08.e1_k2_m08_ray t ht
  rw [link_e1_k2_m08 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m09 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m09_den t ≠ 0) :
    base t 2 true - (term t 2 true 0 + 0 + 0 + term t 2 true 3) = uni CertR08.e1_k2_m09_num t / uni CertR08.e1_k2_m09_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t true false false true CertR08.e1_k2_m09_num CertR08.e1_k2_m09_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m09 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true true false false true := by
  show 0 < base t 2 true - (term t 2 true 0 + 0 + 0 + term t 2 true 3)
  have hc := CertR08.e1_k2_m09_ray t ht
  rw [link_e1_k2_m09 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m10 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m10_den t ≠ 0) :
    base t 2 true - (0 + term t 2 true 1 + 0 + term t 2 true 3) = uni CertR08.e1_k2_m10_num t / uni CertR08.e1_k2_m10_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t false true false true CertR08.e1_k2_m10_num CertR08.e1_k2_m10_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m10 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true false true false true := by
  show 0 < base t 2 true - (0 + term t 2 true 1 + 0 + term t 2 true 3)
  have hc := CertR08.e1_k2_m10_ray t ht
  rw [link_e1_k2_m10 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m11 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m11_den t ≠ 0) :
    base t 2 true - (term t 2 true 0 + term t 2 true 1 + 0 + term t 2 true 3) = uni CertR08.e1_k2_m11_num t / uni CertR08.e1_k2_m11_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t true true false true CertR08.e1_k2_m11_num CertR08.e1_k2_m11_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m11 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true true true false true := by
  show 0 < base t 2 true - (term t 2 true 0 + term t 2 true 1 + 0 + term t 2 true 3)
  have hc := CertR08.e1_k2_m11_ray t ht
  rw [link_e1_k2_m11 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m12 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m12_den t ≠ 0) :
    base t 2 true - (0 + 0 + term t 2 true 2 + term t 2 true 3) = uni CertR08.e1_k2_m12_num t / uni CertR08.e1_k2_m12_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t false false true true CertR08.e1_k2_m12_num CertR08.e1_k2_m12_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m12 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true false false true true := by
  show 0 < base t 2 true - (0 + 0 + term t 2 true 2 + term t 2 true 3)
  have hc := CertR08.e1_k2_m12_ray t ht
  rw [link_e1_k2_m12 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m13 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m13_den t ≠ 0) :
    base t 2 true - (term t 2 true 0 + 0 + term t 2 true 2 + term t 2 true 3) = uni CertR08.e1_k2_m13_num t / uni CertR08.e1_k2_m13_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t true false true true CertR08.e1_k2_m13_num CertR08.e1_k2_m13_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m13 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true true false true true := by
  show 0 < base t 2 true - (term t 2 true 0 + 0 + term t 2 true 2 + term t 2 true 3)
  have hc := CertR08.e1_k2_m13_ray t ht
  rw [link_e1_k2_m13 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m14 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m14_den t ≠ 0) :
    base t 2 true - (0 + term t 2 true 1 + term t 2 true 2 + term t 2 true 3) = uni CertR08.e1_k2_m14_num t / uni CertR08.e1_k2_m14_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t false true true true CertR08.e1_k2_m14_num CertR08.e1_k2_m14_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m14 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true false true true true := by
  show 0 < base t 2 true - (0 + term t 2 true 1 + term t 2 true 2 + term t 2 true 3)
  have hc := CertR08.e1_k2_m14_ray t ht
  rw [link_e1_k2_m14 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m15 (t : ℚ) (ht : 3 ≤ t)
    (hden : uni CertR08.e1_k2_m15_den t ≠ 0) :
    base t 2 true - (term t 2 true 0 + term t 2 true 1 + term t 2 true 2 + term t 2 true 3) = uni CertR08.e1_k2_m15_num t / uni CertR08.e1_k2_m15_den t := by
  have hX := WDen_ne t 2 (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK1 t true true true true CertR08.e1_k2_m15_num CertR08.e1_k2_m15_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem pos_e1_k2_m15 (t : ℚ) (ht : 3 ≤ t) :
    0 < exprB t 2 true true true true true := by
  show 0 < base t 2 true - (term t 2 true 0 + term t 2 true 1 + term t 2 true 2 + term t 2 true 3)
  have hc := CertR08.e1_k2_m15_ray t ht
  rw [link_e1_k2_m15 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_true_k2 (t : ℚ) (ht : 3 ≤ t) (b₀ b₁ b₂ b₃ : Bool) :
    0 < exprB t 2 true b₀ b₁ b₂ b₃ := by
  match b₀, b₁, b₂, b₃ with
  | false, false, false, false => exact pos_e1_k2_m00 t ht
  | true, false, false, false => exact pos_e1_k2_m01 t ht
  | false, true, false, false => exact pos_e1_k2_m02 t ht
  | true, true, false, false => exact pos_e1_k2_m03 t ht
  | false, false, true, false => exact pos_e1_k2_m04 t ht
  | true, false, true, false => exact pos_e1_k2_m05 t ht
  | false, true, true, false => exact pos_e1_k2_m06 t ht
  | true, true, true, false => exact pos_e1_k2_m07 t ht
  | false, false, false, true => exact pos_e1_k2_m08 t ht
  | true, false, false, true => exact pos_e1_k2_m09 t ht
  | false, true, false, true => exact pos_e1_k2_m10 t ht
  | true, true, false, true => exact pos_e1_k2_m11 t ht
  | false, false, true, true => exact pos_e1_k2_m12 t ht
  | true, false, true, true => exact pos_e1_k2_m13 t ht
  | false, true, true, true => exact pos_e1_k2_m14 t ht
  | true, true, true, true => exact pos_e1_k2_m15 t ht

theorem link_e1_stable_m00 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m00_den t k ≠ 0) :
    base t k true - (0 + 0 + 0 + 0) = poly CertR08.e1_stable_m00_num t k / poly CertR08.e1_stable_m00_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false false false false CertR08.e1_stable_m00_num CertR08.e1_stable_m00_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m00 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m00_num t k ∧ 0 < poly CertR08.e1_stable_m00_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m00_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m00_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m00_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m00_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m00 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true false false false false := by
  show 0 < base t k true - (0 + 0 + 0 + 0)
  have hc := cert_e1_stable_m00 t k ht hk0 hk1
  rw [link_e1_stable_m00 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m01 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m01_den t k ≠ 0) :
    base t k true - (term t k true 0 + 0 + 0 + 0) = poly CertR08.e1_stable_m01_num t k / poly CertR08.e1_stable_m01_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true false false false CertR08.e1_stable_m01_num CertR08.e1_stable_m01_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m01 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m01_num t k ∧ 0 < poly CertR08.e1_stable_m01_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m01_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m01_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m01_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m01_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m01 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true true false false false := by
  show 0 < base t k true - (term t k true 0 + 0 + 0 + 0)
  have hc := cert_e1_stable_m01 t k ht hk0 hk1
  rw [link_e1_stable_m01 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m02 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m02_den t k ≠ 0) :
    base t k true - (0 + term t k true 1 + 0 + 0) = poly CertR08.e1_stable_m02_num t k / poly CertR08.e1_stable_m02_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false true false false CertR08.e1_stable_m02_num CertR08.e1_stable_m02_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m02 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m02_num t k ∧ 0 < poly CertR08.e1_stable_m02_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m02_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m02_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m02_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m02_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m02 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true false true false false := by
  show 0 < base t k true - (0 + term t k true 1 + 0 + 0)
  have hc := cert_e1_stable_m02 t k ht hk0 hk1
  rw [link_e1_stable_m02 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m03 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m03_den t k ≠ 0) :
    base t k true - (term t k true 0 + term t k true 1 + 0 + 0) = poly CertR08.e1_stable_m03_num t k / poly CertR08.e1_stable_m03_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true true false false CertR08.e1_stable_m03_num CertR08.e1_stable_m03_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m03 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m03_num t k ∧ 0 < poly CertR08.e1_stable_m03_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m03_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m03_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m03_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m03_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m03 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true true true false false := by
  show 0 < base t k true - (term t k true 0 + term t k true 1 + 0 + 0)
  have hc := cert_e1_stable_m03 t k ht hk0 hk1
  rw [link_e1_stable_m03 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m04 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m04_den t k ≠ 0) :
    base t k true - (0 + 0 + term t k true 2 + 0) = poly CertR08.e1_stable_m04_num t k / poly CertR08.e1_stable_m04_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false false true false CertR08.e1_stable_m04_num CertR08.e1_stable_m04_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m04 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m04_num t k ∧ 0 < poly CertR08.e1_stable_m04_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m04_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m04_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m04_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m04_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m04 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true false false true false := by
  show 0 < base t k true - (0 + 0 + term t k true 2 + 0)
  have hc := cert_e1_stable_m04 t k ht hk0 hk1
  rw [link_e1_stable_m04 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m05 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m05_den t k ≠ 0) :
    base t k true - (term t k true 0 + 0 + term t k true 2 + 0) = poly CertR08.e1_stable_m05_num t k / poly CertR08.e1_stable_m05_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true false true false CertR08.e1_stable_m05_num CertR08.e1_stable_m05_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m05 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m05_num t k ∧ 0 < poly CertR08.e1_stable_m05_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m05_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m05_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m05_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m05_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m05 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true true false true false := by
  show 0 < base t k true - (term t k true 0 + 0 + term t k true 2 + 0)
  have hc := cert_e1_stable_m05 t k ht hk0 hk1
  rw [link_e1_stable_m05 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m06 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m06_den t k ≠ 0) :
    base t k true - (0 + term t k true 1 + term t k true 2 + 0) = poly CertR08.e1_stable_m06_num t k / poly CertR08.e1_stable_m06_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false true true false CertR08.e1_stable_m06_num CertR08.e1_stable_m06_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m06 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m06_num t k ∧ 0 < poly CertR08.e1_stable_m06_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m06_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m06_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m06_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m06_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m06 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true false true true false := by
  show 0 < base t k true - (0 + term t k true 1 + term t k true 2 + 0)
  have hc := cert_e1_stable_m06 t k ht hk0 hk1
  rw [link_e1_stable_m06 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m07 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m07_den t k ≠ 0) :
    base t k true - (term t k true 0 + term t k true 1 + term t k true 2 + 0) = poly CertR08.e1_stable_m07_num t k / poly CertR08.e1_stable_m07_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true true true false CertR08.e1_stable_m07_num CertR08.e1_stable_m07_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m07 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m07_num t k ∧ 0 < poly CertR08.e1_stable_m07_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m07_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m07_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m07_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m07_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m07 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true true true true false := by
  show 0 < base t k true - (term t k true 0 + term t k true 1 + term t k true 2 + 0)
  have hc := cert_e1_stable_m07 t k ht hk0 hk1
  rw [link_e1_stable_m07 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m08 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m08_den t k ≠ 0) :
    base t k true - (0 + 0 + 0 + term t k true 3) = poly CertR08.e1_stable_m08_num t k / poly CertR08.e1_stable_m08_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false false false true CertR08.e1_stable_m08_num CertR08.e1_stable_m08_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m08 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m08_num t k ∧ 0 < poly CertR08.e1_stable_m08_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m08_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m08_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m08_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m08_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m08 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true false false false true := by
  show 0 < base t k true - (0 + 0 + 0 + term t k true 3)
  have hc := cert_e1_stable_m08 t k ht hk0 hk1
  rw [link_e1_stable_m08 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m09 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m09_den t k ≠ 0) :
    base t k true - (term t k true 0 + 0 + 0 + term t k true 3) = poly CertR08.e1_stable_m09_num t k / poly CertR08.e1_stable_m09_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true false false true CertR08.e1_stable_m09_num CertR08.e1_stable_m09_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m09 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m09_num t k ∧ 0 < poly CertR08.e1_stable_m09_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m09_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m09_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m09_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m09_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m09 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true true false false true := by
  show 0 < base t k true - (term t k true 0 + 0 + 0 + term t k true 3)
  have hc := cert_e1_stable_m09 t k ht hk0 hk1
  rw [link_e1_stable_m09 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m10 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m10_den t k ≠ 0) :
    base t k true - (0 + term t k true 1 + 0 + term t k true 3) = poly CertR08.e1_stable_m10_num t k / poly CertR08.e1_stable_m10_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false true false true CertR08.e1_stable_m10_num CertR08.e1_stable_m10_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m10 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m10_num t k ∧ 0 < poly CertR08.e1_stable_m10_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m10_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m10_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m10_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m10_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m10 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true false true false true := by
  show 0 < base t k true - (0 + term t k true 1 + 0 + term t k true 3)
  have hc := cert_e1_stable_m10 t k ht hk0 hk1
  rw [link_e1_stable_m10 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m11 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m11_den t k ≠ 0) :
    base t k true - (term t k true 0 + term t k true 1 + 0 + term t k true 3) = poly CertR08.e1_stable_m11_num t k / poly CertR08.e1_stable_m11_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true true false true CertR08.e1_stable_m11_num CertR08.e1_stable_m11_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m11 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m11_num t k ∧ 0 < poly CertR08.e1_stable_m11_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m11_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m11_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m11_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m11_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m11 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true true true false true := by
  show 0 < base t k true - (term t k true 0 + term t k true 1 + 0 + term t k true 3)
  have hc := cert_e1_stable_m11 t k ht hk0 hk1
  rw [link_e1_stable_m11 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m12 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m12_den t k ≠ 0) :
    base t k true - (0 + 0 + term t k true 2 + term t k true 3) = poly CertR08.e1_stable_m12_num t k / poly CertR08.e1_stable_m12_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false false true true CertR08.e1_stable_m12_num CertR08.e1_stable_m12_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m12 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m12_num t k ∧ 0 < poly CertR08.e1_stable_m12_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m12_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m12_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m12_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m12_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m12 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true false false true true := by
  show 0 < base t k true - (0 + 0 + term t k true 2 + term t k true 3)
  have hc := cert_e1_stable_m12 t k ht hk0 hk1
  rw [link_e1_stable_m12 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m13 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m13_den t k ≠ 0) :
    base t k true - (term t k true 0 + 0 + term t k true 2 + term t k true 3) = poly CertR08.e1_stable_m13_num t k / poly CertR08.e1_stable_m13_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true false true true CertR08.e1_stable_m13_num CertR08.e1_stable_m13_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m13 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m13_num t k ∧ 0 < poly CertR08.e1_stable_m13_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m13_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m13_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m13_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m13_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m13 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true true false true true := by
  show 0 < base t k true - (term t k true 0 + 0 + term t k true 2 + term t k true 3)
  have hc := cert_e1_stable_m13 t k ht hk0 hk1
  rw [link_e1_stable_m13 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m14 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m14_den t k ≠ 0) :
    base t k true - (0 + term t k true 1 + term t k true 2 + term t k true 3) = poly CertR08.e1_stable_m14_num t k / poly CertR08.e1_stable_m14_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false true true true CertR08.e1_stable_m14_num CertR08.e1_stable_m14_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m14 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m14_num t k ∧ 0 < poly CertR08.e1_stable_m14_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m14_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m14_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m14_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m14_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m14 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true false true true true := by
  show 0 < base t k true - (0 + term t k true 1 + term t k true 2 + term t k true 3)
  have hc := cert_e1_stable_m14 t k ht hk0 hk1
  rw [link_e1_stable_m14 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m15 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
    (hden : poly CertR08.e1_stable_m15_den t k ≠ 0) :
    base t k true - (term t k true 0 + term t k true 1 + term t k true 2 + term t k true 3) = poly CertR08.e1_stable_m15_num t k / poly CertR08.e1_stable_m15_den t k := by
  have hX := WDen_ne t k (by linarith) (by linarith)
  have hN := (Ntot_pos t (by linarith)).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true true true true CertR08.e1_stable_m15_num CertR08.e1_stable_m15_den hN hX ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m15 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < poly CertR08.e1_stable_m15_num t k ∧ 0 < poly CertR08.e1_stable_m15_den t k := by
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m15_midFixed t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m15_midScaled t k ht h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 7 with h7 | h7
    · exact CertR08.e1_stable_m15_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR08.e1_stable_m15_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m15 (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15) :
    0 < exprB t k true true true true true := by
  show 0 < base t k true - (term t k true 0 + term t k true 1 + term t k true 2 + term t k true 3)
  have hc := cert_e1_stable_m15 t k ht hk0 hk1
  rw [link_e1_stable_m15 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_true_stable (t k : ℚ) (ht : 3 ≤ t) (hk0 : 3 ≤ k) (hk1 : 4 * k ≤ 6 * t + 15)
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

end Tuza32.Margin.R8

end
