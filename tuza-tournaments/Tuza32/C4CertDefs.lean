module

public import Tuza32.MarginLink
public import Tuza32.CertSound
public import Tuza32.MarginCore

@[expose] public section

/-!
# Tuza 32, `n ≡ 4 (mod 12)`: the margin expressions (generated coefficient certificates)

The `R2` shape with class-4 values: `n = 12t + 28`, `d = 3t + 3` dipoles, `p = 7` special pairs,
`m = 6t + 13`, `a = 2d + 2κ + e`, `|D| = 24t² + 102t + 108`. `WWs` (stable, `κ ≥ 5`) and `WW4` (`κ = 4`)
are the state-averaged weights for residue 4; `exprB W t k e b₀ b₁ b₂ b₃` is the weak-duality certificate with the masked terms.
-/

open Finset Tuza32.Cert

noncomputable section

namespace Tuza32.Margin.R4

def aa (t k : ℚ) : Bool → ℚ
  | false => 6 * t + 6 + 2 * k
  | true => 6 * t + 7 + 2 * k
def bb (t k : ℚ) : Bool → ℚ
  | false => 6 * t + 21 - 2 * k
  | true => 6 * t + 20 - 2 * k
def mm (t : ℚ) : ℚ := 6 * t + 13
def Ntot (t : ℚ) : ℚ := (12 * t + 27) * (12 * t + 26) * (12 * t + 25) / 6
def rho (t : ℚ) : ℚ := (24 * t ^ 2 + 102 * t + 108) / Ntot t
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
def eps (W : ℕ → ℚ) (t k : ℚ) (e : Bool) (i : ℕ) : ℚ := W i - rho t * NN t k e i
def term (W : ℕ → ℚ) (t k : ℚ) (e : Bool) (i : ℕ) : ℚ := eps W t k e i * UU t k e i
def exprB (W : ℕ → ℚ) (t k : ℚ) (e b₀ b₁ b₂ b₃ : Bool) : ℚ :=
  base t k e - ((if b₀ then term W t k e 0 else 0) + (if b₁ then term W t k e 1 else 0) +
    (if b₂ then term W t k e 2 else 0) + (if b₃ then term W t k e 3 else 0))

/-- Numerators of the stable weights (residue 4) as CertSound coefficient lists
(outer list: powers of `κ`, inner: powers of `t`). -/
def WWsN : Bool → ℕ → List (List ℤ)
  | false, 0 => [[21024, 130506, 312219, 315855, 150741, 33939, 2916], [-7574, -43386, -99498, -83070, -27864, -3240], [987, 5073, 11634, 7290, 1296], [-54, -234, -600, -216], [1, 3, 12]]
  | false, 1 => [[18528, 149442, 337887, 435915, 283257, 82863, 8748], [1602, -2418, 15102, -10206, -17496, -3888], [-1185, -4731, -14958, -7398, -648], [114, 438, 1368, 432], [-3, -9, -36]]
  | false, 2 => [[2688, 10302, 114057, 184005, 149607, 60993, 8748], [3678, 33042, 40698, 45846, 20736, 1944], [-15, -2301, 1782, -1890, -1296], [-66, -174, -936, -216], [3, 9, 36]]
  | false, 3 => [[1824, 17046, 21429, 27225, 23571, 12069, 2916], [-298, -3942, 6330, 10566, 8424, 2592], [213, 1959, 1542, 1998, 648], [6, -30, 168], [-1, -3, -12]]
  | true, 0 => [[16560, 104394, 262539, 277245, 138105, 32481, 2916], [-6286, -36390, -88050, -76536, -26730, -3240], [863, 4455, 10806, 7020, 1296], [-50, -216, -582, -216], [1, 3, 12]]
  | true, 1 => [[23760, 176130, 374967, 446985, 279045, 81405, 8748], [-966, -15702, -4410, -18792, -18306, -3888], [-861, -3141, -12906, -6804, -648], [102, 384, 1314, 432], [-3, -9, -36]]
  | true, 2 => [[312, 834, 110997, 199395, 160623, 62451, 8748], [5262, 40482, 48978, 46116, 19602, 1944], [-291, -3627, 162, -2268, -1296], [-54, -120, -882, -216], [3, 9, 36]]
  | true, 3 => [[3432, 25938, 37089, 39375, 29403, 13527, 2916], [-602, -5094, 6114, 12348, 9234, 2592], [289, 2313, 1938, 2052, 648], [2, -48, 150], [-1, -3, -12]]
  | _, _ => []

/-- The stable weights, `T = t`, `k = κ`. -/
def WWs (T k : ℚ) (e : Bool) (i : ℕ) : ℚ := poly (WWsN e i) T k / (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k))

/-- The weights at `κ = 4` (the state-averaged weights with the fixed κ). -/
def WW4 (T : ℚ) : Bool → ℕ → ℚ
  | false, 0 => (180*T ^ 2 + 675*T + 605) / 60
  | false, 1 => (540*T ^ 2 + 2295*T + 2469) / 60
  | false, 2 => (540*T ^ 2 + 2385*T + 2631) / 60
  | false, 3 => (180*T ^ 2 + 765*T + 775) / 60
  | true, 0 => (180*T ^ 2 + 585*T + 445) / 60
  | true, 1 => (540*T ^ 2 + 2205*T + 2229) / 60
  | true, 2 => (540*T ^ 2 + 2475*T + 2811) / 60
  | true, 3 => (180*T ^ 2 + 855*T + 995) / 60
  | _, _ => 0

lemma Ntot_pos (t : ℚ) (ht : 0 ≤ t) : 0 < Ntot t := by
  unfold Ntot; positivity

lemma rho_nonneg (t : ℚ) (ht : 0 ≤ t) : 0 ≤ rho t := by
  unfold rho; have := Ntot_pos t ht; positivity

theorem sumWs (t k : ℚ) (e : Bool) (ht : 0 ≤ t) (hq : 9 * t + 17 - k ≠ 0) :
    ∑ i ∈ range 4, WWs t k e i = rho t * ∑ i ∈ range 4, NN t k e i := by
  have hN := (Ntot_pos t ht).ne'
  have h4 : (t + 1 : ℚ) ≠ 0 := by positivity
  have h5 : (3 * t + 1 : ℚ) ≠ 0 := by positivity
  have h6 : (3 * t + 2 : ℚ) ≠ 0 := by positivity
  have hD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  cases e <;>
  · simp only [sum_range_succ, sum_range_zero, zero_add, WWs, NN, rho]
    generalize hZ : Ntot t = Z at hN ⊢
    generalize hDD : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) = D at hD ⊢
    field_simp
    subst hZ hDD
    simp only [aa, bb, Ntot, WWsN, poly, uni, ev]
    push_cast
    ring

theorem sumW4 (t : ℚ) (e : Bool) (ht : 0 ≤ t) :
    ∑ i ∈ range 4, WW4 t e i = rho t * ∑ i ∈ range 4, NN t 4 e i := by
  have hN := (Ntot_pos t ht).ne'
  cases e <;>
  · simp only [sum_range_succ, sum_range_zero, zero_add, WW4, NN, rho]
    generalize hZ : Ntot t = Z at hN ⊢
    field_simp
    subst hZ
    simp only [aa, bb, Ntot]
    ring

theorem exprB_eq (W : ℕ → ℚ) (t k : ℚ) (e : Bool) :
    base t k e - ∑ i ∈ range 4, (if 0 < eps W t k e i then eps W t k e i * UU t k e i else 0) =
      exprB W t k e (decide (0 < eps W t k e 0)) (decide (0 < eps W t k e 1))
        (decide (0 < eps W t k e 2)) (decide (0 < eps W t k e 3)) := by
  simp only [exprB, term, sum_range_succ, sum_range_zero, zero_add, decide_eq_true_eq]

/-! ### Links by coefficient arithmetic (`margin_link`, MarginLink.lean) -/

def lA : Bool → BP
  | false => [[6, 6], [2]]
  | true => [[7, 6], [2]]
def lB : Bool → BP
  | false => [[21, 6], [-2]]
  | true => [[20, 6], [-2]]
def lM : BP := [[13, 6]]
def lRN : BP := [[648, 612, 144]]
def lRD : BP := [[17550, 24324, 11232, 1728]]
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
def lWD : BP := [[408, 2460, 4860, 3780, 972], [-24, -132, -216, -108]]
theorem WD_poly (t k : ℚ) : poly lWD t k = 12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) := by
  simp only [lWD, poly, uni, ev]; push_cast; ring
theorem W_poly (t k : ℚ) (e : Bool) (i : ℕ) : WWs t k e i = poly (WWsN e i) t k / poly lWD t k := by
  rw [WD_poly]; rfl
def dat (e : Bool) : MData := ⟨lA e, lB e, lM, lRN, lRD, lWD, WWsN e 0, WWsN e 1, WWsN e 2, WWsN e 3⟩
def lWD4 : BP := [[60]]
def lW4 : Bool → ℕ → BP
  | false, 0 => [[605, 675, 180]]
  | false, 1 => [[2469, 2295, 540]]
  | false, 2 => [[2631, 2385, 540]]
  | false, 3 => [[775, 765, 180]]
  | true, 0 => [[445, 585, 180]]
  | true, 1 => [[2229, 2205, 540]]
  | true, 2 => [[2811, 2475, 540]]
  | true, 3 => [[995, 855, 180]]
  | _, _ => []
theorem WD4_poly (t k : ℚ) : poly lWD4 t k = 60 := by
  simp only [lWD4, poly, uni, ev]; push_cast; ring
theorem W4_poly_0_0 (t k : ℚ) :
    WW4 t false 0 = poly (lW4 false 0) t k / poly lWD4 t k := by
  simp only [WW4]
  congr 1 <;> (simp only [lW4, lWD4, poly, uni, ev]; push_cast; ring)
theorem W4_poly_0_1 (t k : ℚ) :
    WW4 t false 1 = poly (lW4 false 1) t k / poly lWD4 t k := by
  simp only [WW4]
  congr 1 <;> (simp only [lW4, lWD4, poly, uni, ev]; push_cast; ring)
theorem W4_poly_0_2 (t k : ℚ) :
    WW4 t false 2 = poly (lW4 false 2) t k / poly lWD4 t k := by
  simp only [WW4]
  congr 1 <;> (simp only [lW4, lWD4, poly, uni, ev]; push_cast; ring)
theorem W4_poly_0_3 (t k : ℚ) :
    WW4 t false 3 = poly (lW4 false 3) t k / poly lWD4 t k := by
  simp only [WW4]
  congr 1 <;> (simp only [lW4, lWD4, poly, uni, ev]; push_cast; ring)
theorem W4_poly_1_0 (t k : ℚ) :
    WW4 t true 0 = poly (lW4 true 0) t k / poly lWD4 t k := by
  simp only [WW4]
  congr 1 <;> (simp only [lW4, lWD4, poly, uni, ev]; push_cast; ring)
theorem W4_poly_1_1 (t k : ℚ) :
    WW4 t true 1 = poly (lW4 true 1) t k / poly lWD4 t k := by
  simp only [WW4]
  congr 1 <;> (simp only [lW4, lWD4, poly, uni, ev]; push_cast; ring)
theorem W4_poly_1_2 (t k : ℚ) :
    WW4 t true 2 = poly (lW4 true 2) t k / poly lWD4 t k := by
  simp only [WW4]
  congr 1 <;> (simp only [lW4, lWD4, poly, uni, ev]; push_cast; ring)
theorem W4_poly_1_3 (t k : ℚ) :
    WW4 t true 3 = poly (lW4 true 3) t k / poly lWD4 t k := by
  simp only [WW4]
  congr 1 <;> (simp only [lW4, lWD4, poly, uni, ev]; push_cast; ring)
def dat4 (e : Bool) : MData := ⟨lA e, lB e, lM, lRN, lRD, lWD4, lW4 e 0, lW4 e 1, lW4 e 2, lW4 e 3⟩

theorem link0 (t k : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : BP) (hN : Ntot t ≠ 0) (hX : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0)
    (ha1 : aa t k false - 1 ≠ 0) (ha2 : aa t k false - 2 ≠ 0) (hb1 : bb t k false - 1 ≠ 0)
    (hb2 : bb t k false - 2 ≠ 0) (hden : poly den t k ≠ 0)
    (hc : marginCheck (dat false) b₀ b₁ b₂ b₃ num den = true) :
    exprB (WWs t k false) t k false b₀ b₁ b₂ b₃ = poly num t k / poly den t k := by
  have hg : exprB (WWs t k false) t k false b₀ b₁ b₂ b₃ = gExpr (aa t k false) (bb t k false) (mm t) (rho t)
      (WWs t k false 0) (WWs t k false 1) (WWs t k false 2) (WWs t k false 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t k, rho_poly t k, W_poly t k, W_poly t k, W_poly t k, W_poly t k]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t k ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t k ≠ 0 := by rw [WD_poly]; exact hX
  exact margin_link (dat false) t k b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2 hb1 hb2 hden hc

theorem linkK40 (t : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : List ℤ) (hN : Ntot t ≠ 0)
    (ha1 : aa t 4 false - 1 ≠ 0) (ha2 : aa t 4 false - 2 ≠ 0) (hb1 : bb t 4 false - 1 ≠ 0)
    (hb2 : bb t 4 false - 2 ≠ 0) (hden : uni den t ≠ 0)
    (hc : marginCheck ((dat4 false).at 4) b₀ b₁ b₂ b₃ [num] [den] = true) :
    exprB (WW4 t false) t 4 false b₀ b₁ b₂ b₃ = uni num t / uni den t := by
  have hg : exprB (WW4 t false) t 4 false b₀ b₁ b₂ b₃ = gExpr (aa t 4 false) (bb t 4 false) (mm t) (rho t)
      (WW4 t false 0) (WW4 t false 1) (WW4 t false 2) (WW4 t false 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t 4, rho_poly t 4, W4_poly_0_0 t 4, W4_poly_0_1 t 4, W4_poly_0_2 t 4, W4_poly_0_3 t 4]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t 4 ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD4 t 4 ≠ 0 := by rw [WD4_poly]; norm_num
  exact margin_link_at (dat4 false) 4 t 4 (by norm_num) b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2
    hb1 hb2 hden hc

theorem linkK50 (t : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : List ℤ) (hN : Ntot t ≠ 0) (hX : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0)
    (ha1 : aa t 5 false - 1 ≠ 0) (ha2 : aa t 5 false - 2 ≠ 0) (hb1 : bb t 5 false - 1 ≠ 0)
    (hb2 : bb t 5 false - 2 ≠ 0) (hden : uni den t ≠ 0)
    (hc : marginCheck ((dat false).at 5) b₀ b₁ b₂ b₃ [num] [den] = true) :
    exprB (WWs t 5 false) t 5 false b₀ b₁ b₂ b₃ = uni num t / uni den t := by
  have hg : exprB (WWs t 5 false) t 5 false b₀ b₁ b₂ b₃ = gExpr (aa t 5 false) (bb t 5 false) (mm t) (rho t)
      (WWs t 5 false 0) (WWs t 5 false 1) (WWs t 5 false 2) (WWs t 5 false 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t 5, rho_poly t 5, W_poly t 5, W_poly t 5, W_poly t 5, W_poly t 5]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t 5 ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t 5 ≠ 0 := by rw [WD_poly]; exact hX
  exact margin_link_at (dat false) 5 t 5 (by norm_num) b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2
    hb1 hb2 hden hc

theorem linkK60 (t : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : List ℤ) (hN : Ntot t ≠ 0) (hX : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0)
    (ha1 : aa t 6 false - 1 ≠ 0) (ha2 : aa t 6 false - 2 ≠ 0) (hb1 : bb t 6 false - 1 ≠ 0)
    (hb2 : bb t 6 false - 2 ≠ 0) (hden : uni den t ≠ 0)
    (hc : marginCheck ((dat false).at 6) b₀ b₁ b₂ b₃ [num] [den] = true) :
    exprB (WWs t 6 false) t 6 false b₀ b₁ b₂ b₃ = uni num t / uni den t := by
  have hg : exprB (WWs t 6 false) t 6 false b₀ b₁ b₂ b₃ = gExpr (aa t 6 false) (bb t 6 false) (mm t) (rho t)
      (WWs t 6 false 0) (WWs t 6 false 1) (WWs t 6 false 2) (WWs t 6 false 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t 6, rho_poly t 6, W_poly t 6, W_poly t 6, W_poly t 6, W_poly t 6]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t 6 ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t 6 ≠ 0 := by rw [WD_poly]; exact hX
  exact margin_link_at (dat false) 6 t 6 (by norm_num) b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2
    hb1 hb2 hden hc

theorem link1 (t k : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : BP) (hN : Ntot t ≠ 0) (hX : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - k) : ℚ) ≠ 0)
    (ha1 : aa t k true - 1 ≠ 0) (ha2 : aa t k true - 2 ≠ 0) (hb1 : bb t k true - 1 ≠ 0)
    (hb2 : bb t k true - 2 ≠ 0) (hden : poly den t k ≠ 0)
    (hc : marginCheck (dat true) b₀ b₁ b₂ b₃ num den = true) :
    exprB (WWs t k true) t k true b₀ b₁ b₂ b₃ = poly num t k / poly den t k := by
  have hg : exprB (WWs t k true) t k true b₀ b₁ b₂ b₃ = gExpr (aa t k true) (bb t k true) (mm t) (rho t)
      (WWs t k true 0) (WWs t k true 1) (WWs t k true 2) (WWs t k true 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t k, rho_poly t k, W_poly t k, W_poly t k, W_poly t k, W_poly t k]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t k ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t k ≠ 0 := by rw [WD_poly]; exact hX
  exact margin_link (dat true) t k b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2 hb1 hb2 hden hc

theorem linkK41 (t : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : List ℤ) (hN : Ntot t ≠ 0)
    (ha1 : aa t 4 true - 1 ≠ 0) (ha2 : aa t 4 true - 2 ≠ 0) (hb1 : bb t 4 true - 1 ≠ 0)
    (hb2 : bb t 4 true - 2 ≠ 0) (hden : uni den t ≠ 0)
    (hc : marginCheck ((dat4 true).at 4) b₀ b₁ b₂ b₃ [num] [den] = true) :
    exprB (WW4 t true) t 4 true b₀ b₁ b₂ b₃ = uni num t / uni den t := by
  have hg : exprB (WW4 t true) t 4 true b₀ b₁ b₂ b₃ = gExpr (aa t 4 true) (bb t 4 true) (mm t) (rho t)
      (WW4 t true 0) (WW4 t true 1) (WW4 t true 2) (WW4 t true 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t 4, rho_poly t 4, W4_poly_1_0 t 4, W4_poly_1_1 t 4, W4_poly_1_2 t 4, W4_poly_1_3 t 4]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t 4 ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD4 t 4 ≠ 0 := by rw [WD4_poly]; norm_num
  exact margin_link_at (dat4 true) 4 t 4 (by norm_num) b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2
    hb1 hb2 hden hc

theorem linkK51 (t : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : List ℤ) (hN : Ntot t ≠ 0) (hX : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 5) : ℚ) ≠ 0)
    (ha1 : aa t 5 true - 1 ≠ 0) (ha2 : aa t 5 true - 2 ≠ 0) (hb1 : bb t 5 true - 1 ≠ 0)
    (hb2 : bb t 5 true - 2 ≠ 0) (hden : uni den t ≠ 0)
    (hc : marginCheck ((dat true).at 5) b₀ b₁ b₂ b₃ [num] [den] = true) :
    exprB (WWs t 5 true) t 5 true b₀ b₁ b₂ b₃ = uni num t / uni den t := by
  have hg : exprB (WWs t 5 true) t 5 true b₀ b₁ b₂ b₃ = gExpr (aa t 5 true) (bb t 5 true) (mm t) (rho t)
      (WWs t 5 true 0) (WWs t 5 true 1) (WWs t 5 true 2) (WWs t 5 true 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t 5, rho_poly t 5, W_poly t 5, W_poly t 5, W_poly t 5, W_poly t 5]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t 5 ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t 5 ≠ 0 := by rw [WD_poly]; exact hX
  exact margin_link_at (dat true) 5 t 5 (by norm_num) b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2
    hb1 hb2 hden hc

theorem linkK61 (t : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : List ℤ) (hN : Ntot t ≠ 0) (hX : (12 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (9 * t + 17 - 6) : ℚ) ≠ 0)
    (ha1 : aa t 6 true - 1 ≠ 0) (ha2 : aa t 6 true - 2 ≠ 0) (hb1 : bb t 6 true - 1 ≠ 0)
    (hb2 : bb t 6 true - 2 ≠ 0) (hden : uni den t ≠ 0)
    (hc : marginCheck ((dat true).at 6) b₀ b₁ b₂ b₃ [num] [den] = true) :
    exprB (WWs t 6 true) t 6 true b₀ b₁ b₂ b₃ = uni num t / uni den t := by
  have hg : exprB (WWs t 6 true) t 6 true b₀ b₁ b₂ b₃ = gExpr (aa t 6 true) (bb t 6 true) (mm t) (rho t)
      (WWs t 6 true 0) (WWs t 6 true 1) (WWs t 6 true 2) (WWs t 6 true 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t 6, rho_poly t 6, W_poly t 6, W_poly t 6, W_poly t 6, W_poly t 6]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t 6 ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t 6 ≠ 0 := by rw [WD_poly]; exact hX
  exact margin_link_at (dat true) 6 t 6 (by norm_num) b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2
    hb1 hb2 hden hc

end Tuza32.Margin.R4

end
