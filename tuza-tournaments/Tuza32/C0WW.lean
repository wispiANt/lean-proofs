module

public import Mathlib
public import Tuza32.MarginLink

@[expose] public section

/-!
# Tuza 32, `n ≡ 0 (mod 12)`: compact weights and the margin expressions

Generated coefficient certificates. `n = 12t + 24`, `d = 3t + 4` dipoles and one tripole (`p = 3`), `m = 6t + 11`
pairs, `a = 6t + 8 + 2κ + e` (`e` the parity of `a`), `b = 2m + 1 - a`. `WWc t κ e i = WN / WD` is the
exact weight `wᵢ` for residue 0 (the tripole mixture); the averaging
module proves the design sum equals it. The rest is the weak-duality certificate of §5.1.
-/

noncomputable section

namespace Tuza32.Margin.C0

/-- Common denominator of the weights. -/
def WD (t k : ℚ) : ℚ := 12 * (t + 1) * (3 * t + 2) * (3 * t + 4) * (9 * t + 17 - k)

set_option maxHeartbeats 4000000 in
/-- Numerators of the weights. -/
def WN (t k : ℚ) : Bool → ℕ → ℚ
  | false, 0 => ((34944 : ℚ) + (-18376 : ℚ) * k + (3508 : ℚ) * k ^ 2 + (-284 : ℚ) * k ^ 3 + (8 : ℚ) * k ^ 4 + (155592 : ℚ) * t + (-72850 : ℚ) * t * k + (12155 : ℚ) * t * k ^ 2 + (-836 : ℚ) * t * k ^ 3 + (19 : ℚ) * t * k ^ 4 + (273414 : ℚ) * t ^ 2 + (-108648 : ℚ) * t ^ 2 * k + (14802 : ℚ) * t ^ 2 * k ^ 2 + (-780 : ℚ) * t ^ 2 * k ^ 3 + (12 : ℚ) * t ^ 2 * k ^ 4 + (243873 : ℚ) * t ^ 3 + (-76212 : ℚ) * t ^ 3 * k + (7398 : ℚ) * t ^ 3 * k ^ 2 + (-216 : ℚ) * t ^ 3 * k ^ 3 + (117342 : ℚ) * t ^ 4 + (-25380 : ℚ) * t ^ 4 * k + (1296 : ℚ) * t ^ 4 * k ^ 2 + (29079 : ℚ) * t ^ 5 + (-3240 : ℚ) * t ^ 5 * k + (2916 : ℚ) * t ^ 6)
  | false, 1 => ((55104 : ℚ) + (24 : ℚ) * k + (-4572 : ℚ) * k ^ 2 + (660 : ℚ) * k ^ 3 + (-24 : ℚ) * k ^ 4 + (274776 : ℚ) * t + (-12378 : ℚ) * t * k + (-14241 : ℚ) * t * k ^ 2 + (1884 : ℚ) * t * k ^ 3 + (-57 : ℚ) * t * k ^ 4 + (542214 : ℚ) * t ^ 2 + (-40608 : ℚ) * t ^ 2 * k + (-14958 : ℚ) * t ^ 2 * k ^ 2 + (1692 : ℚ) * t ^ 2 * k ^ 3 + (-36 : ℚ) * t ^ 2 * k ^ 4 + (543645 : ℚ) * t ^ 3 + (-47628 : ℚ) * t ^ 3 * k + (-5778 : ℚ) * t ^ 3 * k ^ 2 + (432 : ℚ) * t ^ 3 * k ^ 3 + (292086 : ℚ) * t ^ 4 + (-23004 : ℚ) * t ^ 4 * k + (-648 : ℚ) * t ^ 4 * k ^ 2 + (79947 : ℚ) * t ^ 5 + (-3888 : ℚ) * t ^ 5 * k + (8748 : ℚ) * t ^ 6)
  | false, 2 => ((31392 : ℚ) + (7944 : ℚ) * k + (540 : ℚ) * k ^ 2 + (-468 : ℚ) * k ^ 3 + (24 : ℚ) * k ^ 4 + (159840 : ℚ) * t + (38850 : ℚ) * t * k + (-591 : ℚ) * t * k ^ 2 + (-1260 : ℚ) * t * k ^ 3 + (57 : ℚ) * t * k ^ 4 + (334998 : ℚ) * t ^ 2 + (67644 : ℚ) * t ^ 2 * k + (-4266 : ℚ) * t ^ 2 * k ^ 2 + (-1044 : ℚ) * t ^ 2 * k ^ 3 + (36 : ℚ) * t ^ 2 * k ^ 4 + (368091 : ℚ) * t ^ 3 + (52920 : ℚ) * t ^ 3 * k + (-4590 : ℚ) * t ^ 3 * k ^ 2 + (-216 : ℚ) * t ^ 3 * k ^ 3 + (222750 : ℚ) * t ^ 4 + (17820 : ℚ) * t ^ 4 * k + (-1296 : ℚ) * t ^ 4 * k ^ 2 + (69741 : ℚ) * t ^ 5 + (1944 : ℚ) * t ^ 5 * k + (8748 : ℚ) * t ^ 6)
  | false, 3 => ((4224 : ℚ) + (3016 : ℚ) * k + (524 : ℚ) * k ^ 2 + (92 : ℚ) * k ^ 3 + (-8 : ℚ) * k ^ 4 + (25080 : ℚ) * t + (14098 : ℚ) * t * k + (2677 : ℚ) * t * k ^ 2 + (212 : ℚ) * t * k ^ 3 + (-19 : ℚ) * t * k ^ 4 + (59322 : ℚ) * t ^ 2 + (27528 : ℚ) * t ^ 2 * k + (4422 : ℚ) * t ^ 2 * k ^ 2 + (132 : ℚ) * t ^ 2 * k ^ 3 + (-12 : ℚ) * t ^ 2 * k ^ 4 + (73503 : ℚ) * t ^ 3 + (27252 : ℚ) * t ^ 3 * k + (2970 : ℚ) * t ^ 3 * k ^ 2 + (50922 : ℚ) * t ^ 4 + (13500 : ℚ) * t ^ 4 * k + (648 : ℚ) * t ^ 4 * k ^ 2 + (18873 : ℚ) * t ^ 5 + (2592 : ℚ) * t ^ 5 * k + (2916 : ℚ) * t ^ 6)
  | true, 0 => ((27300 : ℚ) + (-15590 : ℚ) * k + (3196 : ℚ) * k ^ 2 + (-274 : ℚ) * k ^ 3 + (8 : ℚ) * k ^ 4 + (124680 : ℚ) * t + (-62863 : ℚ) * t * k + (11177 : ℚ) * t * k ^ 2 + (-809 : ℚ) * t * k ^ 3 + (19 : ℚ) * t * k ^ 4 + (226605 : ℚ) * t ^ 2 + (-96210 : ℚ) * t ^ 2 * k + (13857 : ℚ) * t ^ 2 * k ^ 2 + (-762 : ℚ) * t ^ 2 * k ^ 3 + (12 : ℚ) * t ^ 2 * k ^ 4 + (210555 : ℚ) * t ^ 3 + (-69867 : ℚ) * t ^ 3 * k + (7128 : ℚ) * t ^ 3 * k ^ 2 + (-216 : ℚ) * t ^ 3 * k ^ 3 + (106083 : ℚ) * t ^ 4 + (-24246 : ℚ) * t ^ 4 * k + (1296 : ℚ) * t ^ 4 * k ^ 2 + (27621 : ℚ) * t ^ 5 + (-3240 : ℚ) * t ^ 5 * k + (2916 : ℚ) * t ^ 6)
  | true, 1 => ((55188 : ℚ) + (-3726 : ℚ) * k + (-3828 : ℚ) * k ^ 2 + (630 : ℚ) * k ^ 3 + (-24 : ℚ) * k ^ 4 + (271368 : ℚ) * t + (-25059 : ℚ) * t * k + (-11931 : ℚ) * t * k ^ 2 + (1803 : ℚ) * t * k ^ 3 + (-57 : ℚ) * t * k ^ 4 + (529209 : ℚ) * t ^ 2 + (-54882 : ℚ) * t ^ 2 * k + (-12771 : ℚ) * t ^ 2 * k ^ 2 + (1638 : ℚ) * t ^ 2 * k ^ 3 + (-36 : ℚ) * t ^ 2 * k ^ 4 + (527175 : ℚ) * t ^ 3 + (-53703 : ℚ) * t ^ 3 * k + (-5184 : ℚ) * t ^ 3 * k ^ 2 + (432 : ℚ) * t ^ 3 * k ^ 3 + (283743 : ℚ) * t ^ 4 + (-23814 : ℚ) * t ^ 4 * k + (-648 : ℚ) * t ^ 4 * k ^ 2 + (78489 : ℚ) * t ^ 5 + (-3888 : ℚ) * t ^ 5 * k + (8748 : ℚ) * t ^ 6)
  | true, 2 => ((36204 : ℚ) + (8142 : ℚ) * k + (-12 : ℚ) * k ^ 2 + (-438 : ℚ) * k ^ 3 + (24 : ℚ) * k ^ 4 + (181752 : ℚ) * t + (38259 : ℚ) * t * k + (-2277 : ℚ) * t * k ^ 2 + (-1179 : ℚ) * t * k ^ 3 + (57 : ℚ) * t * k ^ 4 + (372951 : ℚ) * t ^ 2 + (64314 : ℚ) * t ^ 2 * k + (-5805 : ℚ) * t ^ 2 * k ^ 2 + (-990 : ℚ) * t ^ 2 * k ^ 3 + (36 : ℚ) * t ^ 2 * k ^ 4 + (398817 : ℚ) * t ^ 3 + (49167 : ℚ) * t ^ 3 * k + (-4968 : ℚ) * t ^ 3 * k ^ 2 + (-216 : ℚ) * t ^ 3 * k ^ 3 + (234009 : ℚ) * t ^ 4 + (16686 : ℚ) * t ^ 4 * k + (-1296 : ℚ) * t ^ 4 * k ^ 2 + (71199 : ℚ) * t ^ 5 + (1944 : ℚ) * t ^ 5 * k + (8748 : ℚ) * t ^ 6)
  | true, 3 => ((6972 : ℚ) + (3782 : ℚ) * k + (644 : ℚ) * k ^ 2 + (82 : ℚ) * k ^ 3 + (-8 : ℚ) * k ^ 4 + (37488 : ℚ) * t + (17383 : ℚ) * t * k + (3031 : ℚ) * t * k ^ 2 + (185 : ℚ) * t * k ^ 3 + (-19 : ℚ) * t * k ^ 4 + (81183 : ℚ) * t ^ 2 + (32694 : ℚ) * t ^ 2 * k + (4719 : ℚ) * t ^ 2 * k ^ 2 + (114 : ℚ) * t ^ 2 * k ^ 3 + (-12 : ℚ) * t ^ 2 * k ^ 4 + (92565 : ℚ) * t ^ 3 + (30735 : ℚ) * t ^ 3 * k + (3024 : ℚ) * t ^ 3 * k ^ 2 + (59265 : ℚ) * t ^ 4 + (14310 : ℚ) * t ^ 4 * k + (648 : ℚ) * t ^ 4 * k ^ 2 + (20331 : ℚ) * t ^ 5 + (2592 : ℚ) * t ^ 5 * k + (2916 : ℚ) * t ^ 6)
  | _, _ => 0

def WWc (t k : ℚ) (e : Bool) (i : ℕ) : ℚ := WN t k e i / WD t k

/-- `a = 2d + 2κ + e` with `d = 3t + 4`. -/
def aa (t k : ℚ) : Bool → ℚ
  | false => 6 * t + 8 + 2 * k
  | true => 6 * t + 9 + 2 * k
/-- `b = 2m + 1 - a` with `m = 6t + 11`. -/
def bb (t k : ℚ) : Bool → ℚ
  | false => 6 * t + 15 - 2 * k
  | true => 6 * t + 14 - 2 * k
def mm (t : ℚ) : ℚ := 6 * t + 11
/-- `C(2m+1, 3)`. -/
def Ntot (t : ℚ) : ℚ := (12 * t + 23) * (12 * t + 22) * (12 * t + 21) / 6
/-- `|D| = (6t + 11)(4t + 7)` design triangles. -/
def nD (t : ℚ) : ℚ := (6 * t + 11) * (4 * t + 7)
def rho (t : ℚ) : ℚ := nD t / Ntot t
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
def eps (t k : ℚ) (e : Bool) (i : ℕ) : ℚ := WWc t k e i - rho t * NN t k e i
def term (t k : ℚ) (e : Bool) (i : ℕ) : ℚ := eps t k e i * UU t k e i
def exprB (t k : ℚ) (e b₀ b₁ b₂ b₃ : Bool) : ℚ :=
  base t k e - ((if b₀ then term t k e 0 else 0) + (if b₁ then term t k e 1 else 0) +
    (if b₂ then term t k e 2 else 0) + (if b₃ then term t k e 3 else 0))

lemma WD_pos (t k : ℚ) (ht : 0 ≤ t) (hk : k < 9 * t + 17) : 0 < WD t k := by
  unfold WD
  have h1 : (0 : ℚ) < 9 * t + 17 - k := by linarith
  have h2 : (0 : ℚ) < t + 1 := by linarith
  have h3 : (0 : ℚ) < 3 * t + 2 := by linarith
  have h4 : (0 : ℚ) < 3 * t + 4 := by linarith
  positivity

lemma Ntot_pos (t : ℚ) (ht : 0 ≤ t) : 0 < Ntot t := by
  unfold Ntot
  have h1 : (0 : ℚ) < 12 * t + 23 := by linarith
  have h2 : (0 : ℚ) < 12 * t + 22 := by linarith
  have h3 : (0 : ℚ) < 12 * t + 21 := by linarith
  positivity

lemma rho_nonneg (t : ℚ) (ht : 0 ≤ t) : 0 ≤ rho t := by
  unfold rho nD
  have := Ntot_pos t ht
  have : (0 : ℚ) ≤ (6 * t + 11) * (4 * t + 7) := by nlinarith
  positivity

theorem exprB_eq (t k : ℚ) (e : Bool) :
    base t k e - ∑ i ∈ Finset.range 4, (if 0 < eps t k e i then eps t k e i * UU t k e i else 0) =
      exprB t k e (decide (0 < eps t k e 0)) (decide (0 < eps t k e 1)) (decide (0 < eps t k e 2))
        (decide (0 < eps t k e 3)) := by
  simp only [exprB, term, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, decide_eq_true_eq]

open Tuza32.Cert

/-! ### Links by coefficient arithmetic (`margin_link`, MarginLink.lean) -/

def lA : Bool → BP
  | false => [[8, 6], [2]]
  | true => [[9, 6], [2]]
def lB : Bool → BP
  | false => [[15, 6], [-2]]
  | true => [[14, 6], [-2]]
def lM : BP := [[11, 6]]
def lRN : BP := [[462, 516, 144]]
def lRD : BP := [[10626, 17412, 9504, 1728]]
theorem aa_poly (t k : ℚ) (e : Bool) : aa t k e = poly (lA e) t k := by
  cases e <;> (simp only [aa, bb, mm, lA, lB, lM, poly, uni, ev]; push_cast; ring)
theorem bb_poly (t k : ℚ) (e : Bool) : bb t k e = poly (lB e) t k := by
  cases e <;> (simp only [aa, bb, mm, lA, lB, lM, poly, uni, ev]; push_cast; ring)
theorem mm_poly (t k : ℚ) : mm t = poly lM t k := by
  simp only [aa, bb, mm, lA, lB, lM, poly, uni, ev]; push_cast; ring
theorem RD_poly (t k : ℚ) : poly lRD t k = 6 * Ntot t := by
  simp only [lRD, Ntot, poly, uni, ev]; push_cast; ring
theorem rho_poly (t k : ℚ) : rho t = poly lRN t k / poly lRD t k := by
  rw [rho, nD, Ntot, div_div_eq_mul_div]
  congr 1 <;> (simp only [lRN, lRD, poly, uni, ev]; push_cast; ring)
def lWD : BP := [[1632, 6168, 8316, 4752, 972], [-96, -312, -324, -108]]
def lW : Bool → ℕ → BP
  | false, 0 => [[34944, 155592, 273414, 243873, 117342, 29079, 2916], [-18376, -72850, -108648, -76212, -25380, -3240], [3508, 12155, 14802, 7398, 1296], [-284, -836, -780, -216], [8, 19, 12]]
  | false, 1 => [[55104, 274776, 542214, 543645, 292086, 79947, 8748], [24, -12378, -40608, -47628, -23004, -3888], [-4572, -14241, -14958, -5778, -648], [660, 1884, 1692, 432], [-24, -57, -36]]
  | false, 2 => [[31392, 159840, 334998, 368091, 222750, 69741, 8748], [7944, 38850, 67644, 52920, 17820, 1944], [540, -591, -4266, -4590, -1296], [-468, -1260, -1044, -216], [24, 57, 36]]
  | false, 3 => [[4224, 25080, 59322, 73503, 50922, 18873, 2916], [3016, 14098, 27528, 27252, 13500, 2592], [524, 2677, 4422, 2970, 648], [92, 212, 132], [-8, -19, -12]]
  | true, 0 => [[27300, 124680, 226605, 210555, 106083, 27621, 2916], [-15590, -62863, -96210, -69867, -24246, -3240], [3196, 11177, 13857, 7128, 1296], [-274, -809, -762, -216], [8, 19, 12]]
  | true, 1 => [[55188, 271368, 529209, 527175, 283743, 78489, 8748], [-3726, -25059, -54882, -53703, -23814, -3888], [-3828, -11931, -12771, -5184, -648], [630, 1803, 1638, 432], [-24, -57, -36]]
  | true, 2 => [[36204, 181752, 372951, 398817, 234009, 71199, 8748], [8142, 38259, 64314, 49167, 16686, 1944], [-12, -2277, -5805, -4968, -1296], [-438, -1179, -990, -216], [24, 57, 36]]
  | true, 3 => [[6972, 37488, 81183, 92565, 59265, 20331, 2916], [3782, 17383, 32694, 30735, 14310, 2592], [644, 3031, 4719, 3024, 648], [82, 185, 114], [-8, -19, -12]]
  | _, _ => []
theorem WD_poly (t k : ℚ) : poly lWD t k = WD t k := by
  simp only [lWD, WD, poly, uni, ev]; push_cast; ring
theorem W_poly_0_0 (t k : ℚ) :
    WWc t k false 0 = poly (lW false 0) t k / poly lWD t k := by
  unfold WWc
  congr 1 <;> (simp only [WN, WD, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_0_1 (t k : ℚ) :
    WWc t k false 1 = poly (lW false 1) t k / poly lWD t k := by
  unfold WWc
  congr 1 <;> (simp only [WN, WD, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_0_2 (t k : ℚ) :
    WWc t k false 2 = poly (lW false 2) t k / poly lWD t k := by
  unfold WWc
  congr 1 <;> (simp only [WN, WD, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_0_3 (t k : ℚ) :
    WWc t k false 3 = poly (lW false 3) t k / poly lWD t k := by
  unfold WWc
  congr 1 <;> (simp only [WN, WD, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_1_0 (t k : ℚ) :
    WWc t k true 0 = poly (lW true 0) t k / poly lWD t k := by
  unfold WWc
  congr 1 <;> (simp only [WN, WD, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_1_1 (t k : ℚ) :
    WWc t k true 1 = poly (lW true 1) t k / poly lWD t k := by
  unfold WWc
  congr 1 <;> (simp only [WN, WD, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_1_2 (t k : ℚ) :
    WWc t k true 2 = poly (lW true 2) t k / poly lWD t k := by
  unfold WWc
  congr 1 <;> (simp only [WN, WD, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_1_3 (t k : ℚ) :
    WWc t k true 3 = poly (lW true 3) t k / poly lWD t k := by
  unfold WWc
  congr 1 <;> (simp only [WN, WD, lW, lWD, poly, uni, ev]; push_cast; ring)
def dat (e : Bool) : MData := ⟨lA e, lB e, lM, lRN, lRD, lWD, lW e 0, lW e 1, lW e 2, lW e 3⟩

theorem link0 (t k : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : BP) (hN : Ntot t ≠ 0) (hX : WD t k ≠ 0)
    (ha1 : aa t k false - 1 ≠ 0) (ha2 : aa t k false - 2 ≠ 0) (hb1 : bb t k false - 1 ≠ 0)
    (hb2 : bb t k false - 2 ≠ 0) (hden : poly den t k ≠ 0)
    (hc : marginCheck (dat false) b₀ b₁ b₂ b₃ num den = true) :
    exprB t k false b₀ b₁ b₂ b₃ = poly num t k / poly den t k := by
  have hg : exprB t k false b₀ b₁ b₂ b₃ = gExpr (aa t k false) (bb t k false) (mm t) (rho t)
      (WWc t k false 0) (WWc t k false 1) (WWc t k false 2) (WWc t k false 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t k, rho_poly t k, W_poly_0_0 t k, W_poly_0_1 t k, W_poly_0_2 t k, W_poly_0_3 t k]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t k ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t k ≠ 0 := by rw [WD_poly]; exact hX
  exact margin_link (dat false) t k b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2 hb1 hb2 hden hc

theorem linkK0 (t : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : List ℤ) (hN : Ntot t ≠ 0) (hX : WD t 2 ≠ 0)
    (ha1 : aa t 2 false - 1 ≠ 0) (ha2 : aa t 2 false - 2 ≠ 0) (hb1 : bb t 2 false - 1 ≠ 0)
    (hb2 : bb t 2 false - 2 ≠ 0) (hden : uni den t ≠ 0)
    (hc : marginCheck ((dat false).at 2) b₀ b₁ b₂ b₃ [num] [den] = true) :
    exprB t 2 false b₀ b₁ b₂ b₃ = uni num t / uni den t := by
  have hg : exprB t 2 false b₀ b₁ b₂ b₃ = gExpr (aa t 2 false) (bb t 2 false) (mm t) (rho t)
      (WWc t 2 false 0) (WWc t 2 false 1) (WWc t 2 false 2) (WWc t 2 false 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t 2, rho_poly t 2, W_poly_0_0 t 2, W_poly_0_1 t 2, W_poly_0_2 t 2, W_poly_0_3 t 2]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t 2 ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t 2 ≠ 0 := by rw [WD_poly]; exact hX
  exact margin_link_at (dat false) 2 t 2 (by norm_num) b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2
    hb1 hb2 hden hc

theorem link1 (t k : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : BP) (hN : Ntot t ≠ 0) (hX : WD t k ≠ 0)
    (ha1 : aa t k true - 1 ≠ 0) (ha2 : aa t k true - 2 ≠ 0) (hb1 : bb t k true - 1 ≠ 0)
    (hb2 : bb t k true - 2 ≠ 0) (hden : poly den t k ≠ 0)
    (hc : marginCheck (dat true) b₀ b₁ b₂ b₃ num den = true) :
    exprB t k true b₀ b₁ b₂ b₃ = poly num t k / poly den t k := by
  have hg : exprB t k true b₀ b₁ b₂ b₃ = gExpr (aa t k true) (bb t k true) (mm t) (rho t)
      (WWc t k true 0) (WWc t k true 1) (WWc t k true 2) (WWc t k true 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t k, rho_poly t k, W_poly_1_0 t k, W_poly_1_1 t k, W_poly_1_2 t k, W_poly_1_3 t k]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t k ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t k ≠ 0 := by rw [WD_poly]; exact hX
  exact margin_link (dat true) t k b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2 hb1 hb2 hden hc

theorem linkK1 (t : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : List ℤ) (hN : Ntot t ≠ 0) (hX : WD t 2 ≠ 0)
    (ha1 : aa t 2 true - 1 ≠ 0) (ha2 : aa t 2 true - 2 ≠ 0) (hb1 : bb t 2 true - 1 ≠ 0)
    (hb2 : bb t 2 true - 2 ≠ 0) (hden : uni den t ≠ 0)
    (hc : marginCheck ((dat true).at 2) b₀ b₁ b₂ b₃ [num] [den] = true) :
    exprB t 2 true b₀ b₁ b₂ b₃ = uni num t / uni den t := by
  have hg : exprB t 2 true b₀ b₁ b₂ b₃ = gExpr (aa t 2 true) (bb t 2 true) (mm t) (rho t)
      (WWc t 2 true 0) (WWc t 2 true 1) (WWc t 2 true 2) (WWc t 2 true 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t 2, rho_poly t 2, W_poly_1_0 t 2, W_poly_1_1 t 2, W_poly_1_2 t 2, W_poly_1_3 t 2]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t 2 ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t 2 ≠ 0 := by rw [WD_poly]; exact hX
  exact margin_link_at (dat true) 2 t 2 (by norm_num) b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2
    hb1 hb2 hden hc

end Tuza32.Margin.C0

end
