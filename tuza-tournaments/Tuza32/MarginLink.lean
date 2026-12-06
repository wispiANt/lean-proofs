module

public import Tuza32.CertSound

@[expose] public section

/-!
# Margin links by coefficient arithmetic

Every margin family writes its certificate expression the same way: `base` minus the selected terms
`(Wᵢ - ρ Nᵢ) Uᵢ`, with `a = |O|`, `b = |I|`, `m`, `ρ` and the weights `Wᵢ` its own. `gExpr` is that
expression with those quantities as arguments. `gExpr_eq` puts it over the common denominator
`24 ρd wd (a-1)(a-2)(b-1)(b-2)`, once for all families (`ρ = ρn/ρd`, `Wᵢ = wᵢ/wd`).

`margin_link` proves a link `gExpr … = num/den` from one check on integer coefficient lists
(`marginCheck`, evaluated by the kernel): the numerator over the common denominator, times `den`,
equals `num` times the common denominator.
-/

namespace Tuza32.Cert

/-- Bivariate coefficient lists, as in `poly`: the outer list holds the `κ` coefficients. -/
abbrev BP := List (List ℤ)

theorem uni_zadd (p q : List ℤ) (t : ℚ) : uni (zadd p q) t = uni p t + uni q t := by
  induction p generalizing q with
  | nil => simp [zadd, uni, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [zadd, uni, ev]
    | cons b q =>
      simp only [zadd, uni, ev, Int.cast_add] at *
      rw [ih]
      ring

theorem uni_zscale (i : ℤ) (p : List ℤ) (t : ℚ) : uni (zscale i p) t = i * uni p t := by
  induction p with
  | nil => simp [uni, ev, zscale]
  | cons a p ih => simp only [uni, ev, zscale, List.map_cons, Int.cast_mul] at *; rw [ih]; ring

def umul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => zadd (zscale a q) (0 :: umul p q)

theorem uni_umul (p q : List ℤ) (t : ℚ) : uni (umul p q) t = uni p t * uni q t := by
  induction p with
  | nil => simp [umul, uni, ev]
  | cons a p ih =>
    have h0 : uni (0 :: umul p q) t = t * uni (umul p q) t := by simp [uni, ev]
    rw [umul, uni_zadd, uni_zscale, h0, ih]
    simp only [uni, ev]
    ring

def padd : BP → BP → BP
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => zadd a b :: padd p q

theorem poly_padd (p q : BP) (t k : ℚ) : poly (padd p q) t k = poly p t k + poly q t k := by
  induction p generalizing q with
  | nil => simp [padd, poly, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, poly, ev]
    | cons b q =>
      simp only [padd, poly, ev, uni_zadd] at *
      rw [ih]
      ring

def pscale (c : ℤ) (p : BP) : BP := p.map (zscale c)

theorem poly_pscale (c : ℤ) (p : BP) (t k : ℚ) : poly (pscale c p) t k = c * poly p t k := by
  induction p with
  | nil => simp [pscale, poly, ev]
  | cons a p ih =>
    simp only [pscale, List.map_cons, poly, ev, uni_zscale] at *
    rw [ih]
    ring

def pmul : BP → BP → BP
  | [], _ => []
  | a :: p, q => padd (q.map (umul a)) ([] :: pmul p q)

theorem poly_map_umul (a : List ℤ) (q : BP) (t k : ℚ) :
    poly (q.map (umul a)) t k = uni a t * poly q t k := by
  induction q with
  | nil => simp [poly, ev]
  | cons b q ih =>
    simp only [List.map_cons, poly, ev, uni_umul] at *
    rw [ih]
    ring

theorem poly_pmul (p q : BP) (t k : ℚ) : poly (pmul p q) t k = poly p t k * poly q t k := by
  induction p with
  | nil => simp [pmul, poly, ev]
  | cons a p ih =>
    have h0 : poly ([] :: pmul p q) t k = k * poly (pmul p q) t k := by simp [poly, ev, uni]
    rw [pmul, poly_padd, poly_map_umul, h0, ih]
    simp only [poly, ev]
    ring

def psub (p q : BP) : BP := padd p (pscale (-1) q)

theorem poly_psub (p q : BP) (t k : ℚ) : poly (psub p q) t k = poly p t k - poly q t k := by
  rw [psub, poly_padd, poly_pscale]
  push_cast
  ring

/-- The constant `c`. -/
def pc (c : ℤ) : BP := [[c]]

theorem poly_pc (c : ℤ) (t k : ℚ) : poly (pc c) t k = c := by simp [pc, poly, uni, ev]

theorem poly_single (p : List ℤ) (t k : ℚ) : poly [p] t k = uni p t := by simp [poly, ev]

def zzero : List ℤ → Bool
  | [] => true
  | a :: p => a == 0 && zzero p

def pzero : BP → Bool
  | [] => true
  | a :: p => zzero a && pzero p

theorem uni_of_zzero (p : List ℤ) (h : zzero p = true) (t : ℚ) : uni p t = 0 := by
  induction p with
  | nil => simp [uni, ev]
  | cons a p ih =>
    simp only [zzero, Bool.and_eq_true, beq_iff_eq] at h
    simp only [uni, ev] at *
    rw [ih h.2, h.1]
    simp

theorem poly_of_pzero (p : BP) (h : pzero p = true) (t k : ℚ) : poly p t k = 0 := by
  induction p with
  | nil => simp [poly, ev]
  | cons a p ih =>
    simp only [pzero, Bool.and_eq_true] at h
    simp only [poly, ev] at *
    rw [ih h.2, uni_of_zzero a h.1]
    simp

/-! ## The certificate expression of a margin family -/

def gLL (a m : ℚ) : ℚ := (2 * m + 1) * m * (m - 1) / 2 + (2 * m + 1) * (a - m - 1) ^ 2 / 2
def gBase (a m ρ : ℚ) : ℚ := m + ρ * gLL a m - (m * (m + 1) / 2 - 1)
def gNN (a b : ℚ) : ℕ → ℚ
  | 0 => b * (b - 1) * (b - 2) / 6
  | 1 => a * b * (b - 1) / 2
  | 2 => a * (a - 1) * b / 2
  | _ => a * (a - 1) * (a - 2) / 6
def gUU (a b : ℚ) : ℕ → ℚ
  | 0 => (b + 1) / (4 * (b - 2))
  | 1 => b / (2 * (b - 1))
  | 2 => a / (2 * (a - 1))
  | _ => (a + 1) / (4 * (a - 2))
def gTerm (a b ρ w : ℚ) (i : ℕ) : ℚ := (w - ρ * gNN a b i) * gUU a b i
def gExpr (a b m ρ w₀ w₁ w₂ w₃ : ℚ) (b₀ b₁ b₂ b₃ : Bool) : ℚ :=
  gBase a m ρ - ((if b₀ then gTerm a b ρ w₀ 0 else 0) + (if b₁ then gTerm a b ρ w₁ 1 else 0) +
    (if b₂ then gTerm a b ρ w₂ 2 else 0) + (if b₃ then gTerm a b ρ w₃ 3 else 0))

/-! ## Over the common denominator -/

def gP (a b : ℚ) : ℚ := (a - 1) * (a - 2) * (b - 1) * (b - 2)
def gB (a b m rn rd wd : ℚ) : ℚ :=
  12 * wd * gP a b * (2 * rd * m + rn * ((2 * m + 1) * m * (m - 1) + (2 * m + 1) * (a - m - 1) ^ 2) -
    rd * (m * (m + 1) - 2))
def gT (a b rn rd wd w : ℚ) : ℕ → ℚ
  | 0 => (6 * w * rd - wd * rn * (b * (b - 1) * (b - 2))) * (b + 1) * ((a - 1) * (a - 2) * (b - 1))
  | 1 => 6 * ((2 * w * rd - wd * rn * (a * b * (b - 1))) * b * ((a - 1) * (a - 2) * (b - 2)))
  | 2 => 6 * ((2 * w * rd - wd * rn * (a * (a - 1) * b)) * a * ((a - 2) * (b - 1) * (b - 2)))
  | _ => (6 * w * rd - wd * rn * (a * (a - 1) * (a - 2))) * (a + 1) * ((a - 1) * (b - 1) * (b - 2))
def gNum (a b m rn rd wd w₀ w₁ w₂ w₃ : ℚ) (b₀ b₁ b₂ b₃ : Bool) : ℚ :=
  gB a b m rn rd wd - ((if b₀ then gT a b rn rd wd w₀ 0 else 0) + (if b₁ then gT a b rn rd wd w₁ 1 else 0) +
    (if b₂ then gT a b rn rd wd w₂ 2 else 0) + (if b₃ then gT a b rn rd wd w₃ 3 else 0))

section
variable {a b m rn rd wd : ℚ} (hrd : rd ≠ 0) (hwd : wd ≠ 0) (ha1 : a - 1 ≠ 0) (ha2 : a - 2 ≠ 0)
  (hb1 : b - 1 ≠ 0) (hb2 : b - 2 ≠ 0)
include hrd hwd ha1 ha2 hb1 hb2

theorem gBase_eq : gBase a m (rn / rd) = gB a b m rn rd wd / (24 * rd * wd * gP a b) := by
  unfold gBase gLL gB gP
  field_simp
  ring

theorem gTerm_eq (w : ℚ) (i : ℕ) (hi : i < 4) :
    gTerm a b (rn / rd) (w / wd) i = gT a b rn rd wd w i / (24 * rd * wd * gP a b) := by
  unfold gTerm gP
  rcases i with _ | _ | _ | _ | i
  · simp only [gNN, gUU, gT]; field_simp; ring
  · simp only [gNN, gUU, gT]; field_simp; ring
  · simp only [gNN, gUU, gT]; field_simp; ring
  · simp only [gNN, gUU, gT]; field_simp; ring
  · omega

theorem gExpr_eq (w₀ w₁ w₂ w₃ : ℚ) (b₀ b₁ b₂ b₃ : Bool) :
    gExpr a b m (rn / rd) (w₀ / wd) (w₁ / wd) (w₂ / wd) (w₃ / wd) b₀ b₁ b₂ b₃ =
      gNum a b m rn rd wd w₀ w₁ w₂ w₃ b₀ b₁ b₂ b₃ / (24 * rd * wd * gP a b) := by
  unfold gExpr gNum
  rw [gBase_eq hrd hwd ha1 ha2 hb1 hb2, gTerm_eq hrd hwd ha1 ha2 hb1 hb2 w₀ 0 (by norm_num),
    gTerm_eq hrd hwd ha1 ha2 hb1 hb2 w₁ 1 (by norm_num), gTerm_eq hrd hwd ha1 ha2 hb1 hb2 w₂ 2 (by norm_num),
    gTerm_eq hrd hwd ha1 ha2 hb1 hb2 w₃ 3 (by norm_num)]
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp only [if_true, if_false, Bool.false_eq_true] <;> ring

end

/-! ## The same over coefficient lists -/

/-- A margin family's quantities as coefficient lists: `a`, `b`, `m`, `ρ = RN/RD`,
`Wᵢ = Wᵢ/WD`. -/
structure MData where
  A : BP
  B : BP
  M : BP
  RN : BP
  RD : BP
  WD : BP
  W₀ : BP
  W₁ : BP
  W₂ : BP
  W₃ : BP

namespace MData

def lP (d : MData) : BP :=
  pmul (pmul (psub d.A (pc 1)) (psub d.A (pc 2))) (pmul (psub d.B (pc 1)) (psub d.B (pc 2)))

def lB (d : MData) : BP :=
  let m2 := padd (pscale 2 d.M) (pc 1)
  let x := psub (psub d.A d.M) (pc 1)
  pscale 12 (pmul (pmul d.WD d.lP)
    (psub (padd (pscale 2 (pmul d.RD d.M)) (pmul d.RN (padd (pmul (pmul m2 d.M) (psub d.M (pc 1)))
      (pmul m2 (pmul x x))))) (pmul d.RD (psub (pmul d.M (padd d.M (pc 1))) (pc 2)))))

def lT (d : MData) (w : BP) : ℕ → BP
  | 0 =>
    let b := d.B
    let a := d.A
    pmul (pmul (psub (pscale 6 (pmul w d.RD)) (pmul (pmul d.WD d.RN) (pmul (pmul b (psub b (pc 1)))
      (psub b (pc 2))))) (padd b (pc 1))) (pmul (pmul (psub a (pc 1)) (psub a (pc 2))) (psub b (pc 1)))
  | 1 =>
    let b := d.B
    let a := d.A
    pscale 6 (pmul (pmul (psub (pscale 2 (pmul w d.RD)) (pmul (pmul d.WD d.RN) (pmul (pmul a b)
      (psub b (pc 1))))) b) (pmul (pmul (psub a (pc 1)) (psub a (pc 2))) (psub b (pc 2))))
  | 2 =>
    let b := d.B
    let a := d.A
    pscale 6 (pmul (pmul (psub (pscale 2 (pmul w d.RD)) (pmul (pmul d.WD d.RN) (pmul (pmul a
      (psub a (pc 1))) b))) a) (pmul (pmul (psub a (pc 2)) (psub b (pc 1))) (psub b (pc 2))))
  | _ =>
    let b := d.B
    let a := d.A
    pmul (pmul (psub (pscale 6 (pmul w d.RD)) (pmul (pmul d.WD d.RN) (pmul (pmul a (psub a (pc 1)))
      (psub a (pc 2))))) (padd a (pc 1))) (pmul (pmul (psub a (pc 1)) (psub b (pc 1))) (psub b (pc 2)))

def sel (c : Bool) (p : BP) : BP := if c then p else []

def lNum (d : MData) (b₀ b₁ b₂ b₃ : Bool) : BP :=
  psub d.lB (padd (padd (padd (sel b₀ (d.lT d.W₀ 0)) (sel b₁ (d.lT d.W₁ 1))) (sel b₂ (d.lT d.W₂ 2)))
    (sel b₃ (d.lT d.W₃ 3)))

def lDen (d : MData) : BP := pscale 24 (pmul (pmul d.RD d.WD) d.lP)

end MData

/-- The link check: `lNum · den = num · lDen` as polynomials. -/
def marginCheck (d : MData) (b₀ b₁ b₂ b₃ : Bool) (num den : BP) : Bool :=
  pzero (psub (pmul (d.lNum b₀ b₁ b₂ b₃) den) (pmul num d.lDen))

section
variable (d : MData) (t k : ℚ)

theorem poly_lP : (poly d.lP t k) = gP (poly d.A t k) (poly d.B t k) := by
  simp only [MData.lP, poly_pmul, poly_psub, poly_pc, gP]
  push_cast
  ring

theorem poly_lB : (poly d.lB t k) = gB (poly d.A t k) (poly d.B t k) (poly d.M t k) (poly d.RN t k) (poly d.RD t k) (poly d.WD t k) := by
  simp only [MData.lB, poly_pmul, poly_psub, poly_padd, poly_pscale, poly_pc, poly_lP, gB]
  push_cast
  ring

theorem poly_lT (w : BP) (i : ℕ) :
    (poly (d.lT w i) t k) = gT (poly d.A t k) (poly d.B t k) (poly d.RN t k) (poly d.RD t k) (poly d.WD t k) (poly w t k) i := by
  rcases i with _ | _ | _ | _ | i
  all_goals
    simp only [MData.lT, gT, poly_pmul, poly_psub, poly_padd, poly_pscale, poly_pc]
    push_cast
    ring

theorem poly_sel (c : Bool) (p : BP) : (poly (MData.sel c p) t k) = if c then (poly p t k) else 0 := by
  cases c <;> simp [MData.sel, poly, ev]

theorem poly_lNum (b₀ b₁ b₂ b₃ : Bool) :
    (poly (d.lNum b₀ b₁ b₂ b₃) t k) = gNum (poly d.A t k) (poly d.B t k) (poly d.M t k) (poly d.RN t k) (poly d.RD t k) (poly d.WD t k)
      (poly d.W₀ t k) (poly d.W₁ t k) (poly d.W₂ t k) (poly d.W₃ t k) b₀ b₁ b₂ b₃ := by
  simp only [MData.lNum, gNum, poly_psub, poly_padd, poly_sel, poly_lB, poly_lT]

theorem poly_lDen : (poly d.lDen t k) = 24 * (poly d.RD t k) * (poly d.WD t k) * gP (poly d.A t k) (poly d.B t k) := by
  simp only [MData.lDen, poly_pscale, poly_pmul, poly_lP]
  push_cast
  ring

/-- **A margin link from one coefficient check.** -/
theorem margin_link (b₀ b₁ b₂ b₃ : Bool) (num den : BP)
    (hrd : (poly d.RD t k) ≠ 0) (hwd : (poly d.WD t k) ≠ 0) (ha1 : (poly d.A t k) - 1 ≠ 0) (ha2 : (poly d.A t k) - 2 ≠ 0)
    (hb1 : (poly d.B t k) - 1 ≠ 0) (hb2 : (poly d.B t k) - 2 ≠ 0) (hden : (poly den t k) ≠ 0)
    (hc : marginCheck d b₀ b₁ b₂ b₃ num den = true) :
    gExpr (poly d.A t k) (poly d.B t k) (poly d.M t k) ((poly d.RN t k) / (poly d.RD t k)) ((poly d.W₀ t k) / (poly d.WD t k))
      ((poly d.W₁ t k) / (poly d.WD t k)) ((poly d.W₂ t k) / (poly d.WD t k)) ((poly d.W₃ t k) / (poly d.WD t k)) b₀ b₁ b₂ b₃ =
      (poly num t k) / (poly den t k) := by
  have hP : gP (poly d.A t k) (poly d.B t k) ≠ 0 := by
    unfold gP; exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 ha2) hb1) hb2
  have hD : 24 * (poly d.RD t k) * (poly d.WD t k) * gP (poly d.A t k) (poly d.B t k) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hrd) hwd) hP
  rw [gExpr_eq hrd hwd ha1 ha2 hb1 hb2, div_eq_div_iff hD hden]
  have h := poly_of_pzero _ hc t k
  rw [poly_psub, poly_pmul, poly_pmul, poly_lNum, poly_lDen] at h
  linear_combination h

end

/-! ## Links at a fixed `κ = c` -/

/-- The polynomial at `κ = c`, as a polynomial in `t`. -/
def ksub (c : ℤ) : BP → List ℤ
  | [] => []
  | a :: p => zadd a (zscale c (ksub c p))

theorem uni_ksub (c : ℤ) (p : BP) (t k : ℚ) (hk : k = c) : uni (ksub c p) t = poly p t k := by
  induction p with
  | nil => simp [ksub, uni, poly, ev]
  | cons a p ih =>
    rw [ksub, uni_zadd, uni_zscale, ih]
    simp only [poly, ev, hk]

/-- A family's lists at `κ = c`. -/
def MData.at (d : MData) (c : ℤ) : MData :=
  ⟨[ksub c d.A], [ksub c d.B], [ksub c d.M], [ksub c d.RN], [ksub c d.RD], [ksub c d.WD], [ksub c d.W₀],
    [ksub c d.W₁], [ksub c d.W₂], [ksub c d.W₃]⟩

/-- **A margin link at `κ = c`**, with univariate certificate lists. -/
theorem margin_link_at (d : MData) (c : ℤ) (t k : ℚ) (hk : k = c) (b₀ b₁ b₂ b₃ : Bool) (num den : List ℤ)
    (hrd : poly d.RD t k ≠ 0) (hwd : poly d.WD t k ≠ 0) (ha1 : poly d.A t k - 1 ≠ 0)
    (ha2 : poly d.A t k - 2 ≠ 0) (hb1 : poly d.B t k - 1 ≠ 0) (hb2 : poly d.B t k - 2 ≠ 0)
    (hden : uni den t ≠ 0) (hc : marginCheck (d.at c) b₀ b₁ b₂ b₃ [num] [den] = true) :
    gExpr (poly d.A t k) (poly d.B t k) (poly d.M t k) (poly d.RN t k / poly d.RD t k)
      (poly d.W₀ t k / poly d.WD t k) (poly d.W₁ t k / poly d.WD t k) (poly d.W₂ t k / poly d.WD t k)
      (poly d.W₃ t k / poly d.WD t k) b₀ b₁ b₂ b₃ = uni num t / uni den t := by
  have e := fun p => uni_ksub c p t k hk
  have h := margin_link (d.at c) t k b₀ b₁ b₂ b₃ [num] [den]
    (by simp only [MData.at, poly_single, e]; exact hrd) (by simp only [MData.at, poly_single, e]; exact hwd)
    (by simp only [MData.at, poly_single, e]; exact ha1) (by simp only [MData.at, poly_single, e]; exact ha2)
    (by simp only [MData.at, poly_single, e]; exact hb1) (by simp only [MData.at, poly_single, e]; exact hb2)
    (by rw [poly_single]; exact hden) hc
  simp only [MData.at, e, poly_single] at h
  exact h

end Tuza32.Cert
