module

public import OddHulls.D.Decagon
public import OddHulls.D.Polygon
public import OddHulls.D.Search

/-! What the numbers of `Search.lean` mean: cells and corners have integer coordinates in the basis `e₀, …, e₃`, and a
value `(a + b φ) sin t` is coded as `F a + F' b`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open Real
open EvenHulls (det)
open EvenHulls.Fan (turn)
open Search

structure Cell where
  (a b c d : ℤ) (up : Bool)
deriving DecidableEq

/-- Position in the frame turned by `h`. -/
def pt (h : ℤ) (z : Cell) : Point := (z.a : ℝ) • E h 0 + (z.b : ℝ) • E h 1 + (z.c : ℝ) • E h 2 + (z.d : ℝ) • E h 3

def Small (m : ℤ) (z : Cell) : Prop := (|z.a| ≤ m ∧ |z.b| ≤ m) ∧ |z.c| ≤ m ∧ |z.d| ≤ m

def code (z : Cell) : ℕ :=
  (z.a + 32 + 64 * (z.b + 32) + 4096 * (z.c + 32) + 262144 * (z.d + 32) + if z.up then 16777216 else 0).toNat

theorem code_int {z : Cell} (hz : Small 31 z) :
    (code z : ℤ) = z.a + 32 + 64 * (z.b + 32) + 4096 * (z.c + 32) + 262144 * (z.d + 32) + if z.up then 16777216 else 0 := by
  simp only [Small, abs_le] at hz
  rw [code, Int.toNat_of_nonneg]; split <;> omega

theorem digits {z : Cell} (hz : Small 31 z) :
    (x0 (code z) : ℤ) = z.a + 32 ∧ (x1 (code z) : ℤ) = z.b + 32 ∧ (x2 (code z) : ℤ) = z.c + 32 ∧ (x3 (code z) : ℤ) = z.d + 32 ∧
    (y0 (code z) : ℤ) = 32 - z.a ∧ (y1 (code z) : ℤ) = 32 - z.b ∧ (y2 (code z) : ℤ) = 32 - z.c ∧ (y3 (code z) : ℤ) = 32 - z.d := by
  have h := code_int hz
  simp only [Small, abs_le] at hz
  have e0 : x0 (code z) = code z % 64 := rfl
  have e1 : x1 (code z) = code z / 64 % 64 := rfl
  have e2 : x2 (code z) = code z / 4096 % 64 := rfl
  have e3 : x3 (code z) = code z / 262144 % 64 := rfl
  have f0 : y0 (code z) = 64 - x0 (code z) := rfl
  have f1 : y1 (code z) = 64 - x1 (code z) := rfl
  have f2 : y2 (code z) = 64 - x2 (code z) := rfl
  have f3 : y3 (code z) = 64 - x3 (code z) := rfl
  generalize code z = n at *
  split at h <;> (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)

theorem code_inj {z w : Cell} (hz : Small 31 z) (hw : Small 31 w) (h : code z = code w) : z = w := by
  have h1 := code_int hz
  have h2 := code_int hw
  obtain ⟨a1, a2, a3, a4, -⟩ := digits hz
  obtain ⟨b1, b2, b3, b4, -⟩ := digits hw
  rw [h] at h1 a1 a2 a3 a4
  obtain ⟨a, b, c, d, u⟩ := z
  obtain ⟨a', b', c', d', u'⟩ := w
  simp only at *
  have : u = u' := by
    cases u <;> cases u' <;> simp at * <;> omega
  simp only [Cell.mk.injEq, this, and_true]; omega

/-! ### Determinants -/

/-- `det (z, w) = (dA + dB φ) sin t`. -/
def dA (z w : Cell) : ℤ := z.a * w.b - z.b * w.a + z.b * w.c - z.c * w.b + z.c * w.d - z.d * w.c
def dB (z w : Cell) : ℤ := z.a * w.c - z.c * w.a + z.b * w.d - z.d * w.b + z.a * w.d - z.d * w.a

theorem sin_two : sin (2 * t) = φ * s1 := by rw [sin_two_mul, φ, s1]; ring
theorem sin_three : sin (3 * t) = φ * s1 := by
  rw [show 3 * t = π - 2 * t by unfold t; ring, sin_pi_sub, sin_two]

theorem det_pt (h : ℤ) (z w : Cell) : det (pt h z) (pt h w) = (dA z w + dB z w * φ) * s1 := by
  have h01 := det_E h 0 1
  have h12 := det_E h 1 2
  have h23 := det_E h 2 3
  have h02 := det_E h 0 2
  have h13 := det_E h 1 3
  have h03 := det_E h 0 3
  norm_num [sin_two, sin_three] at h01 h12 h23 h02 h13 h03
  simp only [det, pt, dA, dB, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, s1] at *
  push_cast
  linear_combination ((z.a : ℝ) * w.b - z.b * w.a) * h01 + ((z.b : ℝ) * w.c - z.c * w.b) * h12 +
    ((z.c : ℝ) * w.d - z.d * w.c) * h23 + ((z.a : ℝ) * w.c - z.c * w.a) * h02 + ((z.b : ℝ) * w.d - z.d * w.b) * h13 +
    ((z.a : ℝ) * w.d - z.d * w.a) * h03

def Cell.sub (z w : Cell) : Cell := ⟨z.a - w.a, z.b - w.b, z.c - w.c, z.d - w.d, false⟩

theorem pt_sub (h : ℤ) (z w : Cell) : pt h (z.sub w) = pt h z - pt h w := by
  simp only [pt, Cell.sub]; push_cast; module

theorem turn_pt (h : ℤ) (a b p : Cell) :
    turn (pt h a) (pt h b) (pt h p) = (dA (b.sub a) (p.sub a) + dB (b.sub a) (p.sub a) * φ) * s1 := by
  rw [turn, ← pt_sub, ← pt_sub, det_pt]

/-! ### Codes of values -/

theorem fib_pos : 0 < 165580141 - 102334155 * φ ∧ 165580141 - 102334155 * φ ≤ 1 / 200000000 := by
  have h := φ_sq
  have hb := φ_bd
  have e : (165580141 - 102334155 * φ) * (165580141 + 102334155 * (φ - 1)) = 1 := by linear_combination (-102334155 ^ 2) * h
  have hp : 200000000 ≤ 165580141 + 102334155 * (φ - 1) := by linarith
  constructor
  · by_contra hn
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (by linarith : 0 ≤ 165580141 + 102334155 * (φ - 1))]
  · by_contra hn
    linarith [mul_lt_mul_of_pos_right (not_le.1 hn) (by linarith : 0 < 165580141 + 102334155 * (φ - 1))]

theorem approx {u v : ℤ} (hv : |v| ≤ 1000000) :
    |102334155 * ((u : ℝ) + v * φ) - (102334155 * u + 165580141 * v : ℤ)| ≤ 1 / 200 := by
  have h := fib_pos
  have hv' : |(v : ℝ)| ≤ 1000000 := by exact_mod_cast hv
  rw [show 102334155 * ((u : ℝ) + v * φ) - (102334155 * u + 165580141 * v : ℤ) = -(v * (165580141 - 102334155 * φ)) by
    push_cast; ring, abs_neg, abs_mul, abs_of_pos h.1]
  calc _ ≤ (1000000 : ℝ) * (1 / 200000000) := by gcongr; exacts [h.1.le, h.2]
    _ = _ := by norm_num

theorem code_pos {u v : ℤ} (hv : |v| ≤ 1000000) (h : 1 ≤ 102334155 * u + 165580141 * v) : 0 < (u : ℝ) + v * φ := by
  have h1 := (abs_le.1 (approx (u := u) hv)).1
  have : (1 : ℝ) ≤ (102334155 * u + 165580141 * v : ℤ) := by exact_mod_cast h
  linarith

theorem code_nonneg {u v : ℤ} (hv : |v| ≤ 1000000) (h : 0 ≤ 102334155 * u + 165580141 * v) : 0 ≤ (u : ℝ) + v * φ := by
  rcases h.eq_or_lt with h | h
  · have h1 : (102334155 : ℤ) ∣ v := ⟨-(63245986 * u + 102334155 * v), by linear_combination (-63245986 : ℤ) * h⟩
    have h3 : v = 0 := Int.eq_zero_of_abs_lt_dvd h1 (hv.trans_lt (by norm_num))
    have h4 : u = 0 := by
      rw [h3, mul_zero, add_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (by norm_num)
    simp [h3, h4]
  · exact (code_pos hv h).le

theorem mul_bound {x y : ℤ} {m : ℤ} (hx : |x| ≤ m) (hy : |y| ≤ m) : |x * y| ≤ m * m := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem dB_bound {z w : Cell} (hz : Small 62 z) (hw : Small 62 w) : |dB z w| ≤ 23064 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hz
  obtain ⟨⟨a', b'⟩, c', d'⟩ := hw
  have h1 := abs_le.1 (mul_bound a c'); have h2 := abs_le.1 (mul_bound c a')
  have h3 := abs_le.1 (mul_bound b d'); have h4 := abs_le.1 (mul_bound d b')
  have h5 := abs_le.1 (mul_bound a d'); have h6 := abs_le.1 (mul_bound d a')
  rw [dB, abs_le]; constructor <;> linarith

theorem Small.sub {z w : Cell} (hz : Small 31 z) (hw : Small 31 w) : Small 62 (z.sub w) := by
  simp only [Small, Cell.sub, abs_le] at *; omega

/-- The linear forms `det (e_a, ·)`. -/
def dir : Fin 5 → Cell
  | 0 => ⟨1, 0, 0, 0, false⟩ | 1 => ⟨0, 1, 0, 0, false⟩ | 2 => ⟨0, 0, 1, 0, false⟩ | 3 => ⟨0, 0, 0, 1, false⟩
  | 4 => ⟨-1, 1, -1, 1, false⟩

def gg : Fin 5 → ℕ → ℕ | 0 => g0 | 1 => g1 | 2 => g2 | 3 => g3 | 4 => g4
def gc : Fin 5 → ℤ
  | 0 => 102334155 * 32 + 165580141 * 64 | 1 => 102334155 * 64 + 165580141 * 32 | 2 => 102334155 * 64 + 165580141 * 32
  | 3 => 102334155 * 32 + 165580141 * 64 | 4 => 102334155 * 64 + 165580141 * 64

theorem L_int (a b : ℕ) : (L a b : ℤ) = 102334155 * a + 165580141 * b := by
  change ((102334155 * a + 165580141 * b : ℕ) : ℤ) = _; push_cast; ring

theorem gg_code {z : Cell} (hz : Small 31 z) (a : Fin 5) :
    (gg a (code z) : ℤ) = 102334155 * dA (dir a) z + 165580141 * dB (dir a) z + gc a := by
  set_option linter.unusedSimpArgs false in
  obtain ⟨h0, h1, h2, h3, k0, k1, k2, k3⟩ := digits hz
  fin_cases a <;> simp only [gg, g0, g1, g2, g3, g4, L_int, dA, dB, dir, gc, Nat.add_eq, Nat.cast_add, h0, h1, h2, h3, k0, k1, k2, k3] <;> ring

theorem g5_code {z : Cell} (hz : Small 31 z) : (g5 (code z) : ℤ) =
    102334155 * (z.a - z.d + 64) + 165580141 * (2 * (z.a - z.d) + z.b - z.c + 192) := by
  obtain ⟨h0, h1, -, -, -, -, k2, k3⟩ := digits hz
  simp only [g5, L_int, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, h0, h1, k2, k3]; push_cast; ring

/-- The integers `u, v` with `turn a b p = (u + v φ) sin t`. -/
def tA (a b p : Cell) : ℤ := dA (b.sub a) (p.sub a)
def tB (a b p : Cell) : ℤ := dB (b.sub a) (p.sub a)

theorem tw_code {a b p : Cell} (ha : Small 31 a) (hb : Small 31 b) (hp : Small 31 p) :
    (tw (code a) (code b) (code p) : ℤ) - tw (code a) (code b) (code a) = 102334155 * tA a b p + 165580141 * tB a b p := by
  obtain ⟨-, -, -, -, k0, k1, k2, k3⟩ := digits ha
  obtain ⟨h0, h1, h2, h3, -⟩ := digits hb
  have ga := gg_code ha; have gp := gg_code hp
  have a0 := ga 0; have a1 := ga 1; have a2 := ga 2; have a3 := ga 3
  have p0 := gp 0; have p1 := gp 1; have p2 := gp 2; have p3 := gp 3
  simp only [gg, gc] at a0 a1 a2 a3 p0 p1 p2 p3
  simp only [tw, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, h0, h1, h2, h3, k0, k1, k2, k3, a0, a1, a2, a3,
    p0, p1, p2, p3, g5_code ha, g5_code hp, tA, tB, dA, dB, dir, Cell.sub]
  push_cast; ring

theorem tB_bound {a b p : Cell} (ha : Small 31 a) (hb : Small 31 b) (hp : Small 31 p) : |tB a b p| ≤ 23064 :=
  dB_bound (hb.sub ha) (hp.sub ha)

theorem left_turn {a b p : Cell} (ha : Small 31 a) (hb : Small 31 b) (hp : Small 31 p) (h : ℤ)
    (H : left (code a) (code b) (code p) = true) : 0 ≤ turn (pt h a) (pt h b) (pt h p) := by
  have h1 := tw_code ha hb hp
  have h2 : tw (code a) (code b) (code a) ≤ tw (code a) (code b) (code p) :=
    Nat.le_of_ble_eq_true H
  rw [turn_pt]
  exact mul_nonneg (code_nonneg ((tB_bound ha hb hp).trans (by norm_num)) (u := tA a b p) (v := tB a b p) (by omega)) s1_pos.le

theorem tri_eq (a b p : ℕ) : tri a b p = tw a b p - tw a b a := rfl

theorem nat_sub_aux {x y : ℕ} {z : ℤ} (h : (x : ℤ) - y = z) (h2 : 1 ≤ x - y) : 1 ≤ z ∧ ((x - y : ℕ) : ℤ) = z := by omega

theorem tri_turn {a b p : Cell} (ha : Small 31 a) (hb : Small 31 b) (hp : Small 31 p) (h : ℤ)
    (H : Nat.ble 1 (tri (code a) (code b) (code p)) = true) :
    0 < turn (pt h a) (pt h b) (pt h p) ∧ (tri (code a) (code b) (code p) : ℤ) = 102334155 * tA a b p + 165580141 * tB a b p := by
  have h2 := Nat.le_of_ble_eq_true H
  rw [tri_eq] at h2 ⊢
  obtain ⟨h3, h4⟩ := nat_sub_aux (tw_code ha hb hp) h2
  rw [turn_pt]
  exact ⟨mul_pos (code_pos ((tB_bound ha hb hp).trans (by norm_num)) h3) s1_pos, h4⟩

end OddHulls.D
