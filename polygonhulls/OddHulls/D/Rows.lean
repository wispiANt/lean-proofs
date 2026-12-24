module

public import OddHulls.D.Star
public import Kernel.StarSound

/-! The star bound against `T(n)` for all `n ≥ 15`: an integer check for `n = 15, …, 24` and for the growth from `n` to
`n + 10`. Scale `10^6`, constants rounded outward. Both sides are quadratic in `n` with the same leading term, since
`100 α c² = 15 sin t + 20 sin 2t`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open Real
open Chains (ang rad)

/-! ### The integer check -/

/-- `n, T₁, T₂, L₁, L₂` with `T(n + 10 w) = (T₁ + L₁ w + 15 w²) sin t + (T₂ + L₂ w + 20 w²) sin 2t`. -/
def table : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(15, 75, 45, 68, 64), (16, 82, 51, 72, 66), (17, 88, 59, 74, 72), (18, 98, 64, 78, 74),
  (19, 106, 73, 80, 80), (20, 112, 81, 84, 82), (21, 119, 92, 86, 88), (22, 128, 99, 90, 90), (23, 141, 108, 92, 96),
  (24, 149, 117, 96, 98)]

/-- `Q` is `10^6 q`. Slopes `X, X'`, values `F`, the sum of both constants, lines adjacent if `e = 1`. -/
def ineq (Q EX T₁ T₂ L₁ L₂ e X X' F : ℕ) : Bool :=
  Nat.ble (50 * 10 ^ 12 * (EX + 3565802) + 10 * 10 ^ 6 * ((5 * 1545086 + (5 * 10 ^ 6 + X + X')) * Q) + 50 * (307769 * Q ^ 2) +
      25 * (1376382 * (X ^ 2 + X' ^ 2)) + 1624599 * (5 * 10 ^ 6 + X + X') ^ 2 + 50 * 10 ^ 12 * F)
    (50 * 10 ^ 12 * (T₁ * 587785 + T₂ * 951056) + 25 * (1701301 * (e * (X * X')))) &&
  Nat.ble (2 * 10 ^ 6 * (951057 * (5 * 1545086 + (5 * 10 ^ 6 + X + X'))) + 20 * (307769 * (951057 * Q)))
    (10 ^ 12 * (L₁ * 587785 + L₂ * 951056))

/-- `D` is `10^6 (c m - q)`, `F₀` the value of an empty group. -/
def rowOK (D EX F₀ : ℕ) (one : Bool) (P : ZMod 5 → List (ℕ × ℕ)) (r : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let Q := 951057 * (r.1 - 1) - D
  let I : List (ZMod 5) := [0, 1, 2, 3, 4]
  Nat.ble D (951057 * (r.1 - 1)) &&
  I.all fun i => (P i).all fun p => ineq Q EX r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 0 p.1 0 (p.2 + F₀) &&
    (one || I.all fun j => i == j || (P j).all fun p' =>
      ineq Q EX r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 (if j = i + 1 ∨ i = j + 1 then 1 else 0) p.1 p'.1 (p.2 + p'.2))

def rowsOK (D EX F₀ : ℕ) (one : Bool) (P : ZMod 5 → List (ℕ × ℕ)) : Bool := table.all (rowOK D EX F₀ one P)

/-! ### Constants -/

theorem ang5 : ang 5 = StarBound.t := by simp [ang, StarBound.t]
theorem si5 : si 5 = StarBound.s := by rw [si, ang5]; rfl
theorem co5' : co 5 = StarBound.c := by rw [co, ang5]; rfl
theorem si_bd : 0.309016994 < si 5 ∧ si 5 < 0.309016995 := si5 ▸ StarBound.s_bd
theorem co_bd : 0.951056516 < co 5 ∧ co 5 < 0.951056517 := co5' ▸ StarBound.c_bd
theorem si_sq : si 5 ^ 2 = (1 - 2 * si 5) / 4 := si5 ▸ StarBound.s_sq
theorem co_sq : co 5 ^ 2 = 1 - si 5 ^ 2 := by have := StarBound.sc; rw [si5, co5']; linarith
theorem sin5 : sin (ang 5) = 2 * si 5 * co 5 := OddHulls.C.sin_ang
theorem cos5 : cos (ang 5) = 1 - 2 * si 5 ^ 2 := OddHulls.C.cos_ang
theorem sin5_bd : 0.587785252 < sin (ang 5) ∧ sin (ang 5) < 0.587785253 := ang5 ▸ StarBound.st_bd
theorem sin25 : sin (2 * ang 5) = co 5 := by rw [ang5, co5', StarBound.sin_2t]

theorem rad5 : rad 5 = 2 * si 5 := by
  have h1 := si_sq; have h2 := si_bd
  rw [rad, cos5, h1, div_eq_iff (by linarith)]; linear_combination (-4) * h1

theorem alpha_bd : 0 ≤ alpha 5 ∧ alpha 5 ≤ 0.307769 := by
  have h1 := si_bd; have h2 := co_bd
  constructor
  · unfold alpha; have : 0 < si 5 := by linarith
    have : 0 < co 5 := by linarith
    positivity
  · rw [alpha, div_div, div_le_iff₀ (by push_cast; linarith)]; push_cast; linarith
theorem alpha_co : 100 * alpha 5 * co 5 ^ 2 = 15 * sin (ang 5) + 20 * sin (2 * ang 5) := by
  have h1 := si_bd; have h3 := si_sq
  have h0 : si 5 ≠ 0 := by linarith
  rw [sin5, sin25, co_sq, alpha]; push_cast; field_simp
  linear_combination (-400 : ℝ) * co 5 * h3
theorem tan_bd : 5 * tan (ang 5 / 2) ≤ 1.624599 := by
  have h1 := si_bd; have h2 := co_bd
  rw [tan_eq_sin_div_cos, ← mul_div_assoc, div_le_iff₀ (by change 0 < co 5; linarith)]
  change 5 * si 5 ≤ 1.624599 * co 5; linarith
theorem cot_bd : cos (ang 5) / sin (ang 5) ≤ 1.376382 := by
  have := StarBound.cot_bd.2; rw [ang5]; linarith
theorem csc_bd : 1.701301 ≤ 1 / sin (ang 5) := by
  have := sin5_bd; rw [le_div_iff₀ (by linarith)]; linarith
theorem disc_bd : discConst 5 (si 5 / 2) ≤ 3.565802 := by
  have h1 := si_bd; have h2 := sin5_bd; have h3 := si_sq
  rw [discConst, rad5]; push_cast
  have e : 2 * 5 * sin (ang 5) * ((2 * si 5) ^ 2 + (si 5 / 2) ^ 2) + 8 * 5 * si 5 * (2 * si 5) * (si 5 / 2) =
      42.5 * sin (ang 5) * si 5 ^ 2 + 40 * si 5 * si 5 ^ 2 := by ring
  rw [e, h3]
  have a1 : sin (ang 5) * (1 - 2 * si 5) ≤ 0.587785253 * (1 - 2 * 0.309016994) :=
    mul_le_mul h2.2.le (by linarith) (by linarith) (by norm_num)
  have a2 : si 5 * (1 - 2 * si 5) ≤ 0.309016995 * (1 - 2 * 0.309016994) :=
    mul_le_mul h1.2.le (by linarith) (by linarith) (by norm_num)
  linarith

theorem five_table {r : ℕ × ℕ × ℕ × ℕ × ℕ} (hr : r ∈ table) (w : ℕ) : five (r.1 + 10 * w) =
    (r.2.1 + r.2.2.2.1 * w + 15 * (w : ℝ) ^ 2) * sin (ang 5) + (r.2.2.1 + r.2.2.2.2 * w + 20 * (w : ℝ) ^ 2) * sin (2 * ang 5) := by
  have half : ∀ {x y : ℤ}, x = 2 * y → x / 2 = y := fun h => by omega
  have key : ∀ {n a b c d : ℕ}, (StarBound.T2 (n + 10 * w) = ((a + c * w + 15 * (w : ℤ) ^ 2 : ℤ), (b + d * w + 20 * (w : ℤ) ^ 2 : ℤ))) →
      15 ≤ n → five (n + 10 * w) = (a + c * w + 15 * (w : ℝ) ^ 2) * sin (ang 5) + (b + d * w + 20 * (w : ℝ) ^ 2) * sin (2 * ang 5) := by
    intro n a b c d h hn
    rw [five]
    simp only [show n + 10 * w ≠ 3 by omega, show n + 10 * w ≠ 4 by omega, show n + 10 * w ≠ 5 by omega,
      show n + 10 * w ≠ 7 by omega, ite_false, h]
    rw [ang5, StarBound.t, show 2 * (π / 5) = 2 * π / 5 by ring]; push_cast; ring
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine key ?_ (by norm_num) <;>
    simp only [StarBound.T2, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (show 0 < 10 by norm_num)] <;> norm_num <;>
    constructor <;> refine half ?_ <;> ring

/-! ### Soundness -/

def real (P : ZMod 5 → List (ℕ × ℕ)) (i : ZMod 5) : List (ℝ × ℝ) := (P i).map fun p => (p.1 / 10 ^ 6, p.2 / 10 ^ 6)

/-- `β = 2 (r + s/2) = 5 s`. -/
def β5 : ℝ := 2 * (rad 5 + si 5 / 2)
theorem β5_eq : β5 = 5 * si 5 := by rw [β5, rad5]; ring

theorem ineq_sound {n D EX T₁ T₂ L₁ L₂ e X X' F : ℕ} {E : Prop} (hE : E → e = 1) (hE' : ¬ E → e = 0) (hn : 1 ≤ n)
    (hD : D ≤ 951057 * (n - 1)) (H : ineq (951057 * (n - 1) - D) EX T₁ T₂ L₁ L₂ e X X' F = true) {extra q : ℝ} (w : ℕ)
    (hx : extra ≤ EX / 10 ^ 6) (hq0 : 0 ≤ q) (hq : q ≤ co 5 * (n + 10 * w - 1) - D / 10 ^ 6) :
    extra + starVal 5 β5 1 q (X / 10 ^ 6) (X' / 10 ^ 6) E + F / 10 ^ 6 + discConst 5 (si 5 / 2) ≤
      (T₁ + L₁ * w + 15 * (w : ℝ) ^ 2) * sin (ang 5) + (T₂ + L₂ * w + 20 * (w : ℝ) ^ 2) * sin (2 * ang 5) := by
  classical
  simp only [ineq, Bool.and_eq_true] at H
  have H1 : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 (Nat.le_of_ble_eq_true H.1)
  have H2 : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 (Nat.le_of_ble_eq_true H.2)
  have hQ : ((951057 * (n - 1) - D : ℕ) : ℝ) = 951057 * (n - 1) - D := by
    rw [Nat.cast_sub hD, Nat.cast_mul, Nat.cast_sub hn]; simp
  generalize 951057 * (n - 1) - D = Q at *
  push_cast at H1 H2
  have b1 := si_bd; have b2 := co_bd; have b3 := sin5_bd; have b4 := alpha_bd; have b5 := alpha_co
  have b6 := tan_bd; have b7 := cot_bd; have b8 := csc_bd; have b9 := disc_bd
  rw [sin25] at b5 ⊢
  -- `q₀` for `n`, then `10 c w` more
  set q₀ : ℝ := Q / 10 ^ 6 with hq₀
  set x : ℝ := X / 10 ^ 6 with hxd
  set x' : ℝ := X' / 10 ^ 6 with hxd'
  set y : ℝ := F / 10 ^ 6 with hy
  have hx0 : 0 ≤ x := by positivity
  have hx0' : 0 ≤ x' := by positivity
  have hq₀0 : 0 ≤ q₀ := by positivity
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set g := q₀ + 10 * co 5 * w with hg
  have hqg : q ≤ g := by
    have : co 5 * (n - 1) ≤ 0.951057 * (n - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [hg, hq₀, hQ]; linarith
  have hg0 : 0 ≤ g := hq0.trans hqg
  set v : ℝ := 1 + (x + x') / 5 with hv
  have hv0 : 0 ≤ v := by positivity
  set m : ℝ := if E then x * x' / sin (ang 5) else 0 with hm
  have hm' : 1.701301 * (e * (x * x')) ≤ m := by
    rw [hm]; split_ifs with h
    · rw [hE h, div_eq_mul_one_div]; push_cast
      have := mul_le_mul_of_nonneg_left b8 (mul_nonneg hx0 hx0'); linarith
    · rw [hE' h]; simp
  have sv : starVal 5 β5 1 q x x' E = β5 * q + alpha 5 * q ^ 2 + q * v +
      (cos (ang 5) / sin (ang 5) * (x ^ 2 + x' ^ 2) - m + 5 * tan (ang 5 / 2) * v ^ 2) / 2 := by
    simp only [starVal, hm, hv]; push_cast; rfl
  rw [sv, β5_eq]
  -- constants
  have c1 : cos (ang 5) / sin (ang 5) * (x ^ 2 + x' ^ 2) ≤ 1.376382 * (x ^ 2 + x' ^ 2) :=
    mul_le_mul_of_nonneg_right b7 (by positivity)
  have c2 : 5 * tan (ang 5 / 2) * v ^ 2 ≤ 1.624599 * v ^ 2 := mul_le_mul_of_nonneg_right b6 (by positivity)
  have c3 : 5 * si 5 * q + alpha 5 * q ^ 2 + q * v ≤ 5 * si 5 * g + alpha 5 * g ^ 2 + g * v := by
    have := mul_le_mul_of_nonneg_left hqg (show 0 ≤ 5 * si 5 by linarith)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hqg 2) b4.1
    have := mul_le_mul_of_nonneg_right hqg hv0
    linarith
  have c4 : 5 * si 5 * g + alpha 5 * g ^ 2 + g * v = (5 * si 5 * q₀ + alpha 5 * q₀ ^ 2 + q₀ * v) +
      w * (10 * co 5 * (5 * si 5 + v) + 20 * (alpha 5 * (co 5 * q₀))) + 100 * alpha 5 * co 5 ^ 2 * w ^ 2 := by rw [hg]; ring
  have c5 : 5 * si 5 * q₀ + alpha 5 * q₀ ^ 2 + q₀ * v ≤ 1.545086 * q₀ + 0.307769 * q₀ ^ 2 + q₀ * v := by
    have := mul_le_mul_of_nonneg_right (show 5 * si 5 ≤ 1.545086 by linarith) hq₀0
    have := mul_le_mul_of_nonneg_right b4.2 (sq_nonneg q₀)
    linarith
  have c6 : 10 * co 5 * (5 * si 5 + v) + 20 * (alpha 5 * (co 5 * q₀)) ≤
      10 * 0.951057 * (1.545086 + v) + 20 * (0.307769 * (0.951057 * q₀)) := by
    have h1 : co 5 * (5 * si 5 + v) ≤ 0.951057 * (1.545086 + v) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have h2 : alpha 5 * (co 5 * q₀) ≤ 0.307769 * (0.951057 * q₀) :=
      mul_le_mul b4.2 (mul_le_mul_of_nonneg_right (by linarith) hq₀0) (mul_nonneg (by linarith) hq₀0) (by norm_num)
    linarith
  -- the two integer inequalities
  have i1 : EX / 10 ^ 6 + 3.565802 + (1.545086 * q₀ + 0.307769 * q₀ ^ 2 + q₀ * v) + (1.376382 * (x ^ 2 + x' ^ 2) -
      1.701301 * (e * (x * x')) + 1.624599 * v ^ 2) / 2 + y ≤ T₁ * 0.587785 + T₂ * 0.951056 := by
    rw [hv, hq₀, hxd, hxd', hy]; linarith
  have i2 : 10 * 0.951057 * (1.545086 + v) + 20 * (0.307769 * (0.951057 * q₀)) ≤ L₁ * 0.587785 + L₂ * 0.951056 := by
    rw [hv, hq₀, hxd, hxd']; linarith
  have i3 := mul_le_mul_of_nonneg_left (c6.trans i2) hw
  have s1 : (T₁ : ℝ) * 0.587785 + T₂ * 0.951056 ≤ T₁ * sin (ang 5) + T₂ * co 5 :=
    add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have s2 : (L₁ : ℝ) * 0.587785 + L₂ * 0.951056 ≤ L₁ * sin (ang 5) + L₂ * co 5 :=
    add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have s3 := mul_le_mul_of_nonneg_left s2 hw
  have s4 : 100 * alpha 5 * co 5 ^ 2 * w ^ 2 = 15 * (w : ℝ) ^ 2 * sin (ang 5) + 20 * (w : ℝ) ^ 2 * co 5 := by rw [b5]; ring
  linarith

theorem row_of {m : ℕ} (hm : 14 ≤ m) : ∃ r ∈ table, ∃ w, m + 1 = r.1 + 10 * w := by
  have : (m + 1) % 10 = 0 ∨ (m + 1) % 10 = 1 ∨ (m + 1) % 10 = 2 ∨ (m + 1) % 10 = 3 ∨ (m + 1) % 10 = 4 ∨ (m + 1) % 10 = 5 ∨
    (m + 1) % 10 = 6 ∨ (m + 1) % 10 = 7 ∨ (m + 1) % 10 = 8 ∨ (m + 1) % 10 = 9 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h
  · exact ⟨(20, 112, 81, 84, 82), by simp [table], (m + 1 - 20) / 10, by simp only; omega⟩
  · exact ⟨(21, 119, 92, 86, 88), by simp [table], (m + 1 - 21) / 10, by simp only; omega⟩
  · exact ⟨(22, 128, 99, 90, 90), by simp [table], (m + 1 - 22) / 10, by simp only; omega⟩
  · exact ⟨(23, 141, 108, 92, 96), by simp [table], (m + 1 - 23) / 10, by simp only; omega⟩
  · exact ⟨(24, 149, 117, 96, 98), by simp [table], (m + 1 - 24) / 10, by simp only; omega⟩
  · exact ⟨(15, 75, 45, 68, 64), by simp [table], (m + 1 - 15) / 10, by simp only; omega⟩
  · exact ⟨(16, 82, 51, 72, 66), by simp [table], (m + 1 - 16) / 10, by simp only; omega⟩
  · exact ⟨(17, 88, 59, 74, 72), by simp [table], (m + 1 - 17) / 10, by simp only; omega⟩
  · exact ⟨(18, 98, 64, 78, 74), by simp [table], (m + 1 - 18) / 10, by simp only; omega⟩
  · exact ⟨(19, 106, 73, 80, 80), by simp [table], (m + 1 - 19) / 10, by simp only; omega⟩

/-- **The star bound stays below `T(n)`** for all `n = m + 1 ≥ 15`, if the check accepts the slopes. -/
theorem star_lt {κ q extra X : ℝ} {G : AddSubgroup ℝ} {f : Point} {one : Prop} {b : Bool} {D EX F₀ m : ℕ}
    {P : ZMod 5 → List (ℕ × ℕ)} (hc : rowsOK D EX F₀ b P = true) (hb : b = true → one) (hm : 14 ≤ m)
    {g : ZMod 5 → ZMod 5} (hg : Function.Injective g) (hg' : ∀ i j, Adj i j ↔ Adj (g i) (g j))
    (hS : Star 5 κ (fun z => 2 * (rad 5 + si 5 / 2) * len z) G q extra f one (X - discConst 5 (si 5 / 2)))
    (hq0 : 0 ≤ q) (hq : q ≤ co 5 * m - D / 10 ^ 6) (hx : extra ≤ EX / 10 ^ 6) (hf : β5 * len f ≤ F₀ / 10 ^ 6)
    (hP : ∀ i : ℤ, Covers (fun z => 2 * (rad 5 + si 5 / 2) * len z) (ray 5 κ i) f (real P (g i))) : X ≤ five (m + 1) := by
  obtain ⟨r, hr, w, hw⟩ := row_of hm
  have hn1 : 1 ≤ r.1 := by
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hq' : q ≤ co 5 * (r.1 + 10 * w - 1) - D / 10 ^ 6 := by
    have : (m : ℝ) = r.1 + 10 * w - 1 := by
      have : ((m + 1 : ℕ) : ℝ) = (r.1 + 10 * w : ℕ) := by rw [hw]
      push_cast at this; linarith
    rwa [← this]
  have hc := List.all_eq_true.1 hc r hr
  simp only [rowOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨hD, hc⟩ := hc
  have hD := Nat.le_of_ble_eq_true hD
  have all5 : ∀ i : ZMod 5, i ∈ ([0, 1, 2, 3, 4] : List (ZMod 5)) := by decide
  have hβ : (0 : ℝ) ≤ 2 * (rad 5 + si 5 / 2) := by have := β5_eq; have := si_bd; unfold β5 at *; linarith
  have hub := OddHulls.C.hub_len (k := 5) le_rfl κ hβ
  have hb₀ : 2 * (rad 5 + si 5 / 2) / ((5 : ℕ) * si 5) = 1 := by
    have h1 := β5_eq; have h2 := si_bd
    unfold β5 at h1; rw [h1]; push_cast; exact div_self (by linarith)
  rw [hb₀] at hub
  rw [hw, five_table hr w]
  refine sub_le_iff_le_add.1 (star_le le_rfl hub hS (P := fun i => real P (g i)) hP ?_ ?_ (Y := five (r.1 + 10 * w) - discConst 5 (si 5 / 2))) |>.trans ?_
  · intro i p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    have := ineq_sound (E := False) (e := 0) False.elim (fun _ => rfl) hn1 hD (hc (g i) (all5 _) p' hp').1 w hx hq0 hq'
    rw [← five_table hr w] at this
    push_cast at this
    simp only [Nat.cast_zero, zero_div] at this
    change _ + starVal 5 β5 1 q _ _ _ + _ + β5 * len f ≤ _
    linarith
  · intro ho i j hij p hp p₂ hp₂
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    obtain ⟨p₂', hp₂', rfl⟩ := List.mem_map.1 hp₂
    have h2 := (hc (g i) (all5 _) p' hp').2
    have h2 := (h2.resolve_left fun h => ho (hb h)) (g j) (all5 _)
    have h2 := (h2.resolve_left fun h => hij (hg h)) p₂' hp₂'
    have := ineq_sound (E := Adj i j) (fun h => ite_eq_left ((hg' i j).1 h))
      (fun h => ite_eq_right fun h' => h ((hg' i j).2 h')) hn1 hD h2 w hx hq0 hq'
    rw [← five_table hr w] at this
    push_cast at this
    change _ + starVal 5 β5 1 q _ _ _ + _ + _ ≤ _
    linarith
  · rw [five_table hr w]; linarith

end OddHulls.D
