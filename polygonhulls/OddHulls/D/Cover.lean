module

public import OddHulls.D.Rows
public import OddHulls.C.Direct

/-! Five chords between the breakpoints 0, 1, 2, 4, 8 bound the effect of a group on `f`: integer check and meaning.
Sines at multiples of `t/2`. Moving `f` to a vertex of its polygon. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open Real Finset
open Chains (ang rad)
open EvenHulls (det dot)
open OddHulls.C (Cvx Aff)

/-! ### Sines -/

/-- `|sin (n t/2)|`, rounded up, scale `10^6`. -/
def sn (n : ℤ) : ℕ :=
  match (n % 10).toNat with
  | 0 => 0 | 1 => 309017 | 2 => 587786 | 3 => 809017 | 4 => 951057 | 5 => 1000000 | 6 => 951057 | 7 => 809017 | 8 => 587786
  | _ => 309017

theorem half_ang : ang 5 / 2 = π / 10 := by rw [ang]; push_cast; ring

theorem sin_small : sin (0 * (ang 5 / 2)) = 0 ∧ sin (1 * (ang 5 / 2)) = si 5 ∧ sin (2 * (ang 5 / 2)) = sin (ang 5) ∧
    sin (3 * (ang 5 / 2)) = 1 - 2 * si 5 ^ 2 ∧ sin (4 * (ang 5 / 2)) = co 5 ∧ sin (5 * (ang 5 / 2)) = 1 := by
  refine ⟨by simp, by rw [one_mul]; rfl, by rw [mul_div_cancel₀ _ two_ne_zero], ?_, ?_, ?_⟩
  · rw [← cos5, ← sin_pi_div_two_sub, ang]; congr 1; push_cast; ring
  · rw [← sin25]; congr 1; ring
  · rw [half_ang, ← sin_pi_div_two]; congr 1; ring

theorem abs_sin_le (n : ℤ) : |sin (n * (ang 5 / 2))| ≤ sn n / 10 ^ 6 := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := sin_small
  have b1 := si_bd; have b2 := co_bd; have b3 := sin5_bd; have b4 := si_sq
  have per : ∀ (q r : ℤ), n = r + 10 * q → |sin (n * (ang 5 / 2))| = |sin (r * (ang 5 / 2))| := fun q r h => by
    rw [show n * (ang 5 / 2) = r * (ang 5 / 2) + q * π by rw [h, half_ang]; push_cast; ring,
      OddHulls.C.abs_sin_int_mul_pi]
  have refl : ∀ x : ℝ, sin ((10 - x) * (ang 5 / 2)) = sin (x * (ang 5 / 2)) := fun x => by
    rw [← sin_pi_sub, half_ang]; congr 1; ring
  have a6 := refl 4; have a7 := refl 3; have a8 := refl 2; have a9 := refl 1
  norm_num at a6 a7 a8 a9
  rw [a4] at a6; rw [a3] at a7; rw [a2] at a8
  have a9' : sin (9 * (ang 5 / 2)) = si 5 := by rw [a9]; rfl
  have h0 : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨ n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨
    n % 10 = 8 ∨ n % 10 = 9 := by omega
  rcases h0 with h | h | h | h | h | h | h | h | h | h <;> rw [per (n / 10) (n % 10) (by omega), sn, h] <;>
    simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9'] <;>
    rw [abs_le] <;> constructor <;> norm_num <;> linarith

theorem abs_cos_le (n : ℤ) : |cos (n * (ang 5 / 2))| ≤ sn (n + 5) / 10 ^ 6 := by
  refine le_of_eq_of_le ?_ (abs_sin_le (n + 5))
  rw [← sin_add_pi_div_two, half_ang]; push_cast; congr 2; ring

/-! ### Chords -/

/-- The line `p` is above the bound of `corr` at mass `a`. -/
def above (S K H a : ℕ) (p : ℕ × ℕ) : Bool :=
  Nat.ble (a * S) (p.1 * a + p.2 + 1545084 * a) &&
  Nat.ble (1545086 ^ 2 * (10 ^ 12 * a ^ 2 + 2 * a * 10 ^ 6 * K + H)) ((p.1 * a + p.2 + 1545084 * a - a * S) ^ 2 * 10 ^ 12)

def chords (S K H : ℕ) : List (ℕ × ℕ) → Bool
  | [p, q, r, u, v] => above S K H 0 p && above S K H 1 p && above S K H 1 q && above S K H 2 q && above S K H 2 r &&
      above S K H 4 r && above S K H 4 u && above S K H 8 u && above S K H 8 v && Nat.ble S v.1
  | _ => false

theorem β5_bd : 1.545084 ≤ β5 ∧ β5 ≤ 1.545086 := by
  have := si_bd; rw [β5_eq]; constructor <;> linarith

theorem β5_gauge : Gauge fun z => 2 * (rad 5 + si 5 / 2) * len z := by
  have hβ : (0 : ℝ) ≤ 2 * (rad 5 + si 5 / 2) := by have := β5_bd.1; unfold β5 at this; linarith
  exact (OddHulls.C.hub_len (k := 5) le_rfl (1 / 2) hβ).gauge

theorem len_le_of {z : Point} {x : ℝ} (hx : 0 ≤ x) (h : z.1 ^ 2 + z.2 ^ 2 ≤ x ^ 2) : len z ≤ x := by
  rw [len, ← sqrt_sq hx]; exact sqrt_le_sqrt h

variable {d f : Point} {S K H : ℕ}

structure Meets (d f : Point) (S K H : ℕ) : Prop where
  one : len d = 1
  det : |det d f| ≤ S / 10 ^ 6
  dot : |dot d f| ≤ K / 10 ^ 6
  len : f.1 ^ 2 + f.2 ^ 2 ≤ H / 10 ^ 12

theorem above_sound (hd : Meets d f S K H) {a : ℕ} {p : ℕ × ℕ} (h : above S K H a p = true) :
    corr (fun z => 2 * (rad 5 + si 5 / 2) * len z) a d f ≤ p.1 / 10 ^ 6 * a + p.2 / 10 ^ 6 := by
  simp only [above, Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1
  have h2 : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 (Nat.le_of_ble_eq_true h.2)
  have h1' : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 h1
  push_cast [Nat.cast_sub h1] at h1' h2
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hb := β5_bd
  change |_| + max (β5 * _) (β5 * _) - a * (β5 * _) ≤ _
  rw [hd.one, show EvenHulls.det ((a : ℝ) • d) f = a * EvenHulls.det d f by simp [EvenHulls.det]; ring, abs_mul, abs_of_nonneg ha]
  set U : ℝ := p.1 / 10 ^ 6 * a + p.2 / 10 ^ 6 + 1.545084 * a - a * (S / 10 ^ 6) with hU
  have hU0 : 0 ≤ U := by rw [hU]; linarith
  have hd1 : d.1 ^ 2 + d.2 ^ 2 = 1 := by
    have h3 : len d ^ 2 = d.1 ^ 2 + d.2 ^ 2 := sq_sqrt (by positivity)
    rw [hd.one] at h3; linarith
  have key : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → β5 * len ((a : ℝ) • d + ε • f) ≤ U := fun ε hε => by
    have hβ0 : (0 : ℝ) < 1.545086 := by norm_num
    have h3 : len ((a : ℝ) • d + ε • f) ≤ U / 1.545086 := by
      refine len_le_of (by positivity) ?_
      have e1 : ((a : ℝ) • d + ε • f).1 ^ 2 + ((a : ℝ) • d + ε • f).2 ^ 2 =
          a ^ 2 + 2 * a * (ε * dot d f) + (f.1 ^ 2 + f.2 ^ 2) := by
        have : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, EvenHulls.dot]
        linear_combination (a : ℝ) ^ 2 * hd1 + (f.1 ^ 2 + f.2 ^ 2) * this
      have e2 : ε * dot d f ≤ K / 10 ^ 6 := by
        have := abs_le.1 hd.dot
        rcases hε with rfl | rfl <;> linarith
      have e3 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 2 * (a : ℝ) by positivity)
      have e4 := hd.len
      rw [e1, div_pow, le_div_iff₀ (by norm_num)]
      have e5 : U ^ 2 = ((p.1 * a + p.2 + 1545084 * a - a * S) ^ 2 * 10 ^ 12 : ℝ) / 10 ^ 24 := by rw [hU]; ring
      rw [e5, le_div_iff₀ (by positivity)]
      linarith
    calc β5 * len ((a : ℝ) • d + ε • f) ≤ 1.545086 * (U / 1.545086) :=
          mul_le_mul hb.2 h3 (sqrt_nonneg _) hβ0.le
      _ = U := mul_div_cancel₀ _ hβ0.ne'
  have k1 := key 1 (.inl rfl); have k2 := key (-1) (.inr rfl)
  rw [one_smul] at k1; rw [neg_one_smul, ← sub_eq_add_neg] at k2
  have k3 := max_le k1 k2
  have k4 := mul_le_mul_of_nonneg_left hd.det ha
  have k5 := mul_le_mul_of_nonneg_left hb.1 ha
  rw [mul_one]; linarith

theorem chord {N : Point → ℝ} (hN : Gauge N) {a₀ a₁ a x y : ℝ} (h0 : a₀ ≤ a) (h1 : a ≤ a₁) (h : a₀ < a₁)
    (e0 : corr N a₀ d f ≤ x * a₀ + y) (e1 : corr N a₁ d f ≤ x * a₁ + y) : corr N a d f ≤ x * a + y := by
  have hs : 0 < a₁ - a₀ := by linarith
  have r0 : 0 ≤ (a₁ - a) / (a₁ - a₀) := div_nonneg (by linarith) hs.le
  have r1 : 0 ≤ (a - a₀) / (a₁ - a₀) := div_nonneg (by linarith) hs.le
  have rs : (a₁ - a) / (a₁ - a₀) + (a - a₀) / (a₁ - a₀) = 1 := by field_simp; ring
  have ra : (a₁ - a) / (a₁ - a₀) * a₀ + (a - a₀) / (a₁ - a₀) * a₁ = a := by field_simp; ring
  have := corr_convex hN d f (a₀ := a₀) (a₁ := a₁) r0 r1 rs
  rw [ra] at this
  have := mul_le_mul_of_nonneg_left e0 r0; have := mul_le_mul_of_nonneg_left e1 r1
  have e : x * a + y = (a₁ - a) / (a₁ - a₀) * (x * a₀ + y) + (a - a₀) / (a₁ - a₀) * (x * a₁ + y) := by
    linear_combination (-x) * ra - y * rs
  linarith

theorem corr_slope {N : Point → ℝ} (hN : Gauge N) {a₀ a : ℝ} (h0 : 0 ≤ a₀) (h : a₀ ≤ a) :
    corr N a d f ≤ corr N a₀ d f + (a - a₀) * |det d f| := by
  have e : ∀ a : ℝ, 0 ≤ a → |det (a • d) f| = a * |det d f| := fun a ha => by
    rw [show det (a • d) f = a * det d f by simp [det]; ring, abs_mul, abs_of_nonneg ha]
  have key : ∀ g : Point, N (a • d + g) ≤ N (a₀ • d + g) + (a - a₀) * N d := fun g => by
    have h1 := hN.1 (a₀ • d + g) ((a - a₀) • d)
    rw [hN.2, abs_of_nonneg (by linarith : 0 ≤ a - a₀)] at h1
    rwa [show a₀ • d + g + (a - a₀) • d = a • d + g by module] at h1
  have k1 := key f; have k2 := key (-f)
  simp only [← sub_eq_add_neg] at k2
  have m1 := le_max_left (N (a₀ • d + f)) (N (a₀ • d - f)); have m2 := le_max_right (N (a₀ • d + f)) (N (a₀ • d - f))
  have hm : max (N (a • d + f)) (N (a • d - f)) ≤ max (N (a₀ • d + f)) (N (a₀ • d - f)) + (a - a₀) * N d :=
    max_le (by linarith) (by linarith)
  rw [corr, corr, e a (h0.trans h), e a₀ h0]; linarith

/-- **Five chords.** -/
theorem chords_sound (hd : Meets d f S K H) {P : List (ℕ × ℕ)} (h : chords S K H P = true) :
    Covers (fun z => 2 * (rad 5 + si 5 / 2) * len z) d f (P.map fun p => ((p.1 : ℝ) / 10 ^ 6, (p.2 : ℝ) / 10 ^ 6)) := by
  match P, h with
  | [p, q, r, u, v], h =>
    simp only [chords, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
    have h1 := above_sound hd h1; have h2 := above_sound hd h2; have h3 := above_sound hd h3
    have h4 := above_sound hd h4; have h5 := above_sound hd h5; have h6 := above_sound hd h6
    have h7 := above_sound hd h7; have h8 := above_sound hd h8; have h9 := above_sound hd h9
    have h10 : (S : ℝ) ≤ v.1 := Nat.cast_le.2 (Nat.le_of_ble_eq_true h10)
    push_cast at h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hN := β5_gauge
    intro a ha
    rcases le_total a 1 with a1 | a1
    · exact ⟨_, by simp only [List.map_cons, List.mem_cons]; exact .inl rfl, by positivity, chord hN ha a1 (by norm_num) h1 h2⟩
    rcases le_total a 2 with a2 | a2
    · exact ⟨_, by simp only [List.map_cons, List.mem_cons]; exact .inr (.inl rfl), by positivity,
        chord hN a1 a2 (by norm_num) h3 h4⟩
    rcases le_total a 4 with a3 | a3
    · exact ⟨_, by simp only [List.map_cons, List.mem_cons]; exact .inr (.inr (.inl rfl)), by positivity,
        chord hN a2 a3 (by norm_num) h5 h6⟩
    rcases le_total a 8 with a4 | a4
    · exact ⟨_, by simp only [List.map_cons, List.mem_cons]; exact .inr (.inr (.inr (.inl rfl))), by positivity,
        chord hN a3 a4 (by norm_num) h7 h8⟩
    · refine ⟨_, by simp only [List.map_cons, List.mem_cons]; exact .inr (.inr (.inr (.inr (.inl rfl)))), by positivity, ?_⟩
      have := corr_slope hN (d := d) (f := f) (by norm_num) a4
      have k := mul_le_mul_of_nonneg_left (hd.det.trans (div_le_div_of_nonneg_right h10 (by norm_num)))
        (show 0 ≤ a - 8 by linarith)
      linarith

/-! ### `f` at a vertex -/

/-- A star with `f` in a polygon is at most a star with `f` at a vertex. -/
theorem star_vertex {k : ℕ} (hk : 5 ≤ k) {κ : ℝ} {N : Point → ℝ} (hN : Gauge N) {G : AddSubgroup ℝ} {q extra h X : ℝ} {f : Point}
    {one : Prop} (hf : InPoly k κ h f) (hS : Star k κ N G q extra f one X) :
    ∃ l : ℤ, Star k κ N G q extra (h • ray k κ l) one X := by
  obtain ⟨W, z, i, j, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hX⟩ := hS
  have cv : ∀ (a : ℝ) (d : Point), Cvx fun f => corr N a d f := fun a d => by
    have := ((Aff.id.det_right (a • d)).abs.add ((((Aff.const (a • d)).add .id).gauge hN).max
      (((Aff.const (a • d)).sub .id).gauge hN))).add (Cvx.const (-(a * N d)))
    intro x y s r p1 p2 p3
    have := this x y s r p1 p2 p3
    simp only [corr]; dsimp only at this; linarith
  have cv2 := (cv a (ray k κ i.val)).add (cv b (ray k κ j.val))
  obtain ⟨l, hl⟩ := cv2.vertex hk hf
  exact ⟨l, W, z, i, j, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, by linarith⟩

end OddHulls.D
