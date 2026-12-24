module

public import OddHulls.C.Exact

/-! The triangle estimate (after Pragyaan Gaur, preprint 035, Lemma 4), with the isoperimetric inequality of a triangle
in place of the Hadwiger-Finsler inequality. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real
open Chains (ang)
open EvenHulls (det dot)

theorem len_nonneg (z : Point) : 0 ≤ len z := sqrt_nonneg _
theorem len_sq (z : Point) : len z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := sq_sqrt (by positivity)
theorem len_neg (z : Point) : len (-z) = len z := by simp [len]

/-- Doubled area against the perimeter: `D ≤ p² / (6 √3)`. -/
theorem triangle_iso (u v : Point) :
    6 * √3 * |det u v| ≤ (len u + len v + len (u + v)) ^ 2 := by
  set a := len u; set b := len v; set c := len (u + v)
  have ha : 0 ≤ a := len_nonneg u; have hb : 0 ≤ b := len_nonneg v; have hc : 0 ≤ c := len_nonneg _
  have h1 : c ≤ a + b := len_add u v
  have h2 : a ≤ c + b := by
    have := len_add (u + v) (-v); rwa [add_neg_cancel_right, len_neg] at this
  have h3 : b ≤ c + a := by
    have := len_add (u + v) (-u); rwa [show u + v + -u = v by abel, len_neg] at this
  have e : 4 * |det u v| ^ 2 = (a + b + c) * ((b + c - a) * (a + c - b) * (a + b - c)) := by
    have ea := len_sq u; have eb := len_sq v; have ec := len_sq (u + v)
    simp only [Prod.fst_add, Prod.snd_add] at ec
    have : (a + b + c) * ((b + c - a) * (a + c - b) * (a + b - c)) =
      2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) - ((a ^ 2) ^ 2 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2) := by ring
    rw [this, sq_abs, ea, eb, ec, det]; ring
  set x := b + c - a; set y := a + c - b; set z := a + b - c
  have hx : 0 ≤ x := by simp only [x]; linarith
  have hy : 0 ≤ y := by simp only [y]; linarith
  have hz : 0 ≤ z := by simp only [z]; linarith
  have hp : a + b + c = x + y + z := by simp only [x, y, z]; ring
  rw [hp] at e ⊢
  have amgm : 27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
    nlinarith [mul_nonneg hx (sq_nonneg (y - z)), mul_nonneg hy (sq_nonneg (z - x)), mul_nonneg hz (sq_nonneg (x - y)),
      mul_nonneg hx (sq_nonneg (x - y)), mul_nonneg hx (sq_nonneg (x - z)), mul_nonneg hy (sq_nonneg (y - z)),
      mul_nonneg hy (sq_nonneg (x - y)), mul_nonneg hz (sq_nonneg (x - z)), mul_nonneg hz (sq_nonneg (y - z))]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have s3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  calc (6 * √3 * |det u v|) ^ 2 = 27 * (4 * |det u v| ^ 2) := by rw [mul_pow, mul_pow, s3]; ring
    _ = (x + y + z) * (27 * (x * y * z)) := by rw [e]; ring
    _ ≤ (x + y + z) * (x + y + z) ^ 3 := mul_le_mul_of_nonneg_left amgm (by positivity)
    _ = _ := by ring

theorem triangle_mass {x y z : Point} {W : ℝ} (h : len x + len y + len z ≤ W) :
    (len (x - y) ^ 2 + len (y - z) ^ 2 + len (z - x) ^ 2) / 2 + √3 * |det (x - y) (y - z)| ≤ W ^ 2 := by
  have s3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h0 := len_nonneg x; have h1 := len_nonneg y; have h2 := len_nonneg z
  have main : ∀ s : ℝ, s ^ 2 = 3 →
      (len (x - y) ^ 2 + len (y - z) ^ 2 + len (z - x) ^ 2) / 2 + s * det (x - y) (y - z) ≤ W ^ 2 := fun s hs => by
    let y' : Point := (-(1 / 2) * y.1 + s / 2 * y.2, -(s / 2) * y.1 - 1 / 2 * y.2)
    let z' : Point := (-(1 / 2) * z.1 - s / 2 * z.2, s / 2 * z.1 - 1 / 2 * z.2)
    have ey : len y' = len y := by unfold len; congr 1; simp only [y']; linear_combination (y.1 ^ 2 + y.2 ^ 2) / 4 * hs
    have ez : len z' = len z := by unfold len; congr 1; simp only [z']; linear_combination (z.1 ^ 2 + z.2 ^ 2) / 4 * hs
    have h3 : len (x + y' + z') ≤ W := by
      have := len_add (x + y') z'; have := len_add x y'; linarith
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (len_nonneg _) h3 2)
    simp only [len_sq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, det, y', z']
    linear_combination (-(y.1 - z.1) ^ 2 - (y.2 - z.2) ^ 2) / 4 * hs
  rcases abs_cases (det (x - y) (y - z)) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact main _ s3
  · rw [h, mul_neg, ← neg_mul]; exact main _ (by rw [neg_sq, s3])

/-- The triangle estimate for `W ≥ 3β`. -/
theorem triangle_len {x y z : Point} {W β : ℝ} (h : len x + len y + len z ≤ W) (hβ : 0 ≤ β) (hW : 3 * β ≤ W) :
    |det (x - y) (y - z)| + β * (len (x - y) + len (y - z) + len (z - x)) ≤ W ^ 2 / (2 * √3) + √3 * β * W := by
  have s3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have s0 : 0 < √3 := by positivity
  set p := len (x - y) + len (y - z) + len (z - x) with hp
  set D := |det (x - y) (y - z)|
  have hp0 : 0 ≤ p := by have := len_nonneg (x - y); have := len_nonneg (y - z); have := len_nonneg (z - x); linarith
  have hW0 : 0 ≤ W := by linarith
  have e1 : W ^ 2 / (2 * √3) = √3 * W ^ 2 / 6 := by field_simp; linear_combination (-2 * W ^ 2) * s3
  have m := triangle_mass h
  have i := triangle_iso (x - y) (y - z)
  rw [show x - y + (y - z) = -(z - x) by abel, len_neg, ← hp] at i
  rw [e1]
  rcases le_total p (√3 * W) with h1 | h1
  · have h2 : p ^ 2 ≤ 3 * W ^ 2 := by
      calc p ^ 2 ≤ (√3 * W) ^ 2 := pow_le_pow_left₀ hp0 h1 2
        _ = _ := by rw [mul_pow, s3]
    have h3 : D ≤ √3 * W ^ 2 / 6 := by nlinarith
    nlinarith
  · have h2 : p ^ 2 ≤ 3 * (len (x - y) ^ 2 + len (y - z) ^ 2 + len (z - x) ^ 2) := by
      rw [hp]; nlinarith [sq_nonneg (len (x - y) - len (y - z)), sq_nonneg (len (y - z) - len (z - x)),
        sq_nonneg (len (z - x) - len (x - y))]
    have h3 : p ^ 2 / 6 + √3 * D ≤ W ^ 2 := by linarith
    -- `W²/√3 - p²/(6√3) + β p` decreases for `p ≥ √3 W ≥ 3√3 β`
    have h4 : 0 ≤ (p - √3 * W) * (p + √3 * W - 6 * √3 * β) :=
      mul_nonneg (by linarith) (by nlinarith)
    have h5 : √3 * (D + β * p) ≤ √3 * (√3 * W ^ 2 / 6 + √3 * β * W) := by nlinarith
    exact le_of_mul_le_mul_left h5 s0

theorem triangle_bound {k : ℕ} {κ β W X : ℝ} {G : AddSubgroup ℝ} (hβ : 0 ≤ β) (hW : 3 * β ≤ W)
    (h : Triangle k κ (fun z => β * len z) G W X) : X ≤ W ^ 2 / (2 * √3) + √3 * β * W := by
  obtain ⟨a, b, c, i, j, l, -, -, -, ha, hb, hc, hs, hX⟩ := h
  have e : ∀ (a : ℝ) (i : ℤ), 0 ≤ a → len (a • ray k κ i) = a := fun a i ha => by
    rw [len_smul, ray, len_unit, mul_one, abs_of_nonneg ha]
  have := triangle_len (x := a • ray k κ i) (y := b • ray k κ j) (z := c • ray k κ l) (W := W) (by
    rw [e a i ha, e b j hb, e c l hc, hs]) hβ hW
  dsimp only at hX
  linarith

/-- A triangle for a smaller norm. -/
theorem Triangle.mono {k : ℕ} {κ W X : ℝ} {N N' : Point → ℝ} {G : AddSubgroup ℝ} (hN : ∀ z, N z ≤ N' z)
    (h : Triangle k κ N G W X) : Triangle k κ N' G W X := by
  obtain ⟨a, b, c, i, j, l, h1, h2, h3, ha, hb, hc, hs, hX⟩ := h
  exact ⟨a, b, c, i, j, l, h1, h2, h3, ha, hb, hc, hs,
    hX.trans (add_le_add (add_le_add (add_le_add le_rfl (hN _)) (hN _)) (hN _))⟩

end OddHulls.C
