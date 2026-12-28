module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Moments
public import Joined.LastTools.PosPart
public import Joined.LastTools.Slice
public import Joined.LastTools.SliceNormal
public import Joined.LastTools.SlicePair
public import Joined.LastTools.SteinPair
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import FixedProof.Locate.Defs
public import Joined.LastTools.SlicePos

@[expose] public section

/-! Linear statistics on the slice: the vector `cen d g`, Bessel's inequality, `(17.1)`. -/

open Finset LastTools
open scoped BigOperators

namespace Locate
variable {n d : ℕ}

lemma E_add (f g : Finset (Fin n) → ℝ) : E d (fun X => f X + g X) = E d f + E d g := smean_add _ _ _
lemma E_sub (f g : Finset (Fin n) → ℝ) : E d (fun X => f X - g X) = E d f - E d g := smean_sub _ _ _
lemma E_mul (a : ℝ) (f : Finset (Fin n) → ℝ) : E d (fun X => a * f X) = a * E d f := smean_mul_left _ _ _
lemma E_sum {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin n) → ℝ) : E d (fun X => ∑ i ∈ s, f i X) = ∑ i ∈ s, E d (f i) :=
  smean_sum _ _ _
lemma E_const (h : d ≤ n) (a : ℝ) : E (n := n) d (fun _ => a) = a := smean_const (by simpa using h) a
lemma E_mono {f g : Finset (Fin n) → ℝ} (h : ∀ X, X.card = d → f X ≤ g X) : E d f ≤ E d g := smean_mono fun X _ hX => h X hX
lemma E_congr {f g : Finset (Fin n) → ℝ} (h : ∀ X, X.card = d → f X = g X) : E d f = E d g := smean_congr fun X _ hX => h X hX
lemma E_nonneg {f : Finset (Fin n) → ℝ} (h : ∀ X, X.card = d → 0 ≤ f X) : 0 ≤ E d f := smean_nonneg fun X _ hX => h X hX
lemma E_le (h : d ≤ n) {f : Finset (Fin n) → ℝ} {a : ℝ} (hf : ∀ X, X.card = d → f X ≤ a) : E d f ≤ a :=
  (E_mono hf).trans_eq (E_const h a)

lemma abs_E_le (f : Finset (Fin n) → ℝ) : |E d f| ≤ E d fun X => |f X| := abs_le.2
  ⟨by have := E_mono (d := d) (f := fun X => (-1) * |f X|) (g := f) fun X _ => by linarith [neg_abs_le (f X)]
      rw [E_mul] at this; linarith, E_mono fun X _ => le_abs_self _⟩

/-- Cauchy–Schwarz -/
lemma E_cs (f g : Finset (Fin n) → ℝ) : E d (fun X => f X * g X) ^ 2 ≤ E d (fun X => f X ^ 2) * E d fun X => g X ^ 2 := by
  unfold E smean
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, expect_eq_sum_div_card, div_pow, div_mul_div_comm, ← sq]
  gcongr
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- Hölder with a fourth moment, for functions with values in `[0, 1]` -/
lemma E_holder {f g : Finset (Fin n) → ℝ} (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) :
    E d (fun X => f X * |g X|) ^ 4 ≤ E d f ^ 3 * E d fun X => g X ^ 4 := by
  have f0 := E_nonneg (d := d) (f := f) fun X _ => (hf X).1
  have g0 := E_nonneg (d := d) (f := fun X => g X ^ 4) fun X _ => by positivity
  have h0 := E_nonneg (d := d) (f := fun X => f X * |g X|) fun X _ => mul_nonneg (hf X).1 (abs_nonneg _)
  have h1 := E_cs (d := d) (fun X => √(f X)) fun X => √(f X) * |g X|
  have h2 := E_cs (d := d) (fun X => √(f X)) fun X => √(f X) * |g X| ^ 2
  have e1 : (fun X => √(f X) * (√(f X) * |g X|)) = fun X => f X * |g X| := by
    ext X; rw [← mul_assoc, Real.mul_self_sqrt (hf X).1]
  have e2 : (fun X => √(f X) * (√(f X) * |g X| ^ 2)) = fun X => f X * |g X| ^ 2 := by
    ext X; rw [← mul_assoc, Real.mul_self_sqrt (hf X).1]
  have e3 : (fun X => √(f X) ^ 2) = f := by ext X; exact Real.sq_sqrt (hf X).1
  have e4 : (fun X => (√(f X) * |g X|) ^ 2) = fun X => f X * |g X| ^ 2 := by ext X; rw [mul_pow, Real.sq_sqrt (hf X).1]
  have e5 : E d (fun X => (√(f X) * |g X| ^ 2) ^ 2) ≤ E d fun X => g X ^ 4 := E_mono fun X _ => by
    rw [mul_pow, Real.sq_sqrt (hf X).1, ← pow_mul, show 2 * 2 = 4 from rfl, Even.pow_abs (by decide)]
    exact mul_le_of_le_one_left (by positivity) (hf X).2
  rw [e1, e3, e4] at h1
  rw [e2, e3] at h2
  have h3 := E_nonneg (d := d) (f := fun X => f X * |g X| ^ 2) fun X _ => mul_nonneg (hf X).1 (by positivity)
  calc E d (fun X => f X * |g X|) ^ 4 = (E d (fun X => f X * |g X|) ^ 2) ^ 2 := by ring
    _ ≤ (E d f * E d fun X => f X * |g X| ^ 2) ^ 2 := by gcongr
    _ = E d f ^ 2 * E d (fun X => f X * |g X| ^ 2) ^ 2 := by ring
    _ ≤ E d f ^ 2 * (E d f * E d fun X => g X ^ 4) := by gcongr; exact h2.trans (by gcongr)
    _ = _ := by ring

lemma vfac_eq : vfac (univ : Finset (Fin n)) d = vf n d := by unfold vfac vf; rw [card_univ, Fintype.card_fin]

lemma vf_pos (h0 : 0 < d) (h : d < n) : 0 < vf n d := by
  rw [← vfac_eq]; exact vfac_pos h0 (by simpa using h)

lemma E_one (h : d ≤ n) (x : Fin n) : E d (one x) = d / n := by
  have := smean_mem (M := (univ : Finset (Fin n))) (k := d) (by simpa using h) (mem_univ x)
  rw [card_univ, Fintype.card_fin] at this; exact this

lemma lin_eq (c : Fin n → ℝ) (X : Finset (Fin n)) : Last.lin c X = ∑ x, c x * one x X := by
  unfold Last.lin one; simp

lemma sum_mul_cen (g : Finset (Fin n) → ℝ) (c : Fin n → ℝ) :
    ∑ x, c x * cen d g x = E d fun X => g X * (Last.lin c X - d / n * ∑ x, c x) := by
  unfold cen
  simp_rw [← E_mul]
  rw [← E_sum]
  congr 1; ext X
  rw [lin_eq, mul_sum, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma sum_cen (g : Finset (Fin n) → ℝ) (h0 : 0 < n) : ∑ x, cen d g x = 0 := by
  have h := sum_mul_cen (d := d) g fun _ => 1
  simp only [one_mul] at h
  rw [h, show (0 : ℝ) = E (n := n) d fun X => 0 * (0 : ℝ) by rw [E_mul, zero_mul]]
  refine E_congr fun X hX => ?_
  have : (n : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  simp only [Last.lin, sum_const, card_univ, Fintype.card_fin, hX, nsmul_eq_mul, mul_one]
  field_simp; ring

lemma inner_cen {c : Fin n → ℝ} (hc : ∑ x, c x = 0) (g : Finset (Fin n) → ℝ) :
    ∑ x, c x * cen d g x = E d fun X => g X * Last.lin c X := by rw [sum_mul_cen, hc]; simp

lemma E_lin (h : d ≤ n) {c : Fin n → ℝ} (hc : ∑ x, c x = 0) : E d (Last.lin c) = 0 := by
  have := smean_linear (M := (univ : Finset (Fin n))) (k := d) (by simpa using h) c
  rw [hc, mul_zero] at this; exact this

lemma E_lin_sq (h : d ≤ n) {c : Fin n → ℝ} (hc : ∑ x, c x = 0) : E d (fun X => Last.lin c X ^ 2) = vf n d * ∑ x, c x ^ 2 := by
  have := smean_sq (M := (univ : Finset (Fin n))) (k := d) (by simpa using h) hc
  rw [card_univ, Fintype.card_fin] at this; exact this

lemma vf_le_one (h : d ≤ n) (h2 : 2 ≤ n) : vf n d ≤ 1 := by
  have h1 : (d : ℝ) ≤ n := by exact_mod_cast h
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  unfold vf
  rw [div_le_one (by nlinarith)]
  nlinarith [sq_nonneg ((n : ℝ) - 2 * d), mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ (n : ℝ) - 2)]

lemma E_lin_four (h : d ≤ n) {c : Fin n → ℝ} (hc : ∑ x, c x = 0) :
    E d (fun X => Last.lin c X ^ 4) ≤ 2 * momC 4 * (∑ x, c x ^ 2) ^ 2 := by
  have := smean_abs_rpow_le_norm (M := (univ : Finset (Fin n))) (k := d) (by simpa using h) hc (s := 4) (by norm_num)
  have e : √(∑ x, c x ^ 2) ^ (4 : ℝ) = (∑ x, c x ^ 2) ^ 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, show 4 = 2 * 2 from rfl, pow_mul,
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  rw [e] at this
  refine le_trans (le_of_eq (E_congr fun X _ => ?_)) this
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs (by decide)]; rfl

/-- a vector is bounded by its products with centred vectors -/
lemma sq_le_of_inner {m : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∑ x, m x * m x ≤ B * √(∑ x, m x ^ 2)) : ∑ x, m x ^ 2 ≤ B ^ 2 := by
  have h0 : 0 ≤ ∑ x, m x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have e : ∑ x, m x * m x = √(∑ x, m x ^ 2) * √(∑ x, m x ^ 2) := by
    rw [Real.mul_self_sqrt h0]; exact sum_congr rfl fun x _ => by ring
  rw [e] at h
  rcases (Real.sqrt_nonneg (∑ x, m x ^ 2)).eq_or_lt with h1 | h1
  · rw [← Real.sq_sqrt h0, ← h1]; nlinarith [sq_nonneg B]
  · have := le_of_mul_le_mul_right h h1
    rw [← Real.sq_sqrt h0]; gcongr

/-- Bessel -/
lemma sum_cen_sq_le (hn : 0 < n) (h : d ≤ n) (h2 : 2 ≤ n) (g : Finset (Fin n) → ℝ) :
    ∑ x, cen d g x ^ 2 ≤ vf n d * E d fun X => g X ^ 2 := by
  have hv : 0 ≤ vf n d := by
    have : (d : ℝ) ≤ n := by exact_mod_cast h
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    unfold vf; apply div_nonneg <;> apply mul_nonneg <;> first | positivity | linarith
  have hg := E_nonneg (d := d) (f := fun X => g X ^ 2) fun X _ => sq_nonneg _
  rw [← Real.sq_sqrt (mul_nonneg hv hg)]
  refine sq_le_of_inner (Real.sqrt_nonneg _) ?_
  have hs := sum_cen (d := d) g hn
  rw [inner_cen hs, ← Real.sqrt_mul (mul_nonneg hv hg)]
  refine Real.le_sqrt_of_sq_le ((E_cs _ _).trans_eq ?_)
  rw [E_lin_sq h hs]; ring

lemma layerSq_nonneg (h0 : 0 < d) (h : d < n) (g : Finset (Fin n) → ℝ) : 0 ≤ layerSq d g :=
  add_nonneg (sq_nonneg _) (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (vf_pos h0 h).le)

lemma layerSq_le (h0 : 0 < d) (h : d < n) (g : Finset (Fin n) → ℝ) : layerSq d g ≤ 2 * E d fun X => g X ^ 2 := by
  have h1 := sum_cen_sq_le (by omega) h.le (by omega) g
  have h2 := E_cs (d := d) g fun _ => 1
  simp only [mul_one, one_pow, E_const h.le] at h2
  have h3 := (div_le_iff₀' (vf_pos h0 h)).2 h1
  unfold layerSq; linarith

lemma cen_add (f g : Finset (Fin n) → ℝ) (x : Fin n) : cen d (fun X => f X + g X) x = cen d f x + cen d g x := by
  unfold cen; rw [← E_add]; congr 1; ext X; ring

lemma cen_sub (f g : Finset (Fin n) → ℝ) (x : Fin n) : cen d (fun X => f X - g X) x = cen d f x - cen d g x := by
  unfold cen; rw [← E_sub]; congr 1; ext X; ring

lemma layerSq_add_le (h0 : 0 < d) (h : d < n) (f g : Finset (Fin n) → ℝ) :
    layerSq d (fun X => f X + g X) ≤ 2 * layerSq d f + 2 * layerSq d g := by
  have hv := vf_pos h0 h
  unfold layerSq
  rw [E_add]
  have h1 : ∑ x, cen d (fun X => f X + g X) x ^ 2 ≤ 2 * ∑ x, cen d f x ^ 2 + 2 * ∑ x, cen d g x ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by rw [cen_add]; nlinarith [sq_nonneg (cen d f x - cen d g x)]
  have h2 := div_le_div_of_nonneg_right h1 hv.le
  rw [add_div, mul_div_assoc, mul_div_assoc] at h2
  nlinarith [sq_nonneg (E d f - E d g)]

/-- **(17.1)**, first half: the projection of a function `|g| ≤ e`, `0 ≤ e ≤ 1`, is of order `(E e)^{3/2}`; fourth powers are avoided by
`s² = (E e)`. -/
lemma layerSq_event (h0 : 0 < d) (h : d < n) {e g : Finset (Fin n) → ℝ} (he : ∀ X, 0 ≤ e X ∧ e X ≤ 1) (hg : ∀ X, |g X| ≤ e X) :
    layerSq d g ≤ (1 + √(2 * momC 4) / vf n d) * (E d e * √(E d e)) := by
  have hv := vf_pos h0 h
  have e0 := E_nonneg (d := d) (f := e) fun X _ => (he X).1
  have e1 := E_le h.le (f := e) (a := 1) fun X _ => (he X).2
  have hs1 : √(E d e) ≤ 1 := Real.sqrt_le_one.2 e1
  have hs := Real.sqrt_nonneg (E d e)
  have a1 : |E d g| ≤ E d e := (abs_E_le g).trans (E_mono fun X _ => hg X)
  have a2 : E d g ^ 2 ≤ E d e * √(E d e) := by
    rw [← sq_abs]
    calc |E d g| ^ 2 ≤ E d e ^ 2 := by gcongr
      _ = E d e * (√(E d e) * √(E d e)) := by rw [Real.mul_self_sqrt e0]; ring
      _ ≤ E d e * (√(E d e) * 1) := by gcongr
      _ = _ := by ring
  have sc := sum_cen (d := d) g (by omega)
  have M0 : (0 : ℝ) ≤ 2 * momC 4 := by have := momC_pos 4; positivity
  have a3 : ∑ x, cen d g x ^ 2 ≤ √(2 * momC 4) * (E d e * √(E d e)) := by
    have hm : 0 ≤ ∑ x, cen d g x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have b1 : ∑ x, cen d g x * cen d g x = ∑ x, cen d g x ^ 2 := sum_congr rfl fun x _ => by ring
    have b2 := inner_cen (d := d) sc g
    rw [b1] at b2
    have b3 : ∑ x, cen d g x ^ 2 ≤ E d fun X => e X * |Last.lin (cen d g) X| := by
      rw [b2]; exact E_mono fun X _ => (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hg X)
    have b4 := (pow_le_pow_left₀ hm b3 4).trans (E_holder (d := d) (g := Last.lin (cen d g)) he)
    have b5 := b4.trans (mul_le_mul_of_nonneg_left (E_lin_four h.le sc) (by positivity))
    set m := ∑ x, cen d g x ^ 2
    rcases hm.eq_or_lt with h1 | h1
    · rw [← h1]; positivity
    have b6 : m ^ 2 ≤ E d e ^ 3 * (2 * momC 4) := by
      have : m ^ 2 * m ^ 2 ≤ E d e ^ 3 * (2 * momC 4) * m ^ 2 := by linarith
      exact le_of_mul_le_mul_right this (by positivity)
    refine le_of_sq_le_sq ?_ (by positivity)
    calc m ^ 2 ≤ E d e ^ 3 * (2 * momC 4) := b6
      _ = (√(2 * momC 4) * (E d e * √(E d e))) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt M0, Real.sq_sqrt e0]; ring
  unfold layerSq
  have a4 := div_le_div_of_nonneg_right a3 hv.le
  calc _ ≤ E d e * √(E d e) + √(2 * momC 4) * (E d e * √(E d e)) / vf n d := add_le_add a2 a4
    _ = _ := by ring

end Locate
