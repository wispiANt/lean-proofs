module

public import FixedProof.Locate.Pool
public import FixedProof.Locate.Norm
public import FixedProof.Locate.Perms

@[expose] public section

/-!
# The law of a tilted design
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {n h g : ℕ}

/-- admissible weights for `h` holes and `g` repeats; `f`, `w` have mean one -/
structure Wt (n h g : ℕ) (f w : Fin n → ℝ) (A z : ℝ) : Prop where
  A1 : 1 ≤ A
  z0 : 0 ≤ z
  n0 : 0 < n
  f0 : ∀ x, 0 ≤ f x
  w0 : ∀ x, 0 ≤ w x
  sf : ∑ x, (f x - 1) = 0
  sw : ∑ x, (w x - 1) = 0
  Vf : ((h : ℝ) / n) ^ 2 * ∑ x, (f x - 1) ^ 2 ≤ A * z ^ 2
  Vw : ((g : ℝ) / n) ^ 2 * ∑ x, (w x - 1) ^ 2 ≤ A * z ^ 2
  mf : ∀ x, (h : ℝ) / n * f x ≤ A * z ^ 2
  mw : ∀ x, (g : ℝ) / n * w x ≤ A * z ^ 2
  hh : (h : ℝ) / n ≤ A * z ^ 2
  gg : (g : ℝ) / n ≤ A * z ^ 2
  hg : (h : ℝ) * g / n ≤ A * z ^ 2
  g2 : 2 ≤ g

namespace Wt
variable {f w : Fin n → ℝ} {A z : ℝ}

/-- the normalisation -/
theorem Z_ge (W : Wt n h g f w A z) (hz : 384 * (A * z ^ 2) ≤ 1) {H P : Finset (Fin n)} (hHP : Disjoint H P) (hH : H.card = h) (hP : P.card = g) :
    1 - 14 * (A * z ^ 2) ≤ 𝔼 σ, tw H P f w σ := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast W.n0
  have q1 : ∀ m : ℕ, (m : ℝ) / n ≤ A * z ^ 2 → 4 * m ≤ n := fun m hm => by
    have : (m : ℝ) / n ≤ 1 / 4 := by linarith
    rw [div_le_iff₀ n0] at this
    exact_mod_cast (by linarith : 4 * (m : ℝ) ≤ n)
  have T := tw_ge hHP W.f0 W.w0 W.sf W.sw (by rw [hH]; exact q1 h W.hh) (by rw [hP]; exact q1 g W.gg) (by rw [hP]; exact W.g2)
  rw [hH, hP] at T
  refine le_trans ?_ T
  have e1 : 2 * (h : ℝ) ^ 2 * (∑ x, (f x - 1) ^ 2) / n ^ 2 = 2 * (((h : ℝ) / n) ^ 2 * ∑ x, (f x - 1) ^ 2) := by ring
  have e2 : 8 * (g : ℝ) ^ 2 * (∑ x, (w x - 1) ^ 2) / n ^ 2 = 8 * (((g : ℝ) / n) ^ 2 * ∑ x, (w x - 1) ^ 2) := by ring
  have e3 : ∑ x, f x * w x = n + ∑ x, (f x - 1) * (w x - 1) := by
    have : ∀ x, f x * w x = 1 + (f x - 1) + (w x - 1) + (f x - 1) * (w x - 1) := fun x => by ring
    simp only [this, sum_add_distrib, W.sf, W.sw]; simp
  have e4 : 2 * h * g * (∑ x, f x * w x) / n ^ 2 = 2 * ((h : ℝ) * g / n) + 2 * ∑ x, ((h : ℝ) / n * (f x - 1)) * ((g : ℝ) / n * (w x - 1)) := by
    have : ∑ x, ((h : ℝ) / n * (f x - 1)) * ((g : ℝ) / n * (w x - 1)) = (h : ℝ) / n * (g / n) * ∑ x, (f x - 1) * (w x - 1) := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [e3, this]; field_simp
  have e5 : 2 * ∑ x, ((h : ℝ) / n * (f x - 1)) * ((g : ℝ) / n * (w x - 1)) ≤ ((h : ℝ) / n) ^ 2 * ∑ x, (f x - 1) ^ 2 + ((g : ℝ) / n) ^ 2 * ∑ x, (w x - 1) ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by nlinarith [sq_nonneg ((h : ℝ) / n * (f x - 1) - (g : ℝ) / n * (w x - 1))]
  rw [e1, e2, e4]
  linarith [W.Vf, W.Vw, W.hg]

end Wt

/-- exponential moment of a linear function of a random set -/
lemma exp_lin (n0 : 0 < n) (K : Finset (Fin n)) {u : Fin n → ℝ} (su : ∑ x, u x = 0) {v m l : ℝ} (hv : (K.card : ℝ) / n * ∑ x, u x ^ 2 ≤ v)
    (hm : ∀ x, |u x| ≤ m) (hl : |l| * m ≤ 1) :
    𝔼 σ : Equiv.Perm (Fin n), Real.exp (l * Last.lin u (K.image σ)) ≤ Real.exp (3 * l ^ 2 * v) := by
  rw [ex_image (d := K.card) rfl fun X => Real.exp (l * Last.lin u X)]
  have hK : K.card ≤ n := by simpa using card_le_univ K
  have h1 := smean_exp_linear (M := (univ : Finset (Fin n))) (k := K.card) (by simpa using hK) su (L := m) (fun x _ => hm x) l
  rw [card_univ, Fintype.card_fin] at h1
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have v0 : 0 ≤ (K.card : ℝ) / n * ∑ x, u x ^ 2 := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  have e3 : Real.exp (|l| * m) ≤ 3 := (Real.exp_le_exp.2 hl).trans (by linarith [Real.exp_one_lt_d9])
  calc _ ≤ l ^ 2 * v * 3 := by gcongr; exact mul_nonneg (sq_nonneg _) (v0.trans hv)
    _ = _ := by ring

/-- the vectors of the two pools -/
noncomputable def vS (w : Fin n → ℝ) (s j : ℕ) (y : Fin n) : ℝ := j / s * (w y - 1)
noncomputable def vO (f w : Fin n → ℝ) (o h j₂ : ℕ) (y : Fin n) : ℝ := h / o * (f y - 1) + j₂ / o * (w y - 1)

namespace Wt
variable {f w : Fin n → ℝ} {A z : ℝ}

lemma small (W : Wt n h g f w A z) {φ : Fin n → ℝ} {m j s : ℕ} (hj : j ≤ m) {β : ℝ} (hβ : 0 < β) (hs : β * n ≤ s) (h0 : ∀ x, 0 ≤ φ x)
    (hV : ((m : ℝ) / n) ^ 2 * ∑ x, (φ x - 1) ^ 2 ≤ A * z ^ 2) (hm : ∀ x, (m : ℝ) / n * φ x ≤ A * z ^ 2) (hm' : (m : ℝ) / n ≤ A * z ^ 2) :
    (s : ℝ) / n * ∑ x, (j / s * (φ x - 1)) ^ 2 ≤ A * z ^ 2 / β ∧ ∀ x, |j / s * (φ x - 1)| ≤ A * z ^ 2 / β := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast W.n0
  have s0 : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
  have V0 : 0 ≤ ∑ x, (φ x - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have r1 : (n : ℝ) / s ≤ 1 / β := by rw [div_le_div_iff₀ s0 hβ]; linarith
  have Az : 0 ≤ A * z ^ 2 := by have := W.A1; positivity
  constructor
  · simp only [mul_pow, ← mul_sum]
    calc (s : ℝ) / n * ((j / s) ^ 2 * ∑ x, (φ x - 1) ^ 2) ≤ (s : ℝ) / n * ((m / s) ^ 2 * ∑ x, (φ x - 1) ^ 2) := by gcongr
      _ = ((m : ℝ) / n) ^ 2 * (∑ x, (φ x - 1) ^ 2) * (n / s) := by field_simp
      _ ≤ A * z ^ 2 * (1 / β) := by gcongr
      _ = _ := by ring
  · intro x
    have a1 : |φ x - 1| ≤ max (φ x) 1 := by rw [abs_le]; constructor <;> [linarith [h0 x, le_max_right (φ x) 1]; linarith [h0 x, le_max_left (φ x) 1]]
    have a2 : (m : ℝ) / n * max (φ x) 1 ≤ A * z ^ 2 := by
      rcases max_cases (φ x) 1 with h | h <;> rw [h.1]
      · exact hm x
      · linarith
    have a3 : 0 ≤ max (φ x) 1 := le_max_of_le_right zero_le_one
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j / s)]
    calc (j : ℝ) / s * |φ x - 1| ≤ m / s * max (φ x) 1 := by gcongr
      _ = (m : ℝ) / n * max (φ x) 1 * (n / s) := by field_simp
      _ ≤ A * z ^ 2 * (1 / β) := by gcongr
      _ = _ := by ring

/-- the exponential moment of the exponent of the pools -/
lemma exp_pool (W : Wt n h g f w A z) {S O : Finset (Fin n)} {j j₂ : ℕ} (hj : j ≤ g) (hj₂ : j₂ ≤ g) {β : ℝ} (hβ : 0 < β) (hS : β * n ≤ S.card) (hO : β * n ≤ O.card)
    {l : ℝ} (hl : 0 ≤ l) (hl' : l * (4 * (A * z ^ 2)) ≤ β) :
    𝔼 σ : Equiv.Perm (Fin n), Real.exp (l * (Last.lin (vS w S.card j) (S.image σ) + Last.lin (vO f w O.card h j₂) (O.image σ))) ≤ Real.exp (48 * l ^ 2 * (A * z ^ 2 / β)) := by
  obtain ⟨a1, a2⟩ := W.small hj hβ hS W.w0 W.Vw W.mw W.gg
  obtain ⟨b1, b2⟩ := W.small le_rfl hβ hO W.f0 W.Vf W.mf W.hh
  obtain ⟨c1, c2⟩ := W.small hj₂ hβ hO W.w0 W.Vw W.mw W.gg
  obtain ⟨q, hq⟩ : ∃ q, q = A * z ^ 2 / β := ⟨_, rfl⟩
  have Az : 0 ≤ A * z ^ 2 := by have := W.A1; have := W.z0; positivity
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have lq : l * (4 * q) ≤ 1 := by rw [hq, show l * (4 * (A * z ^ 2 / β)) = l * (4 * (A * z ^ 2)) / β by ring, div_le_one hβ]; exact hl'
  rw [← hq] at a1 b1 c1 ⊢
  simp only [← hq] at a2 b2 c2
  have l2 : |2 * l| = 2 * l := abs_of_nonneg (by positivity)
  have E1 := exp_lin W.n0 S (u := vS w S.card j) (by unfold vS; rw [← mul_sum, W.sw, mul_zero]) (v := q) (m := q) (l := 2 * l) a1 a2 (by rw [l2]; nlinarith)
  have E2 := exp_lin W.n0 O (u := vO f w O.card h j₂) (by unfold vO; rw [sum_add_distrib, ← mul_sum, ← mul_sum, W.sw, W.sf]; ring) (v := 4 * q) (m := 2 * q) (l := 2 * l) (by
      unfold vO
      have : ∑ x, (h / O.card * (f x - 1) + j₂ / O.card * (w x - 1)) ^ 2 ≤ 2 * ∑ x, ((h : ℝ) / O.card * (f x - 1)) ^ 2 + 2 * ∑ x, ((j₂ : ℝ) / O.card * (w x - 1)) ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun x _ => by nlinarith [sq_nonneg ((h : ℝ) / O.card * (f x - 1) - (j₂ : ℝ) / O.card * (w x - 1))]
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (O.card : ℝ) / n)
      linarith)
    (fun x => (abs_add_le _ _).trans (by linarith [b2 x, c2 x])) (by rw [l2]; nlinarith)
  calc _ ≤ 𝔼 σ : Equiv.Perm (Fin n), (1 / 2 * Real.exp (2 * l * Last.lin (vS w S.card j) (S.image σ)) + 1 / 2 * Real.exp (2 * l * Last.lin (vO f w O.card h j₂) (O.image σ))) := ex_mono fun σ => by
        obtain ⟨a, ha⟩ : ∃ a, a = Real.exp (l * Last.lin (vS w S.card j) (S.image σ)) := ⟨_, rfl⟩
        obtain ⟨b, hb⟩ : ∃ b, b = Real.exp (l * Last.lin (vO f w O.card h j₂) (O.image σ)) := ⟨_, rfl⟩
        have e1 : Real.exp (2 * l * Last.lin (vS w S.card j) (S.image σ)) = a ^ 2 := by rw [ha, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        have e2 : Real.exp (2 * l * Last.lin (vO f w O.card h j₂) (O.image σ)) = b ^ 2 := by rw [hb, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [mul_add, Real.exp_add, ← ha, ← hb, e1, e2]; nlinarith [sq_nonneg (a - b)]
    _ ≤ 1 / 2 * Real.exp (48 * l ^ 2 * q) + 1 / 2 * Real.exp (48 * l ^ 2 * q) := by
        rw [ex_add, ex_mul, ex_mul]
        refine add_le_add (mul_le_mul_of_nonneg_left (E1.trans (Real.exp_le_exp.2 ?_)) (by norm_num)) (mul_le_mul_of_nonneg_left (E2.trans (Real.exp_le_exp.2 ?_)) (by norm_num))
        · have : 0 ≤ l ^ 2 * q := by positivity
          linarith
        · exact le_of_eq (by ring)
    _ = _ := by ring

end Wt

end Locate
