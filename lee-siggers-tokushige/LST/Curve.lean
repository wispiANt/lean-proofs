module

public import LST.Basic

@[expose] public section

namespace LST
noncomputable section

def den (p x : ℝ) := p^2 + (1 - 2*p)*x
def curve (p x : ℝ) := p^2 * (1-x) / den p x

variable {p x y : ℝ}

theorem den_pos (hp : 0 < p) (hq : p < 1/2) (hx : 0 ≤ x) : 0 < den p x := by
  have h : 0 < 1-2*p := by linarith
  unfold den
  positivity

theorem curve_anti (hp : 0 < p) (hq : p < 1/2) (hx : 0 ≤ x) (h : x ≤ y) :
    curve p y ≤ curve p x := by
  rw [curve, curve, div_le_div_iff₀ (den_pos hp hq (hx.trans h)) (den_pos hp hq hx)]
  unfold den
  nlinarith only [mul_nonneg (sq_nonneg (p*(1-p))) (sub_nonneg.mpr h)]

/-- The mixed section bound and the only two ways it can be sharp. -/
theorem curve_mix (hp : 0 < p) (hq : p < 1/2) (hx : 0 ≤ x) (hy : y ≤ 1)
    (h : x ≤ y) :
    (1-p)*curve p y + p*curve p x ≤ curve p ((1-p)*x+p*y) ∧
    ((1-p)*curve p y + p*curve p x = curve p ((1-p)*x+p*y) →
      x = y ∨ (x = 0 ∧ y = 1)) := by
  let m := (1-p)*x+p*y
  have hq' : 0 < 1-p := by linarith
  have hy' := hx.trans h
  have hm : 0 ≤ m := by unfold m; positivity
  have dx := den_pos hp hq hx
  have dy := den_pos hp hq hy'
  have dm := den_pos hp hq hm
  let c := (p*(1-p))^2 * (1-2*p) / (den p x * den p y * den p m)
  have hc : 0 < c := by
    have : 0 < 1-2*p := by linarith
    unfold c
    positivity
  have e : curve p m - ((1-p)*curve p y+p*curve p x) =
      c * (y-x) * ((1-p)^2*x + p^2*(1-y)) := by
    unfold curve c
    field_simp
    unfold den m
    ring
  have hh := sub_nonneg.mpr h
  have ht := sub_nonneg.mpr hy
  constructor
  · apply sub_nonneg.mp
    rw [e]
    positivity
  · intro he
    rw [← he, sub_self] at e
    rcases eq_or_lt_of_le h with h' | h'
    · exact Or.inl h'
    right
    have hz := (mul_eq_zero.mp e.symm).resolve_left
      (mul_pos hc (sub_pos.mpr h')).ne'
    constructor
    · by_contra hne
      have := mul_pos (pow_pos hq' 2) (lt_of_le_of_ne hx (Ne.symm hne))
      linarith [mul_nonneg (sq_nonneg p) ht]
    · by_contra hne
      have := mul_pos (pow_pos hp 2) (sub_pos.mpr (lt_of_le_of_ne hy hne))
      linarith [mul_nonneg (sq_nonneg (1-p)) hx]

theorem curve_product (hp : 0 < p) (hq : p < 1/2) (hx : 0 ≤ x) (h : y ≤ curve p x) :
    x*y ≤ p^2 ∧ (x*y = p^2 → x = p ∧ y = p) := by
  have hd := den_pos hp hq hx
  have he : p^2 - x * curve p x = p^2 * (x-p)^2 / den p x := by
    unfold curve
    field_simp
    unfold den
    ring
  have hl : x * curve p x ≤ p^2 :=
    sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ p^2 * (x-p)^2 / den p x))
  have hu := mul_le_mul_of_nonneg_left h hx
  refine ⟨hu.trans hl, fun eq => ?_⟩
  have ex : x = p := by
    by_contra hn
    have : 0 < p^2 * (x-p)^2 / den p x :=
      div_pos (mul_pos (pow_pos hp _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))) hd
    linarith
  rw [ex, sq] at eq
  exact ⟨ex, mul_left_cancel₀ hp.ne' eq⟩
end
end LST
