module

public import Myers.LimitRectEval

@[expose] public section

/-! Directed rounding of each term in the real chord test. -/
namespace Myers.K7.Limit.Rect

def prod (p q d : ℚ) := (if 0 ≤ d then q else p) * d

def lowerLine (o : Bool) (s : ℕ) (x c y : ℚ) (i j : ℕ) :=
  lowA o s x c i j - prod (lowS o s x i j) (highS o s x i j) (y-c)

def upperLine (o : Bool) (s : ℕ) (c u b : ℚ) (k : ℕ) :=
  high o s k + prod (gradQ o s (hi k)) (gradQ o s (lo k)) (u+2*b-c)

theorem prod_le {p q : ℚ} {z : ℝ} (hp : (p:ℝ) ≤ z) (hq : z ≤ q) (d : ℚ) :
    z*d ≤ (prod p q d : ℝ) := by
  unfold prod
  split
  · rename_i hd
    rw [Rat.cast_mul]
    exact mul_le_mul_of_nonneg_right hq (by exact_mod_cast hd)
  · rename_i hd
    rw [Rat.cast_mul]
    exact mul_le_mul_of_nonpos_right hp (by exact_mod_cast le_of_not_ge hd)

variable {o : Bool} {s i j : ℕ} {x c : ℚ}

theorem line_ok (hx : Encloses o s x i) (hc : Encloses o s c j) (y : ℚ) :
    (lowerLine o s x c y i j : ℝ) ≤ tang (A0 o s) (sigma0 o s) x c y := by
  have h := prod_le (hx.sigma_lo hc) (hx.sigma_hi hc) (y-c)
  rw [Rat.cast_sub] at h
  rw [lowerLine, Rat.cast_sub]
  exact sub_le_sub (hx.area_lo hc) h

theorem upper_ok (hc : Encloses o s c i) (u b : ℚ) :
    up (U0 o s) (ell0 o s) c u b ≤ (upperLine o s c u b i : ℝ) := by
  have h := prod_le hc.grad_lo hc.grad_hi (u+2*b-c)
  push_cast at h
  rw [upperLine, Rat.cast_add]
  exact add_le_add hc.uHi h

structure Hints where
  x₀ : ℕ
  x₁ : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  v : ℕ
  u : ℕ

def cornerCheck (o : Bool) (s : ℕ) (E z w a b c d e u y : ℚ) (k : Hints) : Bool :=
  let t := (u+z*y-a)/w
  valid s a k.x₀ && valid s b k.x₁ && valid s c k.c && valid s d k.d &&
    valid s e k.e && valid s (z*y) k.v && valid s ((1-z)*y) k.u &&
    decide (0 ≤ t ∧ t ≤ 1 ∧ upperLine o s e u y k.e + E ≤
      low o s k.u + ((1-t)*lowerLine o s a c y k.x₀ k.c +
        t*lowerLine o s b c y k.x₁ k.c) + lowerLine o s (z*y) d (u+y) k.v k.d)

theorem corner_ok (hs : 2 ≤ s) (H : Analytic o s) (E z w a b c d e u y : ℚ) (k : Hints)
    (hok : cornerCheck o s E z w a b c d e u y k = true) :
    Corner (U0 o s) (A0 o s) (ell0 o s) (sigma0 o s) E z w a b c d e u y := by
  simp only [cornerCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hv⟩,hu⟩,ht,ht',hle⟩ := hok
  let t := (u+z*y-a)/w
  have hm := mix_le (show 0 ≤ (t:ℝ) by exact_mod_cast ht)
    (show (t:ℝ) ≤ 1 by exact_mod_cast ht')
    (line_ok (encloses hs H ha) (encloses hs H hc) y)
    (line_ok (encloses hs H hb) (encloses hs H hc) y)
  have hv' := line_ok (encloses hs H hv) (encloses hs H hd) (u+y)
  have hu' := (encloses hs H hu).uLo
  have hle' := Rat.cast_le (K := ℝ) |>.mpr hle
  unfold Corner Cb
  refine (add_le_add (upper_ok (encloses hs H he) u y) (le_refl (E:ℝ))).trans ?_
  unfold mix at hm ⊢
  unfold t at hm
  push_cast at hm hv' hu' hle'
  exact hle'.trans (add_le_add (add_le_add hu' hm) hv')

end Myers.K7.Limit.Rect
