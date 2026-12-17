module

public import EvenHulls.TriangleSeven

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle.Approx
open Real

def triple (x : ℝ) := 3*x - 4*x^3

theorem triple_mono {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1/2) (h : x ≤ y) :
    triple x ≤ triple y := by
  have h₁ : 0 ≤ 3-4*(y*y+y*x+x*x) := by
    nlinarith
  unfold triple
  linarith only [mul_nonneg (sub_nonneg.mpr h) h₁]

theorem enclose {x l u : ℝ} (h : l ≤ sin x ∧ sin x ≤ u) (hl : 0 ≤ l)
    (hu : u ≤ 1/2) : triple l ≤ sin (3*x) ∧ sin (3*x) ≤ triple u := by
  rw [sin_three_mul]
  exact ⟨triple_mono hl (h.2.trans hu) h.1, triple_mono (hl.trans h.1) hu h.2⟩

def lo (x : ℝ) := x - x^3/6 - x^5/100
def hi (x : ℝ) := x - x^3/6 + x^5/100

theorem enclose_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    lo x ≤ sin x ∧ sin x ≤ hi x := by
  have h := sin_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx])
  rw [abs_of_nonneg hx,abs_le] at h
  unfold lo hi
  constructor <;> linarith

def lower (x : ℝ) := triple (triple (triple (lo (x/27))))
def upper (x : ℝ) := triple (triple (triple (hi (x/27))))

lemma sin_enclosed {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1.5) :
    lower x ≤ sin x ∧ sin x ≤ upper x := by
  have hl : 0 ≤ lo (x/27) := by
    unfold lo
    have h := pow_le_pow_left₀ hx hx' 2
    have h' := pow_le_pow_left₀ hx hx' 4
    linarith only [hx,mul_le_mul_of_nonneg_left h hx,mul_le_mul_of_nonneg_left h' hx]
  have ht : hi (x/27) ≤ x/27 := by
    unfold hi
    have h := pow_le_pow_left₀ hx hx' 2
    have hh : 0 ≤ x^3 := by positivity
    linarith only [hh,mul_le_mul_of_nonneg_left h hh]
  have h₀ := enclose_small (x := x/27) (by linarith) (by linarith)
  have h₁ := enclose h₀ hl (by linarith)
  have l {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/2) : 0 ≤ triple y := by
    simpa [triple] using triple_mono (x:=0) (by norm_num) hy' hy
  have u {y : ℝ} (hy : 0 ≤ y) : triple y ≤ 3*y := by
    unfold triple
    linarith only [show 0 ≤ y^3 by positivity]
  have h₂ := enclose h₁ (l hl (by linarith)) (by linarith [u (hl.trans (h₀.1.trans h₀.2))])
  have h₃ := enclose h₂ (l (l hl (by linarith)) (by linarith [u hl]))
    (by linarith [u (l (hl.trans (h₀.1.trans h₀.2)) (by linarith)),u (hl.trans (h₀.1.trans h₀.2))])
  rw [show 3*(3*(3*(x/27)))=x by ring] at h₃
  exact h₃

theorem pi_bounds : 3.1415926 ≤ π ∧ π ≤ 3.1415927 := by
  constructor
  · by_contra! h
    have hu := sin_le_sin_of_le_of_le_pi_div_two (x := π/6) (y := 3.1415926/6)
      (by linarith [pi_pos]) (by linarith [two_le_pi]) (by linarith)
    rw [sin_pi_div_six] at hu
    have hh : upper (3.1415926/6) < 1/2 := by norm_num [upper,hi,triple]
    exact (not_lt_of_ge (hu.trans (sin_enclosed (by norm_num) (by norm_num)).2)) hh
  by_contra! h
  have hu := sin_le_sin_of_le_of_le_pi_div_two (x := 3.1415927/6) (y := π/6)
    (by linarith [pi_pos]) (by linarith [two_le_pi]) (by linarith)
  rw [sin_pi_div_six] at hu
  have hh : 1/2 < lower (3.1415927/6) := by norm_num [lower,lo,triple]
  exact (not_lt_of_ge ((sin_enclosed (by norm_num) (by norm_num)).1.trans hu)) hh

theorem sin_grid {m k : ℕ} {l u : ℝ} (hm : 0 < m)
    (hd : k * (3.1415927/(2*m:ℝ)) ≤ 1.5)
    (hl : l ≤ lower (k*(3.1415926/(2*m:ℝ))))
    (hu : upper (k*(3.1415927/(2*m:ℝ))) ≤ u) :
    l ≤ sin (k*alpha m) ∧ sin (k*alpha m) ≤ u := by
  have h₁ : k*(3.1415926/(2*m:ℝ)) ≤ k * alpha m := by
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right pi_bounds.1 (by positivity))
      (by positivity)
  have h₂ : k * alpha m ≤ k*(3.1415927/(2*m:ℝ)) := by
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right pi_bounds.2 (by positivity))
      (by positivity)
  have hp := pi_lower
  have h₀ : 0 ≤ k*(3.1415926/(2*m:ℝ)) := by positivity
  exact ⟨(hl.trans (sin_enclosed (by positivity) (by linarith)).1).trans
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h₁),
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h₂).trans
      ((sin_enclosed (by positivity) hd).2.trans hu)⟩

end EvenHulls.Triangle.Approx
