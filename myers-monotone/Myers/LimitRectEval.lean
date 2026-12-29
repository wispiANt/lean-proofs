module

public import Myers.LimitRectBounds
public import Myers.LimitRectChord

@[expose] public section

/-! Every rational sample comes with a root hint checked by powering. -/
namespace Myers.K7.Limit.Rect

def lo (i : ℕ) : ℚ := i / 1099511627776
def hi (i : ℕ) : ℚ := lo (i+1)
def valid (s : ℕ) (x : ℚ) (i : ℕ) := decide (lo i ^ s ≤ x ∧ x ≤ hi i ^ s)

def low (o : Bool) (s i : ℕ) := lowerU o s (min 2 (lo i))
def high (o : Bool) (s i : ℕ) := upperU o s (min 2 (hi i))
def gradQ (o : Bool) (s : ℕ) (r : ℚ) : ℚ := max 0 (2-r) ^ (s+o.toNat)

def smaller (i j : ℕ) (a b : ℚ) :=
  if 2 < lo i + lo j then b else if hi i + hi j ≤ 2 then a else min a b

def lowA (o : Bool) (s : ℕ) (x y : ℚ) (i j : ℕ) : ℚ :=
  smaller i j
    (low o s i - if o then x*y*(2*(s+1)-s*(lo i+lo j)) else x*y)
    (mass o s - high o s j)

def inner (o : Bool) (s : ℕ) (x a b : ℚ) :=
  if o then x*((s+1)*(2-b)-s*a) else x

def lowS (o : Bool) (s : ℕ) (x : ℚ) (i j : ℕ) : ℚ :=
  smaller i j (inner o s x (hi i) (hi j)) (gradQ o s (hi j))
def highS (o : Bool) (s : ℕ) (x : ℚ) (i j : ℕ) : ℚ :=
  -smaller i j (-inner o s x (lo i) (lo j)) (-gradQ o s (lo j))

structure Encloses (o : Bool) (s : ℕ) (x : ℚ) (i : ℕ) : Prop where
  nonneg : 0 ≤ (x : ℝ)
  left : (lo i : ℝ) ≤ rt s x
  right : rt s x ≤ (hi i : ℝ)
  uLo : (low o s i : ℝ) ≤ U0 o s x
  uHi : U0 o s x ≤ (high o s i : ℝ)

abbrev Analytic (o : Bool) (s : ℕ) :=
  Props (U0 o s) (A0 o s) (ell0 o s) (sigma0 o s)

variable {o : Bool} {s i j : ℕ} {x y : ℚ}
theorem encloses (hs : 2 ≤ s) (H : Analytic o s) (h : valid s x i = true) : Encloses o s x i := by
  unfold valid at h
  have hr := of_decide_eq_true h
  have ha : 0 ≤ lo i := by unfold lo; positivity
  have hb : 0 ≤ hi i := by unfold hi lo; positivity
  have hc : (lo i : ℝ)^s ≤ x := by exact_mod_cast hr.1
  have hd : (x : ℝ) ≤ (hi i : ℝ)^s := by exact_mod_cast hr.2
  have he : 0 ≤ (x : ℝ) := (pow_nonneg (by exact_mod_cast ha) _).trans hc
  refine ⟨he,?_,?_,lowerU_ok hs H.U_mono (le_min (by norm_num) ha) (min_le_left _ _) ?_,
    upperU_ok hs H.U_mono hb he hd⟩
  · have hh := Real.rpow_le_rpow (pow_nonneg (by exact_mod_cast ha) _) hc
      (show (0:ℝ) ≤ (s:ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by exact_mod_cast ha) (by omega)] at hh
    exact hh
  · have hh := Real.rpow_le_rpow he hd (show (0:ℝ) ≤ (s:ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by exact_mod_cast hb) (by omega)] at hh
    exact hh
  · push_cast
    exact (pow_le_pow_left₀ (le_min (by norm_num) (by exact_mod_cast ha))
      (min_le_right _ _) _).trans hc

namespace Encloses
variable (a : Encloses o s x i) (b : Encloses o s y j)
include a

theorem grad_lo : (gradQ o s (hi i) : ℝ) ≤ ell0 o s x := by
  unfold gradQ ell0 grad
  push_cast
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_left a.right _)) _

theorem grad_hi : ell0 o s x ≤ (gradQ o s (lo i) : ℝ) := by
  unfold gradQ ell0 grad
  push_cast
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_left a.left _)) _

include b
theorem branch {p q : ℚ} {v : ℝ}
    (hp : rt s x + rt s y ≤ 2 → (p:ℝ) ≤ v)
    (hq : ¬rt s x + rt s y ≤ 2 → (q:ℝ) ≤ v) :
    (smaller i j p q : ℝ) ≤ v := by
  unfold smaller
  split
  · rename_i h
    have hh : (2:ℝ) < lo i + lo j := by exact_mod_cast h
    exact hq (not_le.mpr (hh.trans_le (add_le_add a.left b.left)))
  split
  · rename_i h
    have hh : (hi i : ℝ) + hi j ≤ 2 := by exact_mod_cast h
    exact hp ((add_le_add a.right b.right).trans hh)
  push_cast
  by_cases h : rt s x + rt s y ≤ 2
  · exact (min_le_left _ _).trans (hp h)
  · exact (min_le_right _ _).trans (hq h)

theorem area_lo : (lowA o s x y i j : ℝ) ≤ A0 o s x y := by
  unfold lowA
  apply branch a b
  · intro h
    rw [A0, ite_eq_left h, Rat.cast_sub]
    apply sub_le_sub a.uLo
    have hn := mul_nonneg a.nonneg b.nonneg
    unfold insideZ
    split
    · push_cast
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (add_le_add a.left b.left) (by positivity)) _) hn
    · simp
  · intro h
    rw [A0, ite_eq_right h, mass_eq, Rat.cast_sub]
    exact sub_le_sub le_rfl b.uHi

theorem sigma_lo : (lowS o s x i j : ℝ) ≤ sigma0 o s x y := by
  unfold lowS
  apply branch a b
  · intro h
    rw [sigma0, ite_eq_left h]
    unfold inner
    split
    · push_cast
      exact mul_le_mul_of_nonneg_left (sub_le_sub
        (mul_le_mul_of_nonneg_left (sub_le_sub_left b.right _) (by positivity))
        (mul_le_mul_of_nonneg_left a.right (by positivity))) a.nonneg
    · exact le_rfl
  · intro h
    rw [sigma0, ite_eq_right h]
    exact b.grad_lo

theorem sigma_hi : sigma0 o s x y ≤ (highS o s x i j : ℝ) := by
  rw [highS, Rat.cast_neg]
  apply le_neg_of_le_neg
  apply branch a b
  · intro h
    rw [sigma0, ite_eq_left h, Rat.cast_neg, neg_le_neg_iff]
    unfold inner
    split
    · push_cast
      exact mul_le_mul_of_nonneg_left (sub_le_sub
        (mul_le_mul_of_nonneg_left (sub_le_sub_left b.left _) (by positivity))
        (mul_le_mul_of_nonneg_left a.left (by positivity))) a.nonneg
    · exact le_rfl
  · intro h
    rw [sigma0, ite_eq_right h, Rat.cast_neg, neg_le_neg_iff]
    exact b.grad_hi

end Encloses
end Myers.K7.Limit.Rect
