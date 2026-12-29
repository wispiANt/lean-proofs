module

public import Myers.LargeUnits
public import Myers.LargeTail
public import Myers.ScalarRanges
public import Myers.ScalarIntercept

@[expose] public section

/-! Multiplicative grid estimates for the dense region. The common
factor 51/50 lets us use only rational arithmetic. -/
namespace Myers.K7
open Rect
structure Central (s h m : ℕ) : Prop where
  s29 : 29 ≤ s
  m24 : 24 ≤ m
  lo : 2*m ≤ h
  hi : h ≤ 2*m+1
  dense : 23*(s+m) ≤ s*m

namespace Central
variable {s h m : ℕ} (H : Central s h m) (o : Bool)

abbrev D (o : Bool) (s h : ℕ) := B (2*s+o.toNat) h
abbrev W (s m : ℕ) := B s m
abbrev V (o : Bool) (s m : ℕ) := W s m * B (s+o.toNat) m
abbrev Zc (o : Bool) (s h m : ℕ) := Z o s h (W s m) (W s m)
include H

theorem pos : 1 ≤ s := le_trans (by decide) H.s29
theorem mp : 1 ≤ m := le_trans (by decide) H.m24

theorem peak (x : ℚ) : x * slope o s h x ≤ 3/25 * D o s h :=
  (mul_slope_le_mu o s h m H.pos H.lo H.hi x).trans
    (mul_le_mul_of_nonneg_right (mu_le s m H.pos H.mp H.dense) (Bpos _ _).le)

theorem mass : V o s m ≤ 3/25 * D o s h :=
  (omega_le_mu o s h m H.pos H.lo H.hi).trans
    (mul_le_mul_of_nonneg_right (mu_le s m H.pos H.mp H.dense) (Bpos _ _).le)

theorem center : 2*U o s h (W s m) = D o s h + Zc o s h m :=
  central_U o s h m H.pos H.lo H.hi

theorem bounds : V o s m ≤ Zc o s h m ∧ Zc o s h m ≤ 2*V o s m := by
  unfold Zc V W B
  rw [central_Z o s h m H.lo H.hi]
  have ha : (R s m:ℚ) ≤ R (s+1) m := by
    have he : B s m ≤ B (s+1) m := by
      rw [B_succ_s,le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (Bpos s m).le (Nat.cast_nonneg (α:=ℚ) m)]
    exact he
  have ht := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℚ) (R s m))
  cases o
  · change _ * (R s m:ℚ) ≤ (R s m:ℚ)^2 ∧ (R s m:ℚ)^2 ≤ 2*(_*(R s m:ℚ))
    constructor <;> nlinarith
  · simp only [↓reduceIte,Bool.toNat_true]
    split_ifs <;> constructor <;> nlinarith

theorem climb {x : ℚ} (hx : 0 < x) (n : ℕ) :
    U o s h ((51/50)^n*x) ≤ U o s h x + n*(3/1250)*D o s h := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < (51/50:ℚ)^n*x := by positivity
    rw [pow_succ',mul_assoc,Nat.cast_succ]
    linarith only [ih,H.peak o ((51/50)^n*x),
      (props o s h).U_tan _ (51/50*((51/50)^n*x)) hp.le (by positivity)]

theorem growth {x y : ℚ} (hx : 0 < x) (hy : 0 ≤ y) (n : ℕ)
    (hxy : y ≤ (51/50)^n*x) :
    U o s h y ≤ U o s h x + n*(3/1250)*D o s h :=
  ((props o s h).U_mono _ _ hy hxy).trans (H.climb o hx n)

theorem cap {x y : ℚ} (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hx' : x ≤ W s m) (hy' : y ≤ W s m) : Z o s h x y ≤ Zc o s h m := by
  refine (Z_mono o s h hx hy').trans ?_
  rw [Z_symm]
  exact Z_mono o s h (Bpos s m).le hx'

theorem z_extra {x y : ℚ} (hx : 0 ≤ x) (hx' : x ≤ W s m) (hy : W s m ≤ y) :
    Z o s h x y ≤ Zc o s h m + (U o s h y - U o s h (W s m)) := by
  have he := (props o s h).A_anti (W s m) x (W s m) (Bpos _ _).le hx hx'
  have ha := A_mono o s h x hy
  unfold A at ha he
  unfold Zc
  rw [Z_symm]
  linarith
end Central
end Myers.K7
