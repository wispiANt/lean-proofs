module

public import Myers.LargeUnits
public import Myers.LargeTail
public import Myers.ScalarIntercept
public import Myers.ScalarRanges

@[expose] public section

/-! Sparse range. Measure length in units W = R s m, and
area in units W V where V = R (s+o.toNat) m. Thus the total area d is
dimensionless and the reference slope is 1. -/
namespace Myers.K7.Spr
open Finset Rect

structure Conditions (s h m : ℕ) : Prop where
  hs : 29 ≤ s
  hm : 1 ≤ m
  big : 16*m ≤ s
  lo : 2*m ≤ h
  hi : h ≤ 2*m+1

abbrev W (s m : ℕ) := B s m
abbrev V (o : Bool) (s m : ℕ) := B (s+o.toNat) m
def d (o : Bool) (s h m : ℕ) := B (2*s+o.toNat) h / (W s m * V o s m)
def l (o : Bool) (s h m : ℕ) := B (s+o.toNat) (h-m) / V o s m
def u (o : Bool) (s h m : ℕ) (x : ℚ) := U o s h (x * W s m) / (W s m * V o s m)
def z (o : Bool) (s h m : ℕ) (x y : ℚ) :=
  Z o s h (x * W s m) (y * W s m) / (W s m * V o s m)
def sl (o : Bool) (s h m : ℕ) (x : ℚ) := slope o s h (x * W s m) / V o s m

variable {s h m : ℕ} (c : Conditions s h m) (o : Bool)
theorem Conditions.sm (c : Conditions s h m) : m ≤ h := by have := c.lo; omega
theorem Conditions.s1 (c : Conditions s h m) : 1 ≤ s := by have := c.hs; omega
theorem Wpos (s m) : 0 < W s m := Bpos _ _
theorem Vpos (o s m) : 0 < V o s m := Bpos _ _
theorem area_pos (o s m) : 0 < W s m * V o s m := mul_pos (Wpos _ _) (Vpos _ _ _)
theorem lpos (o s h m) : 0 < l o s h m := div_pos (Bpos _ _) (Vpos _ _ _)

theorem le_V (o s m) : W s m ≤ V o s m := by
  rw [W,V,B_symm s,B_symm (s+o.toNat)]
  exact show (R m s : ℚ) ≤ R m (s+o.toNat) by
    exact_mod_cast R_mono m (Nat.le_add_right s _)

include c

theorem prev : B s (m-1) ≤ W s m / 17 := by
  have := c.big
  have := c.hm
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hm : 16*((m:ℚ)+1) ≤ s := by exact_mod_cast c.big
  rw [W,B_succ,Nat.succ_sub_one]
  have hp := Bpos s m
  field_simp
  linarith

theorem next_R : 9 * W s m ≤ B s (h-m+1) := by
  suffices 9 * W s m ≤ B s (m+1) by
    exact this.trans (by unfold B; exact_mod_cast R_mono s (show m+1 ≤ h-m+1 by have := c.lo; omega))
  have h1 : 1 ≤ (m:ℚ) := by exact_mod_cast c.hm
  have h2 : 16*(m:ℚ) ≤ s := by exact_mod_cast c.big
  have hp := Bpos s m
  rw [W,B_succ]
  field_simp
  linarith

theorem V_upper : V o s m ≤ W s m * (17/16) := by
  have h1 : 16*(m:ℚ) ≤ s := by exact_mod_cast c.big
  have hp := Bpos s m
  cases o
  · change B s m ≤ B s m * (17/16)
    linarith
  change B (s+1) m ≤ B s m * (17/16)
  rw [B_succ_s]
  field_simp
  linarith

theorem central : (d o s h m+1)/2 ≤ u o s h m 1 ∧
    u o s h m 1 ≤ d o s h m/2 + (if h=2*m then 9/17 else 1) := by
  have hu := central_U o s h m c.s1 c.lo c.hi
  rw [central_Z o s h m c.lo c.hi] at hu
  have h1 := le_V o s m
  have h2 := V_upper c o
  have hw := Wpos s m
  have hv := Vpos o s m
  unfold u d
  rw [one_mul]
  have h3 := mul_le_mul_of_nonneg_right h1 hw.le
  have h4 := mul_le_mul_of_nonneg_right h2 hw.le
  constructor <;> field_simp <;> unfold W V B at * <;>
    cases o <;> by_cases he : h=2*m <;>
    simp only [he,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,Bool.false_eq_true,↓reduceIte] at * <;>
    linarith only [hu,h3,h4,sq_nonneg (R s m : ℚ)]

end Myers.K7.Spr
