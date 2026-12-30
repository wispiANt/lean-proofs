module
public import SignBounds.LinearPower
public import SignBounds.LinearPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace QuadraticSigns.Certificate.Far
open Finset
variable {n : ℕ}
set_option maxHeartbeats 1800000
def D : ℕ := 268435456
def unit (x : ℕ) : ℝ := x / (D:ℝ)
theorem dpos : (0:ℝ) < D := by norm_num [D]
theorem un (x : ℕ) : 0 ≤ unit x := div_nonneg (by positivity) dpos.le
theorem um {x y : ℕ} (h : x ≤ y) : unit x ≤ unit y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) dpos.le
theorem ud : unit D = 1 := div_self dpos.ne'
theorem us {a : ℕ} (h : a ≤ D) : unit (D-a) = 1 - unit a := by
  unfold unit
  rw [Nat.cast_sub h, sub_div, div_self dpos.ne']

structure W where
  A : ℕ
  L : ℕ
  R : ℕ
  Z : ℕ
  M : ℕ

def eNum (z : ℕ) := 6144*D^4 + 1536*z*D^3 + 192*z^2*D^2 + 16*z^3*D + z^4
def seriesNum (x : ℕ) := 12*D^3 + 6*x*D^2 + 4*x^2*D + 3*x^3

def test (l u C pl pu w : ℕ) (a : W) : Prop :=
  u ≤ D ∧ a.A ≤ D ∧
  (D-a.A)*C ≤ (D-u)*pl ∧ (D-l)*pu ≤ (D+a.A)*C ∧
  a.L*C ≤ D*pl ∧ (D-l)*(a.L*C+D*pu) ≤ 2*D^2*C ∧
  92*a.R*(12*D^3) ≤ 279*a.L*seriesNum (D-a.A) ∧
  a.Z*D ≤ l*a.R ∧
  w*a.A^3*(6144*D^4)^4 ≤ a.M*D^3*(eNum a.Z)^4
instance (l u C pl pu w : ℕ) (a : W) : Decidable (test l u C pl pu w a) := by
  unfold test; infer_instance

theorem rate {R L b : ℕ} (h : 92*R*(12*D^3) ≤ 279*L*seriesNum b) :
    unit R ≤ 279/92*unit L*series (unit b) := by
  have hh : 92*(R:ℝ)*(12*D^3) ≤ 279*L*(12*(D:ℝ)^3 + 6*b*D^2 + 4*b^2*D + 3*b^3) := by
    unfold seriesNum at h
    exact_mod_cast h
  have := dpos
  unfold unit series
  field_simp
  linarith only [hh]

theorem weighted {w A M z : ℕ}
    (h : w*A^3*(6144*D^4)^4 ≤ M*D^3*(eNum z)^4) :
    unit w * (unit A)^3 ≤ unit M * expPoly (unit z) := by
  have hh : (w:ℝ)*A^3*(6144*(D:ℝ)^4)^4 ≤ M*(D:ℝ)^3*(eNum z:ℝ)^4 := by
    exact_mod_cast h
  have := dpos
  have he : expPoly (unit z) = ((eNum z:ℝ)/(6144*(D:ℝ)^4))^4 := by
    unfold expPoly unit eNum
    congr 1
    push_cast
    field_simp
    ring
  rw [he]
  unfold unit
  field_simp
  apply le_of_mul_le_mul_right _ (pow_pos this 3)
  linarith only [hh]

theorem series_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : series x ≤ series y := by
  unfold series
  linarith [pow_le_pow_left₀ hx h 2,pow_le_pow_left₀ hx h 3]

theorem envelope {l u C pl pu w : ℕ} {a : W} (ht : test l u C pl pu w a)
    (hc : (0:ℝ) < C) {s t : ℝ}
    (hl : unit l ≤ 1-s) (hu : 1-s ≤ unit u) (hs : 0 < s)
    (hp : (pl:ℝ) ≤ t*C) (hq : t*C ≤ (pu:ℝ)) :
    |1-s*t| ≤ unit a.A ∧ unit a.L ≤ (1-|1-s*t|)/s := by
  obtain ⟨huD,ha,h1,h2,h3,h4,_⟩ := ht
  have hlD : l ≤ D := by
    have hh := hl.trans hu
    unfold unit at hh
    apply le_trans _ huD
    exact_mod_cast (div_le_div_iff_of_pos_right dpos).mp hh
  have hd := dpos
  have h1' : (D-(a.A:ℝ))*C ≤ (D-(u:ℝ))*pl := by
    rw [← Nat.cast_sub ha, ← Nat.cast_sub huD]; exact_mod_cast h1
  have h2' : (D-(l:ℝ))*pu ≤ (D+(a.A:ℝ))*C := by
    rw [← Nat.cast_sub hlD]; exact_mod_cast h2
  have h3' : (a.L:ℝ)*C ≤ (D:ℝ)*pl := by exact_mod_cast h3
  have h4' : (D-(l:ℝ))*(a.L*C+(D:ℝ)*pu) ≤ 2*(D:ℝ)^2*C := by
    rw [← Nat.cast_sub hlD]; exact_mod_cast h4
  unfold unit at *
  have hll := (div_le_iff₀ hd).mp hl
  have huu := (le_div_iff₀ hd).mp hu
  have hx : (0:ℝ) ≤ D-u := sub_nonneg.mpr (by exact_mod_cast huD)
  have hy : (0:ℝ) ≤ D-l := sub_nonneg.mpr (by exact_mod_cast hlD)
  have ht0 : 0 ≤ t*C := (Nat.cast_nonneg _).trans hp
  constructor
  · rw [abs_le, ← neg_div]
    constructor
    · apply (div_le_iff₀ hd).mpr
      apply le_of_mul_le_mul_right _ hc
      linarith only [h2',mul_le_mul_of_nonneg_left hq hy, mul_le_mul_of_nonneg_right hll ht0]
    · apply (le_div_iff₀ hd).mpr
      apply le_of_mul_le_mul_right _ hc
      linarith only [h1',mul_le_mul_of_nonneg_left hp hx, mul_le_mul_of_nonneg_right huu ht0]
  · rw [le_div_iff₀ hs, le_sub_comm, abs_le]
    constructor
    · field_simp
      apply le_of_mul_le_mul_right _ hc
      apply le_of_mul_le_mul_left _ hd
      linarith only [h4',mul_le_mul_of_nonneg_left hq (mul_nonneg hd.le hy),
        mul_le_mul_of_nonneg_right hll (show 0 ≤ a.L*(C:ℝ)+D*(t*C) by positivity)]
    · have hx : (a.L:ℝ) / D ≤ t := by
        apply (div_le_iff₀ hd).mpr
        apply le_of_mul_le_mul_right _ hc
        linarith only [h3',mul_le_mul_of_nonneg_left hp hd.le]
      linarith only [mul_le_mul_of_nonneg_right hx hs.le]

theorem term {l u C pl pu w : ℕ} {a : W} (ht : test l u C pl pu w a)
    (hc : (0:ℝ) < C) {s t v c : ℝ}
    (hl : unit l ≤ 1-s) (hu : 1-s ≤ unit u) (hs : 0 < s)
    (he : 3+(279/92)*(1-s)/s ≤ 3/v^2)
    (hw : c ≤ unit w)
    (hp : (pl:ℝ) ≤ t*C) (hq : t*C ≤ (pu:ℝ)) :
    c * |1-s*t| ^ ((3:ℝ)/v^2) ≤ unit a.M := by
  obtain ⟨hj,hb⟩ := envelope ht hc hl hu hs hp hq
  obtain ⟨_,ha,_,_,_,_,hr,hz,hm⟩ := ht
  have hj1 := hj.trans ((um ha).trans_eq ud)
  have hu1 : s ≤ 1 := by linarith [(un l).trans hl]
  have hn : 0 ≤ 1-unit a.A := by rw [← us ha]; exact un _
  have ht' := rate hr
  rw [us ha] at ht'
  have hr' := ht'.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hb (by norm_num))
    (series_mono hn (sub_le_sub_left hj 1)) (by unfold series; positivity)
    (by exact mul_nonneg (by norm_num) ((un _).trans hb)))
  have hx := power_estimate (abs_nonneg _) hj1 hs hu1 he (un a.R) hr'
  have hzz : unit a.Z ≤ (1-s)*unit a.R := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hl (un a.R))
    have := dpos
    unfold unit
    field_simp
    exact_mod_cast hz
  have hpw := Real.rpow_nonneg (abs_nonneg (1-s*t)) ((3:ℝ)/v^2)
  have hpp : 0 < expPoly (unit a.Z) := by linarith [expPoly_lower (un a.Z), un a.Z]
  apply le_of_mul_le_mul_right _ hpp
  rw [mul_assoc]
  apply le_trans _ (weighted hm)
  exact mul_le_mul hw (((mul_le_mul_of_nonneg_left (expPoly_mono (un _) hzz) hpw).trans hx).trans
    (pow_le_pow_left₀ (abs_nonneg _) hj 3)) (mul_nonneg hpw hpp.le) (un _)

end QuadraticSigns.Certificate.Far
