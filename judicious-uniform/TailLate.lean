module

public import TailUniform
public import RightTransfer

@[expose] public section

open Set Real
noncomputable section
namespace TwoColours.Tail
open Entropy

/-! Split off the zeroth late cost. For the next five indices exploit
either the exponential envelope for the ratio or the quadratic bound
on the price, then use a geometric majorant for the rest. -/

private def lateCost (j : ℕ) : ℝ :=
  if j = 0 then 0.00556 else if j < 6 then 0.00045 else 0.025/2^j

private lemma lateSum (n : ℕ) :
    (∑ j ∈ Finset.range (n+6), lateCost j) + 0.050/2^(n+6) = 0.00859125 := by
  induction n with
  | zero => norm_num [Finset.sum_range_succ,lateCost]
  | succ n ih =>
    rw [show n.succ+6 = n+6+1 by omega,Finset.sum_range_succ,lateCost,
      ite_eq_right (show n+6 ≠ 0 by omega),ite_eq_right (show ¬ n+6 < 6 by omega),pow_succ]
    convert ih using 1
    ring

private lemma moment_linear {X : ℝ} (hx : 0 ≤ X) (hu : X ≤ 1.45)
    {j : ℕ} (hj : j ≠ 0) : Binomial.moment j X ≤ X := by
  apply le_trans (Binomial.moment_factorial _ _)
  rw [div_le_iff₀ (by positivity)]
  induction j with
  | zero => contradiction
  | succ j ih =>
    by_cases h : j = 0
    · subst j; simp
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,mul_left_comm X]
    have ht : X ≤ (↑(j+1:ℕ):ℝ) := hu.trans ((show (1.45:ℝ) ≤ 2 by norm_num).trans
      (by exact_mod_cast (show 2 ≤ j+1 by omega)))
    rw [mul_comm (↑(j+1:ℕ):ℝ)]
    exact mul_le_mul (ih h) ht hx (by positivity)

private lemma lateProduct {A Y X R n : ℝ} (ha : 0 ≤ A) (hy : 0 ≤ Y)
    (hu : A ≤ 8/3) (hv : A * exp X ≤ 12) (hw : Y ≤ 0.00208) (j : ℕ)
    (hn : 29900 ≤ n) (hr : 0 ≤ R) (hx : 0 ≤ X) (he : n*Y = R*X)
    (hc : R ≤ 1.12 ∨ R*X^2 ≤ 2.90 ∧ X ≤ 1.45) :
    A * Y * Binomial.moment j X ≤ lateCost j := by
  have hp : 0 < n := by linarith
  unfold lateCost
  split
  · exact (mul_le_of_le_one_right (mul_nonneg ha hy) (Binomial.moment_one _ _)).trans
      ((mul_le_mul hu hw hy (by norm_num)).trans (by norm_num))
  next hj =>
    split
    · apply le_of_mul_le_mul_left _ hp
      rcases hc with h|⟨h,h'⟩
      · have h1 := (mul_le_mul_of_nonneg_left
          (show X ≤ exp X by linarith only [add_one_le_exp X]) ha).trans hv
        have h2 := mul_le_mul h1 h hr (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left (Binomial.moment_one j X) (mul_nonneg ha hy)
        linarith only [mul_le_mul_of_nonneg_left h3 hp.le,congrArg (A * ·) he,h2,hn]
      · have h1 := mul_le_mul hu h (by positivity) (by norm_num)
        have h2 := mul_le_mul_of_nonneg_left (moment_linear hx h' hj) (mul_nonneg ha hy)
        linarith only [mul_le_mul_of_nonneg_left h2 hp.le,congrArg (A * X * ·) he,h1,hn]
    · refine (mul_le_mul_of_nonneg_left (Binomial.moment_exp _ _) (mul_nonneg ha hy)).trans ?_
      rw [← mul_div_assoc, mul_right_comm A Y]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul hv hw hy (by norm_num)).trans (by norm_num)) (by positivity)

variable {r : ℕ} {L : ℝ} (hr : 29929 ≤ r) (hl : 173 ≤ L) (he : L^2 = r)
    (k : Knots r (3/8) (tailE r) L (0.8/L) 0)
    (u : Uniform k.clock k.strip.m L)

include hr k in
private lemma transferred {p : ℝ} (hp : p ∈ Ico (1/2:ℝ) 1) :
    singleLate k.clock (clockRate k.clock) (cut k.clock) 0 p ≤ lateCost 0 := by
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hp.1],hp.2⟩
  have hr' : (29929:ℝ) ≤ r := by exact_mod_cast hr
  rcases lt_or_ge p (tailE r) with h | h
  · have hz : cut k.clock 1 p ∈ Icc (0:ℝ) (1/2) := by
      have hm : k.clock.h (1/2) ≤ k.clock.h 1 :=
        k.clock.hm ⟨by norm_num,by norm_num⟩ ⟨zero_le_one,le_rfl⟩ (by norm_num)
      have ha := k.clock.above (1/2) ⟨by norm_num,by norm_num⟩
      rw [k.clock.h1] at hm
      simp only [cut,one_ne_zero,↓reduceIte,min_eq_right hp.1,mem_Icc]
      constructor <;> linarith
    refine (right_transfer hr ⟨hp.1,h.le⟩ hz ?_
      ((div_le_one (k.clock.budget _ hp').1).mpr (k.budget _ hp'))).trans ?_
    · change (↑(r-1:ℕ):ℝ)*((k.strip.h p-p)/(1-p)) ≤ _
      rw [Strip.h,show k.strip.F = 3/8 from rfl,show k.strip.E = tailE r from rfl,
        ite_eq_right (not_lt.mpr (k.half.le.trans hp.1)),ite_eq_left h]
      change (↑(r-1:ℕ):ℝ)*((ClockData.strip (r-1) (logStrip r (tailE r) L)
        (phi r (0.8/L) 0) p-p)/(1-p)) ≤ _
      rw [ClockData.strip,logStrip,branch,ite_eq_right (not_lt.mpr hp.1)]
      exact (tailX_bound hr k.join.1 0 ⟨hp.1,h.le⟩).1
    · norm_num [lateCost]
      rw [div_le_iff₀ (show 0 < (r:ℝ) by linarith)]
      linarith
  · rw [singleLate,ell,eta,beyond k h,sub_self,zero_div]
    norm_num [lateCost]

include hr hl he k u in
theorem late :
    ∃ D : ℕ → ℝ, (∀ j < r-1, ∀ p ∈ Ioo (0:ℝ) 1,
      singleLate k.clock (clockRate k.clock) (cut k.clock) j p ≤ D j) ∧
      (∑ j ∈ Finset.range (r-1), D j) ≤ 0.00859125 := by
  refine ⟨lateCost,?_,?_⟩
  · intro j hj p hp
    have hr' : (29929:ℝ) ≤ r := by exact_mod_cast hr
    have hy := mul_nonneg (clockRate_nn k.clock _ hp) (eta_nn k.clock hp)
    have ha := div_nonneg (ratio_nn k.clock hp) (k.clock.hpos (Ioo_subset_Icc_self hp)).le
    have hw : clockRate k.clock p * eta k.clock p ≤ 0.00208 := by
      have hn : (0:ℝ) < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
      apply le_of_mul_le_mul_left _ hn
      rw [mul_left_comm]
      refine (u.rx p hp).trans ?_
      rw [Nat.cast_sub (by omega),Nat.cast_one,← he]
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ L by linarith)]
    have hn : (29900:ℝ) ≤ ↑(r-1:ℕ) := by exact_mod_cast (show 29900 ≤ r-1 by omega)
    have hx0 : 0 ≤ x k.clock p := mul_nonneg (by positivity) (eta_nn _ hp)
    have eq : ↑(r-1:ℕ)*(clockRate k.clock p * eta k.clock p) =
        clockRate k.clock p * x k.clock p := by unfold x; ring
    rcases lt_or_ge p (1/2) with h|h
    · have hz : cut k.clock (j+1) p = 1-k.clock.h p := by
        simp only [cut,min_eq_left h.le,Nat.succ_ne_zero,↓reduceIte,ite_self]
      obtain ⟨_,_,h1,h2⟩ := u.left p ⟨hp.1,h⟩
      exact ((shape k).late_moment hj hp hz).trans (lateProduct ha hy h1 h2 hw j hn (clockRate_nn k.clock _ hp) hx0 eq (u.cases p hp))
    · rcases eq_or_ne j 0 with hj0 | hj0
      · subst j
        exact transferred hr k ⟨h,hp.2⟩
      have hz : cut k.clock (j+1) p = 1-k.clock.h p := by
        simp [cut,hj0]
      obtain ⟨_,h1,h2,_⟩ := u.right p ⟨h,hp.2⟩
      have hx : x k.clock p ≤ 1 :=
        h2.trans ((div_le_one (by linarith : 0 < (r:ℝ))).mpr (by linarith))
      have hh : ratio k.clock p / k.clock.h p * exp (x k.clock p) ≤ 12 :=
        (mul_le_mul h1 (exp_le_exp.mpr hx) (exp_pos _).le (by norm_num)).trans
          (by linarith [exp_one_lt_d9])
      exact ((shape k).late_moment hj hp hz).trans
        (lateProduct ha hy (h1.trans (by norm_num)) hh hw j hn (clockRate_nn k.clock _ hp) hx0 eq (u.cases p hp))
  · rw [show r-1 = r-7+6 by omega]
    have h := lateSum (r-7)
    linarith only [h,show (0:ℝ) ≤ 0.050/2^(r-7+6) by positivity]

end TwoColours.Tail
