module

public import Duchi.Reduction

@[expose] public section

/-! Derivative-free minimization for n ≥ 96. In the case x² < U(t), shift
to z = √U(t). The secant estimates in slope control both terms of F. -/

noncomputable section
namespace Duchi
open Real Set

structure Large (a c : ℝ) : Prop where
  ap : 0 < a
  cp : 0 ≤ c
  au : a ≤ 1/94
  cu : c ≤ a/95

namespace Large
variable {a c : ℝ} (L : Large a c)
include L

lemma lowerU {t : ℝ} (tp : 0 < t) (tu : t ≤ 1) : 7*a ≤ U a c t := by
  have e : 7 ≤ 3/t+3+t := by
    have : (4-t)*t ≤ 3 := by nlinarith
    linarith [(le_div_iff₀ tp).mpr this]
  unfold U
  linarith only [mul_le_mul_of_nonneg_left e L.ap.le, div_nonneg L.cp (sq_nonneg t)]

lemma coarse {t : ℝ} (ht : 2/3 ≤ t) (tu : t ≤ 1) : U a c t < 39/400 := by
  have tp : 0 < t := by linarith
  have e : 3/t ≤ 9/2 := (div_le_iff₀ tp).mpr (by linarith)
  have b : c/t^2 ≤ 3*c := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ 3*t^2 by nlinarith) L.cp])
  unfold U
  linarith only [mul_le_mul_of_nonneg_left (show 3/t+3+t ≤ 17/2 by linarith) L.ap.le,
    L.au,L.cu,b]

lemma fine {t : ℝ} (ht : 19/20 ≤ t) (tu : t ≤ 1) : U a c t < (7/25)^2 := by
  have tp : 0 < t := by linarith
  have e : 3/t ≤ 60/19 := (div_le_iff₀ tp).mpr (by linarith)
  have b : c/t^2 ≤ 2*c := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ 2*t^2 by nlinarith) L.cp])
  unfold U
  linarith only [mul_le_mul_of_nonneg_left (show 3/t+3+t ≤ 60/19+4 by linarith) L.ap.le,
    L.au,L.cu,b]

lemma trial : F a c (7/25) < 1 := by
  have e : √(1-(7/25:ℝ)^2) = 24/25 := by
    rw [show 1-(7/25:ℝ)^2 = (24/25)^2 by norm_num,sqrt_sq (by norm_num)]
  unfold F base
  rw [e]
  linarith [L.fine (t := 24/25) (by norm_num) (by norm_num)]

lemma minimum : ∃ M, Minimum a c M := by
  let I := Icc a (√(1/2))
  have d : (7/25:ℝ) ∈ I :=
    ⟨by linarith [L.au], (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)⟩
  have sub (x : ℝ) (hx : x ∈ I) : arc x :=
    ⟨L.ap.trans_le hx.1, (le_sqrt (L.ap.trans_le hx.1).le (by norm_num)).mp hx.2⟩
  have cont : ContinuousOn (F a c) I := by
    intro x hx
    obtain ⟨xp,xu⟩ := sub x hx
    have tp : 0 < √(1-x^2) := sqrt_pos.mpr (by linarith)
    have t : ContinuousAt (fun y : ℝ => √(1-y^2)) x :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).sqrt
    apply ContinuousAt.continuousWithinAt
    unfold F base U
    exact ((continuousAt_const.div t tp.ne').sub continuousAt_const).add
      (((continuousAt_const.mul (((continuousAt_const.div t tp.ne').add continuousAt_const).add t)).add
        (continuousAt_const.div (t.pow 2) (pow_ne_zero 2 tp.ne'))).div continuousAt_id xp.ne')
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_,d⟩ cont
  refine ⟨_,s,sub _ hs,rfl,fun y hy => ?_⟩
  rcases le_total a y with e|e
  · exact hmin ⟨e,(le_sqrt hy.1.le (by norm_num)).mpr hy.2⟩
  have p : 0 < √(1-y^2) := sqrt_pos.mpr (by linarith [hy.2])
  have u : √(1-y^2) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith⟩
  have z := L.lowerU p u
  have j : 7 ≤ U a c √(1-y^2)/y := (le_div_iff₀ hy.1).mpr (by linarith)
  have b : 3 ≤ 3/√(1-y^2) := (le_div_iff₀ p).mpr (by linarith)
  apply le_trans (hmin d)
  have q := L.trial
  unfold F base at *
  linarith only [q,j,b]

omit L in
lemma slope {x z t r : ℝ} (xp : 0 ≤ x) (xz : x < z) (zu : z ≤ 7/25)
    (tp : 0 < t) (rp : 0 < r) (et : t^2 = 1-x^2) (er : r^2 = 1-z^2) :
    r ≤ t ∧ base r - base t ≤ 19/20*(z-x) ∧ 1/r^2 - 1/t^2 ≤ z-x := by
  have rt : r ≤ t := by nlinarith
  have lr : 24/25 ≤ r := by nlinarith
  have lt := lr.trans rt
  have l : (24/25)^2 ≤ r*t := by rw [sq]; exact mul_le_mul lr lt (by norm_num) rp.le
  have e : t-r ≤ 7/24*(z-x) := by
    linarith only [et,er,mul_le_mul_of_nonneg_left (show z+x ≤ 14/25 by linarith)
      (sub_nonneg.mpr xz.le),mul_le_mul_of_nonneg_left
      (show 48/25 ≤ t+r by linarith) (sub_nonneg.mpr rt)]
  refine ⟨rt,?_,?_⟩
  · unfold base
    field_simp
    linarith only [e,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr xz.le),xz]
  · field_simp
    have w := pow_le_pow_left₀ (by norm_num) l 2
    linarith only [et,er,mul_le_mul_of_nonneg_left (show z+x ≤ 14/25 by linarith)
      (sub_nonneg.mpr xz.le),mul_le_mul_of_nonneg_right w (sub_nonneg.mpr xz.le),xz]

lemma shifted {x z t : ℝ} (xp : 0 ≤ x) (xz : x < z) (zu : z ≤ 7/25)
    (tp : 0 < t) (et : t^2 = 1-x^2) (ez : z^2 = U a c t) :
    F a c z ≤ base t + 2*z-x := by
  let r := √(1-z^2)
  have zp : 0 < z := xp.trans_lt xz
  have rp : 0 < r := sqrt_pos.mpr (by nlinarith)
  have er : r^2 = 1-z^2 := sq_sqrt (by nlinarith)
  obtain ⟨rt,b,d⟩ := slope xp xz zu tp rp et er
  have u : U a c r - U a c t ≤ a*(z-x) := by
    unfold base at b
    have w : c ≤ a/20 := by linarith [L.cu,L.ap]
    unfold U
    simp only [div_eq_mul_inv,one_mul] at d ⊢
    simp only [div_eq_mul_inv] at b
    linarith only [mul_le_mul_of_nonneg_left b L.ap.le,
      mul_le_mul_of_nonneg_left d L.cp, mul_le_mul_of_nonneg_right w (sub_nonneg.mpr xz.le),
      mul_le_mul_of_nonneg_left rt L.ap.le]
  have a1 : a ≤ z/25 := by nlinarith [L.lowerU tp (by nlinarith)]
  have w : U a c r/z ≤ z+(z-x)/25 :=
    (div_le_iff₀ zp).mpr (by linarith only [u,ez,
      mul_le_mul_of_nonneg_right a1 (sub_nonneg.mpr xz.le)])
  change base r + U a c r/z ≤ _
  linarith only [w,b,xz]

lemma scalar {M : ℝ} (m : Minimum a c M) : Scalar a c (3+M) := by
  obtain ⟨_,_,_,h⟩ := m
  apply reduceScalar L.ap.le
  intro t x v tp tu xp ex vp
  have p : 0 < U a c t := lt_of_lt_of_le (by linarith [L.ap]) (L.lowerU tp tu)
  by_cases l : t^2 ≤ 1/2
  · have b : 1 ≤ base t := by
      unfold base
      linarith [(le_div_iff₀ tp).mpr (show 4*t ≤ 3 by nlinarith)]
    linarith only [h (7/25) ⟨by norm_num, by norm_num⟩,L.trial,b,
      le_max_left 0 (v-x),div_pos p vp]
  rcases le_or_gt (U a c t) (x^2) with e|e
  · have x0 : 0 < x := by nlinarith
    have w := h x ⟨x0,by linarith⟩
    rw [F, show 1-x^2 = t^2 by linarith,sqrt_sq tp.le] at w
    apply le_trans w
    rcases le_total v x with g|g
    · rw [max_eq_left (sub_nonpos.mpr g), add_zero]
      exact add_le_add_right (div_le_div_of_nonneg_left p.le vp g) _
    · rw [max_eq_right (sub_nonneg.mpr g)]
      field_simp
      linarith only [mul_nonneg (sub_nonneg.mpr g)
        (show 0 ≤ v*x-U a c t by nlinarith)]
  let z := √(U a c t)
  have ez : z^2 = U a c t := sq_sqrt p.le
  have zp : 0 < z := sqrt_pos.mpr p
  have xz : x < z := by nlinarith
  have l1 := L.coarse (show 2/3 ≤ t by nlinarith) tu
  have l2 := L.fine (show 19/20 ≤ t by nlinarith) tu
  have zu : z ≤ 7/25 := by nlinarith
  have f := L.shifted xp xz zu tp (by linarith) ez
  have w : 2*z-v ≤ U a c t/v := (le_div_iff₀ vp).mpr (by nlinarith [sq_nonneg (z-v)])
  linarith only [h z ⟨zp,by nlinarith⟩,f,w,le_max_right 0 (v-x)]

end Large
end Duchi
