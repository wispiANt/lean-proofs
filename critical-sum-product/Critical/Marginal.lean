module
public import Critical.Gaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Real Set
namespace Critical
local notation "I" => Ioo (0 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
variable {q b z s D : ℝ}

theorem logistic_strict : StrictMono logistic := by
  intro x y h
  apply (div_lt_div_iff₀ (by positivity : 0 < 1+exp x) (by positivity : 0 < 1+exp y)).mpr
  linarith [exp_lt_exp.mpr h]

theorem logistic_logOdds (hb : b ∈ I) : logistic (logOdds b) = b := by
  rw [logistic,exp_logOdds hb]
  have h := sub_pos.mpr hb.2
  have p := hb.1
  field_simp
  ring

def path (q s b : ℝ) := logistic ((1-s)*logOdds b+s*logOdds q)

theorem path_between (hq : q ∈ I) (hb : b ∈ I) (hs : s ∈ J) :
    path q s b ∈ Icc (min b q) (max b q) := by
  let a := logOdds b
  let c := logOdds q
  have B : logistic a = b := logistic_logOdds hb
  have Q : logistic c = q := logistic_logOdds hq
  have h : (1-s)*a+s*c ∈ Icc (min a c) (max a c) := by
    rcases le_total a c with h|h
    · rw [min_eq_left h,max_eq_right h]; constructor <;> nlinarith [hs.1,hs.2]
    rw [min_eq_right h,max_eq_left h]; constructor <;> nlinarith [hs.1,hs.2]
  have l := logistic_strict.monotone h.1
  have u := logistic_strict.monotone h.2
  rw [logistic_strict.monotone.map_min,B,Q] at l
  rw [logistic_strict.monotone.map_max,B,Q] at u
  exact ⟨l,u⟩

theorem path_deriv (q s : ℝ) (hb : b ∈ I) :
    HasDerivAt (path q s)
      ((1-s)*(path q s b * (1-path q s b))/(b*(1-b))) b := by
  have A := hb.1
  have B := sub_pos.mpr hb.2
  have logD : HasDerivAt logOdds (1/(b*(1-b))) b := by
    have d := ((hasDerivAt_id' b).div ((hasDerivAt_id' b).const_sub 1) B.ne').log (div_pos A B).ne'
    convert d using 1 <;> try rfl
    simp only [Pi.div_apply]
    field_simp
    ring
  have e := ((logD.const_mul (1-s)).add_const (s*logOdds q)).exp
  have P := exp_pos ((1-s)*logOdds b+s*logOdds q)
  convert e.div (e.const_add 1) (by positivity) using 1 <;> try rfl
  unfold path logistic
  field_simp

private theorem var_compare {y : ℝ} (hq : q ∈ I) (hb : b ∈ I)
    (hy : y ∈ Icc (min b q) (max b q)) (hD : 0 ≤ D) (he : |b-q| ≤ D*(q*(1-q))) :
    b*(1-b) ≤ (1+D)*(y*(1-y)) := by
  have le : b*(1-b) - q*(1-q) ≤ |b-q| := by
    rcases le_total b q with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
        (show 0 ≤ 2-b-q by linarith [hq.2,hb.2])]
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_pos hb.1 hq.1).le]
  have v : min (b*(1-b)) (q*(1-q)) ≤ y*(1-y) := by
    rcases le_total b q with h|h
    · rw [min_eq_left h,max_eq_right h] at hy
      rcases le_total (b+q) 1 with g|g
      · exact (min_le_left _ _).trans (by nlinarith [hy.1,hy.2])
      exact (min_le_right _ _).trans (by nlinarith [hy.1,hy.2])
    rw [min_eq_right h,max_eq_left h] at hy
    rcases le_total (b+q) 1 with g|g
    · exact (min_le_right _ _).trans (by nlinarith [hy.1,hy.2])
    exact (min_le_left _ _).trans (by nlinarith [hy.1,hy.2])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ 1+D))
  rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ 1+D)]
  exact le_min (by nlinarith [mul_nonneg hD (mul_pos hb.1 (sub_pos.mpr hb.2)).le]) (by linarith)

theorem path_increment (hq : q ∈ I) (hb : b ∈ I) (hz : z ∈ I) (h : b < z)
    (hs : s ∈ J) (hD : 0 ≤ D) (he : ∀ y ∈ Ioo b z, |y-q| ≤ D*(q*(1-q))) :
    (1-s)*((z-b)/(1+D)) ≤ path q s z - path q s b := by
  have mem (y : ℝ) (hy : y ∈ Icc b z) : y ∈ I := ⟨hb.1.trans_le hy.1,hy.2.trans_lt hz.2⟩
  obtain ⟨y,hy,e⟩ := exists_hasDerivAt_eq_slope (path q s)
    (fun y => (1-s)*(path q s y * (1-path q s y))/(y*(1-y))) h
    (fun y hy => (path_deriv q s (mem y hy)).continuousAt.continuousWithinAt)
    (fun y hy => path_deriv q s (mem y (Ioo_subset_Icc_self hy)))
  have m := mem y (Ioo_subset_Icc_self hy)
  have H := var_compare hq m (path_between hq m hs) hD (he y hy)
  rw [← mul_div_assoc,mul_comm (1-s),mul_div_assoc, mul_comm, ← le_div_iff₀ (sub_pos.mpr h),← e]
  rw [div_le_div_iff₀ (by linarith : 0 < 1+D) (mul_pos m.1 (sub_pos.mpr m.2))]
  linarith only [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hs.2)]

theorem pooled_increment (hq : q ∈ I) (hb : b ∈ I) (hz : z ∈ I) (h : b < z)
    (hD : 0 ≤ D) (he : ∀ y ∈ Ioo b z, |y-q| ≤ D*(q*(1-q))) :
    (z-b)/(2*(1+D)) ≤ pooled z q 1 - pooled b q 1 := by
  have c (b : ℝ) : Continuous (fun s => path q s b) := by
    unfold path logistic
    apply Continuous.div <;> first | fun_prop | intro x; positivity
  have d := fun s (_ : s ∈ uIcc (0 : ℝ) 1) =>
    ((hasDerivAt_id' s).sub (((hasDerivAt_id' s).pow 2).div_const 2)).mul_const ((z-b)/(1+D))
  have C : Continuous (fun s : ℝ => (1-s)*((z-b)/(1+D))) := by fun_prop
  have e : ∫ s : ℝ in 0..1, (1-s)*((z-b)/(1+D)) = (z-b)/(2*(1+D)) := by
    have h' (s) (hs : s ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun y : ℝ => (y-y^2/2)*((z-b)/(1+D))) ((1-s)*((z-b)/(1+D))) s := by
      convert d s hs using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h' (C.intervalIntegrable 0 1)]
    field_simp
    ring
  change _ ≤ (∫ s : ℝ in 0..1, path q s z) - ∫ s : ℝ in 0..1, path q s b
  rw [← e,← intervalIntegral.integral_sub
    ((c z).intervalIntegrable 0 1) ((c b).intervalIntegrable 0 1)]
  exact intervalIntegral.integral_mono_on zero_le_one (C.intervalIntegrable 0 1)
    (((c z).sub (c b)).intervalIntegrable 0 1) (fun s hs => path_increment hq hb hz h hs hD he)

open Finset in
theorem pooled_deficit {r : ℕ} {b q : Fin r → ℝ} (j : Fin r)
    (hb : ∀ i, b i ∈ I) (hq : ∀ i, q i ∈ I) (sq : (∑ i, q i) = 1)
    {δ : ℝ} (hd : 0 < δ) (sz : ∑ i, b i + δ ≤ 1) (hz : b j+δ < 1)
    (hD : 0 ≤ D) (he : |b j-q j|+δ ≤ D*(q j*(1-q j))) :
    ∑ i, pooled (b i) (q i) 1 ≤ 1 - δ/(2*(1+D)) := by
  let z := fun i => b i + if i = j then δ else 0
  have hz' (i) : z i ∈ I := by
    by_cases h : i = j
    · subst i; simpa [z] using (show b j+δ ∈ I from ⟨add_pos (hb j).1 hd,hz⟩)
    simpa [z,h] using hb i
  have s : ∑ i, z i ≤ 1 := by simpa [z,sum_add_distrib] using sz
  have e (i) : pooled (z i) (q i) 1 = pooled (b i) (q i) 1 +
      (if i = j then pooled (b j+δ) (q j) 1 - pooled (b j) (q j) 1 else 0) := by
    by_cases h : i = j <;> simp [h,z]
  have l := pooled_sum_le hz' hq s sq.le (h := 1) ⟨zero_le_one,le_rfl⟩
  simp_rw [e,sum_add_distrib] at l
  simp at l
  have g := pooled_increment (hq j) (hb j) ⟨add_pos (hb j).1 hd,hz⟩
    (lt_add_of_pos_right _ hd) hD (by
      intro y hy
      rw [abs_le]
      constructor <;> linarith [hy.1,hy.2,le_abs_self (b j-q j),neg_le_abs (b j-q j)])
  rw [add_sub_cancel_left] at g
  linarith

end Critical
