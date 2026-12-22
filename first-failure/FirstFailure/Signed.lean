module
public import FirstFailure.Change
public import FirstFailure.Moment

@[expose] public section

/-! Signed moments at any positive root of the endpoint equation. -/
open Real MeasureTheory Set
noncomputable section
namespace FirstFailure

def signed (a w : ℝ) := (exp a-1)*upper a w - lower a w
def level (a w : ℝ) := logRatio a w + log (exp a-1)

lemma signed_eq {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    signed a w = lower a w * (exp (level a w)-1) := by
  unfold signed lower upper level logRatio K J hi
  rw [exp_add, exp_sub, exp_add, exp_log (A_pos hw), exp_log (Bnum_pos hw), exp_log (denPos ha),
    show (1-a)*w = w + -a*w by ring, exp_add, mul_add, exp_add (-a*lo w)]
  have := Bnum_pos hw
  have := denPos hw
  field_simp

lemma level_convex (a : ℝ) : StrictConvexOn ℝ (Ioi 0) (level a) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy hxy u v hu hv huv
  have h := (logRatio_convex a).2 hx hy hxy hu hv huv
  simp only [level, smul_eq_mul] at *
  linarith [congrArg (fun t => t*log (exp a-1)) huv]

lemma signed_cont (a : ℝ) : ContinuousOn (signed a) (Ioi 0) := by
  intro w hw
  have l := (loDeriv hw).continuousAt
  have r := (hiDeriv hw).continuousAt
  have d : (exp w-1)^2 ≠ 0 := pow_ne_zero _ (denPos hw).ne'
  apply ContinuousAt.continuousWithinAt
  unfold signed upper lower K J A Bnum
  fun_prop (disch := assumption)

lemma signedMass (s : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (weight s * signed a) (Ioi 0) ∧
    scale s a * (∫ w in Ioi 0, (weight s * signed a) w) = s.factorial * (exp a*F s a-1) := by
  obtain ⟨iu,eu⟩ := upperMass s ha
  obtain ⟨il,el⟩ := lowerMass s ha
  have eq : weight s * signed a =
      fun w => (exp a-1)*(weight s*upper a) w - (weight s*lower a) w := by
    funext w
    simp only [Pi.mul_apply, signed]
    ring
  rw [eq]
  refine ⟨(iu.const_mul _).sub il, ?_⟩
  rw [integral_sub (iu.const_mul _) il, integral_const_mul]
  linear_combination (exp a-1)*eu - el

lemma zStrict {h : ℕ} (hh : 0 < h) : StrictAntiOn (weight h) (Ioi 0) := by
  intro x hx y hy hxy
  exact exp_lt_exp.mpr (mul_lt_mul_of_neg_left (uIncreasing hx hy hxy) (by exact neg_neg_of_pos (by positivity)))

lemma weightCont (s : ℕ) : ContinuousOn (weight s) (Ioi 0) :=
  fun _ hw => (((uDeriv hw).const_mul (-(s : ℝ))).exp).continuousAt.continuousWithinAt

lemma signed_nonzero {a : ℝ} (ha : 0 < a) : ∃ w > 0, signed a w ≠ 0 := by
  by_contra! h
  have eq (x : ℝ) (hx : 0 < x) : level a x = 0 := by
    have e := h x hx
    rw [signed_eq ha hx] at e
    have l : 0 < lower a x := mul_pos (Jpos hx) (exp_pos _)
    exact exp_injective (( (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left l.ne'))).trans exp_zero.symm)
  have q := (secantSigns (level_convex a) (a := 1) (b := 3) (x := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (eq 1 (by norm_num)) (eq 3 (by norm_num))).2.1 (by norm_num) (by norm_num)
  linarith [eq 2 (by norm_num)]

lemma Fzero (a : ℝ) : F 0 a = exp (-a) := by simp [F, mass]

lemma vanish (s : ℕ) {a : ℝ} (ha : 0 < a) (e : F s a = F 0 a) :
    ∫ w in Ioi 0, (weight s * signed a) w = 0 := by
  have h := (signedMass s ha).2
  rw [e, Fzero, ← exp_add, add_neg_cancel, exp_zero, sub_self, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (show 0 < scale s a by unfold scale; positivity).ne'

theorem before_root {h s : ℕ} {a : ℝ} (ha : 0 < a) (hs : 0 < s) (sh : s < h)
    (e : F h a = F 0 a) : F s a < F 0 a := by
  have hh := hs.trans sh
  have hh' : (0 : ℝ) < h := by positivity
  have ws : (fun w => weight h w ^ ((s : ℝ)/h)*signed a w) = weight s * signed a := by
    funext w
    simp only [weight, Pi.mul_apply, ← exp_mul]
    congr 2
    field_simp
  have w0 : weight 0 * signed a = signed a := by ext; simp [weight]
  have ig := (signedMass 0 ha).1
  have mg := vanish 0 ha rfl
  rw [w0] at ig mg
  have iz := (signedMass h ha).1
  have mz := vanish h ha e
  obtain ⟨w,hw,gw⟩ := signed_nonzero ha
  obtain ⟨x,y,hx,hxy,gx,gy⟩ :=
    twoRoots (signed_cont a) (weightCont h) (zStrict hh) ig iz mg mz hw gw
  have hy := hx.trans hxy
  have lp (t : ℝ) (ht : 0 < t) : 0 < lower a t := mul_pos (Jpos ht) (exp_pos _)
  have root (t : ℝ) (ht : 0 < t) (et : signed a t = 0) : level a t = 0 := by
    rw [signed_eq ha ht] at et
    exact exp_injective ((sub_eq_zero.mp ((mul_eq_zero.mp et).resolve_left (lp t ht).ne')).trans exp_zero.symm)
  have signs (t : ℝ) (ht : 0 < t) := secantSigns (level_convex a) hx hy ht hxy
    (root x hx gx) (root y hy gy)
  have pos (t : ℝ) (ht : 0 < t) (q : 0 < level a t) : 0 < signed a t := by
    rw [signed_eq ha ht]
    exact mul_pos (lp t ht) (denPos q)
  have neg (t : ℝ) (l : x < t) (r : t < y) : signed a t < 0 := by
    have ht := hx.trans l
    rw [signed_eq ha ht]
    exact mul_neg_of_pos_of_neg (lp t ht) (sub_neg.mpr (exp_lt_one_iff.mpr ((signs t ht).2.1 l r)))
  have q := momentComparison (p := (s : ℝ)/h) (by positivity)
    ((div_lt_one hh').mpr (by exact_mod_cast sh)) hx hxy
    (fun t ht l => pos t ht ((signs t ht).1 l)) neg
    (fun t r => pos t (hy.trans r) ((signs t (hy.trans r)).2.2 r))
    (signed_cont a) (weightCont h) (fun t _ => exp_pos _) (zStrict hh) ig iz
    (by rw [ws]; exact (signedMass s ha).1) mg mz
  change (∫ w in Ioi 0, (fun t => weight h t ^ ((s : ℝ)/h)*signed a t) w) < 0 at q
  rw [ws] at q
  have b := mul_neg_of_pos_of_neg (show 0 < scale s a by unfold scale; positivity) q
  rw [(signedMass s ha).2] at b
  have k := neg_of_mul_neg_right b (show (0 : ℝ) ≤ s.factorial by positivity)
  rw [Fzero, exp_neg, ← one_div, lt_div_iff₀ (exp_pos _)]
  linarith

end FirstFailure
