module

public import EntropyPrice

@[expose] public section

open Real Set
noncomputable section
namespace AllColours.Large

def g (t u : ℝ) := u/t + log ((exp (-u)+t-1)/t)

variable {t u : ℝ}

lemma g_der (ht : 4/3 ≤ t) (u : ℝ) :
    HasDerivAt (g t) (1/t-exp (-u)/(exp (-u)+t-1)) u := by
  have hp : 0 < t := by linarith
  have hq : 0 < exp (-u)+t-1 := by linarith [exp_pos (-u)]
  have h := hasDerivAt_id' u
  refine ((h.div_const t).add (((((h.neg.exp).add_const t).sub_const 1).div_const t).log
    (div_pos hq hp).ne')).congr_deriv ?_
  simp only [Pi.neg_apply]
  field_simp
  ring

lemma g_slope (ht : 4/3 ≤ t) (ht' : t ≤ 2) (hu : 0 ≤ u) :
    3/16 * (u/(1+u/2)) ≤ 1/t-exp (-u)/(exp (-u)+t-1) := by
  have hp : 0 < t := by linarith
  have hq : 0 < exp (-u)+t-1 := by linarith [exp_pos (-u)]
  have he : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hx : u/(1+u) ≤ 1-exp (-u) := by
    rw [exp_neg,div_le_iff₀ (by positivity : 0 < 1+u)]
    have := exp_pos u
    field_simp
    linarith [add_one_le_exp u]
  have hy : 3/16 ≤ (t-1)/(t*t) := by
    rw [le_div_iff₀ (by positivity : 0 < t*t)]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht')]
  have hz : u/(1+u/2) ≤ t*(1-exp (-u))/(exp (-u)+t-1) := by
    rw [div_le_div_iff₀ (by positivity) hq]
    rw [div_le_iff₀ (by positivity)] at hx
    have h1 := mul_le_mul_of_nonneg_left hx hp.le
    have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') hu) (sub_nonneg.mpr he)
    linarith only [h1,h2]
  exact (mul_le_mul hy hz (by positivity) (by positivity)).trans_eq (by field_simp; ring)

/-- A single rational minorant covers both sides of u = 1. -/
theorem g_lower (ht : 4/3 ≤ t) (ht' : t ≤ 2) (hu : 0 ≤ u) :
    9/128 * min (u^2) u ≤ g t u := by
  let F := fun x : ℝ => g t x - 3/32 * (x^2/(1+x/3))
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) u) :
      ∃ d, HasDerivAt F d x ∧ 0 ≤ d := by
    have hx' := hx.1
    have h1 : 0 < 1+x/3 := by positivity
    have H := hasDerivAt_id' x
    refine ⟨_,(g_der ht x).sub ((((H.pow 2).div ((H.div_const 3).const_add 1) h1.ne')).const_mul (3/32)),?_⟩
    norm_num
    rw [← one_div t]
    refine le_trans ?_ (g_slope ht ht' hx')
    field_simp
    nlinarith [sq_nonneg x,pow_nonneg hx' 3]
  have hm : MonotoneOn F (Icc (0:ℝ) u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (h x hx).choose_spec.1.continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun x hx => by
        obtain ⟨d,hd,hn⟩ := h x (interior_subset hx)
        rwa [hd.deriv])
  have hp : 0 < t := by linarith
  have hz : F 0 = 0 := by
    simp [F,g,show 1+t-1 = t by ring,hp.ne']
  have hb := hm (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  rw [hz] at hb
  refine le_trans ?_ (sub_nonneg.mp hb)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 1+u/3)]
  nlinarith only [min_le_left (u^2) u,mul_le_mul_of_nonneg_right (min_le_right (u^2) u) hu]

lemma g_nonneg (ht : 4/3 ≤ t) (u : ℝ) : 0 ≤ g t u := by
  have hp : 0 < t := by linarith
  have hq : 0 < exp (-u)+t-1 := by linarith [exp_pos (-u)]
  rw [← exp_le_exp,exp_zero,g,exp_add,exp_log (div_pos hq hp),← mul_div_assoc,le_div_iff₀ hp]
  have h := add_one_le_exp (u/t + -u)
  rw [exp_add] at h
  have he : u/t*t = u := div_mul_cancel₀ _ hp.ne'
  linarith only [he,h,mul_le_mul_of_nonneg_left (add_one_le_exp (u/t))
    (by linarith : 0 ≤ t-1)]

lemma g_tail (ht : 4/3 ≤ t) (ht' : t ≤ 2) (hu : 0 ≤ u) :
    u/2-log 4 ≤ g t u := by
  have hp : 0 < t := by linarith
  have h1 : u/2 ≤ u/t := div_le_div_of_nonneg_left hu hp ht'
  have h2 : (4:ℝ)⁻¹ ≤ (exp (-u)+t-1)/t := (le_div_iff₀ hp).mpr (by linarith [exp_pos (-u)])
  have h3 := log_le_log (by norm_num) h2
  rw [log_inv] at h3
  unfold g
  linarith

def tau0 (r : ℕ) (a b p : ℝ) :=
  (p/a)^r / (((b/(1-p))^r+a/b-1)/(a/b))

variable {a b p : ℝ} {r : ℕ}

theorem log_tau0 (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (ht : 4/3 ≤ a/b) (hp : p ∈ Ioo (0:ℝ) 1) (r : ℕ) :
    g (a/b) (r*(a-p)/b) ≤ -log (tau0 r a b p) := by
  have ht0 := div_pos ha hb
  have hp0 := hp.1
  have hq := sub_pos.mpr hp.2
  have h1 : r*(a-p)/b/(a/b) ≤ -log ((p/a)^r) := by
    rw [log_pow,show r*(a-p)/b/(a/b) = r*(1-p/a) by field_simp]
    linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp0 ha))
      (Nat.cast_nonneg (α := ℝ) r)]
  have h2 : exp (-(r*(a-p)/b)) ≤ (b/(1-p))^r := by
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow,
      show b/(1-p) = ((1-p)/b)⁻¹ by rw [inv_div],log_inv]
    have he : r*(a-p)/b = r*((1-p)/b-1) := by
      rw [show a = 1-b by linarith]
      field_simp
      ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hb))
      (Nat.cast_nonneg (α := ℝ) r)]
  have h3 : 0 < exp (-(r*(a-p)/b)) + a/b - 1 := by linarith [exp_pos (-(r*(a-p)/b))]
  have hh := log_le_log (div_pos h3 ht0)
    (div_le_div_of_nonneg_right (sub_le_sub (add_le_add_left h2 (a/b)) le_rfl) ht0.le)
  have hj : 0 < (b/(1-p))^r + a/b - 1 := by linarith
  rw [tau0,log_div (by positivity) (div_pos hj ht0).ne',g]
  linarith only [h1,hh]

theorem budget0 (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (ht : 4/3 ≤ a/b) (hp : p ∈ Ioo (0:ℝ) 1) (r : ℕ) :
    tau0 r a b p ∈ Ioc (0:ℝ) 1 := by
  have hq := sub_pos.mpr hp.2
  have h : 0 < tau0 r a b p := div_pos (pow_pos (div_pos hp.1 ha) _)
    (div_pos (by linarith [pow_pos (div_pos hb hq) r]) (div_pos ha hb))
  have hz := (g_nonneg ht _).trans (log_tau0 ha hb hab ht hp r)
  exact ⟨h,(log_nonpos_iff h.le).mp (by linarith only [hz])⟩

theorem sqrt_bounds (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (ht : 4/3 ≤ a/b) (ht' : a/b ≤ 2) (hp : p ∈ Ioo (0:ℝ) 1) (hle : p ≤ a)
    (r : ℕ) :
    let u := r*(a-p)/b
    √(tau0 r a b p) ≤ 2*exp (-u/4) ∧
    9/256 * min (u^2) u ≤ -log (√(tau0 r a b p)) := by
  intro u
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hle)) hb.le
  have h0 := (budget0 ha hb hab ht hp r).1
  have h1 := log_tau0 ha hb hab ht hp r
  have h2 := (g_lower ht ht' hu).trans h1
  have h3 := (g_tail ht ht' hu).trans h1
  rw [show log 4 = 2*log 2 by rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num] at h3
  rw [← log_le_log_iff (sqrt_pos.mpr h0) (by positivity),log_mul (by norm_num) (exp_pos _).ne',
    log_exp,log_sqrt h0.le]
  constructor <;> linarith only [h2,h3]

end AllColours.Large
