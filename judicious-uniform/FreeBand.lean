module

public import FreePrice

@[expose] public section

/-! Soundness of the free-price search of the free-price bound.

`Partition.ceiling` converts two accepted subdivision trees to a
ceiling for any rank n+1 up to the chosen upper rank m+1. Coordinates
are unscaled, so the initial domain is [0,1] × [0,1/a] for odds in
[a,b]. Each tree may use different cuts. Leaf tests with rational
cuts and witnesses need only ordered field operations, using
`sec_closed` and `curve_closed` to avoid expanding geometric sums.
No particular tree or finite rank coverage is assumed or inferred.
-/
noncomputable section
namespace TwoColours.Reduced
variable {n m : ℕ} {ρ s t l r g f L R : ℝ}

lemma freePrice_affine (m : ℕ) (ρ s t : ℝ) :
    let J := quotient (m+1) ρ s t
    let h := quotient m 1 t s
    let W := s+t*J
    let N := (max 0 (Real.sqrt (1-ρ*t) - Real.sqrt ((J+ρ*s)*h)))^2
    let A := W*(1/(1-s)-h*(1/(1+t)))
    let B := W*(1/s+h/t)
    ∀ u, freePrice m ρ s t u = N/(A+B*u) := by
  intro J h W N A B u
  change N/(W*gap h s t u) = _
  unfold A B gap
  congr 1
  ring

theorem FreeBound.interpolate (hL : FreeBound m ρ l L) (hR : FreeBound m ρ r R)
    (hm : 0 < m) (hρ : 0 < ρ) (hl : 0 ≤ l) (hlg : l ≤ g) (hgr : g ≤ r)
    (hlr : l < r) (h1 : 0 < L) (h2 : 0 < R) :
    FreeBound m ρ g ((r-l)/((r-g)/L+(g-l)/R)) := by
  intro s t hs hs' ht hu
  have he := freePrice_affine m ρ s t
  have hleft := hL s t hs hs' ht hu
  have hright := hR s t hs hs' ht hu
  rw [he l] at hleft
  rw [he r] at hright
  rw [he g]
  apply harmonic hlg hgr hlr h1 h2 _ _ hleft hright
  all_goals
    have ho : 1*s < 1 := by simpa using hs'
    have hh := quotient_pos hm zero_lt_one ht hs ho
    have hh' := quotient_one hm ht hs ho zero_lt_one
    have hj := quotient_pos (Nat.succ_pos m) hρ hs ht hu
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (by positivity) (by simpa [gap] using gap_pos hh hh' hs hs' ht le_rfl))
      (by positivity)
  · have hr := hl.trans hlr.le
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by positivity) (by simpa [gap] using gap_pos hh hh' hs hs' ht le_rfl))
      (by positivity)

theorem band_ceiling {a b : ℝ}
    (left : ∀ x ∈ Set.Icc a b, FreeBound m x l L)
    (right : ∀ x ∈ Set.Icc a b, FreeBound m x r R)
    (hn : 0 < n) (hnum : n ≤ m) (hρ : 0 < ρ) (hband : ρ ∈ Set.Icc a b)
    (hl : 0 ≤ l) (hlg : l ≤ g) (hgr : g ≤ r) (hlr : l < r)
    (h1 : 0 < L) (h2 : 0 < R) (hgf : g ≤ f) :
    Ceiling n ρ f ((r-l)/((r-g)/L+(g-l)/R)) :=
  ((left ρ hband).interpolate (right ρ hband) (hn.trans_le hnum)
    hρ hl hlg hgr hlr h1 h2).ceiling hn hnum hρ (hl.trans hlg) hgf


/-- A rectangle test with the two endpoints of h. No strict positivity
is needed for the relaxed denominator because the true denominator is
positive and only multiplied inequalities are used. -/
theorem rectangle {u Q W A C h₁ h₂ K : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : ρ*t < 1) (hf : 0 ≤ f)
    (hn : 0 ≤ K) (hw : 0 ≤ W) (hl : 0 ≤ h₁)
    (hu : 1-ρ*t ≤ u) (hq : Q ≤ quotient (m+1) ρ s t + ρ*s)
    (hW : W ≤ s+t*quotient (m+1) ρ s t)
    (ha : A ≤ 1/(1-s)+f/s) (hc : 1/(1+t)-f/t ≤ C)
    (h1 : h₁ ≤ quotient m 1 t s) (h2 : quotient m 1 t s ≤ h₂)
    (left : (max 0 (Real.sqrt u - Real.sqrt (Q*h₁)))^2 ≤ K*W*(A-h₁*C))
    (right : (max 0 (Real.sqrt u - Real.sqrt (Q*h₂)))^2 ≤ K*W*(A-h₂*C)) :
    freePrice m ρ s t f ≤ K := by
  let h := quotient m 1 t s
  let J := quotient (m+1) ρ s t
  have ho : 1*s < 1 := by simpa using hs'
  have hh : 0 < h := quotient_pos hm zero_lt_one ht hs ho
  have hj : 0 < J := quotient_pos (Nat.succ_pos m) hρ hs ht ht'
  have hd := gap_pos hh (quotient_one hm ht hs ho zero_lt_one) hs hs' ht hf
  have test (z : ℝ) (hz : 0 ≤ z)
      (hE : (max 0 (Real.sqrt u - Real.sqrt (Q*z)))^2 ≤ K*W*(A-z*C)) :
      (max 0 (Real.sqrt u - Real.sqrt Q * Real.sqrt z))^2 ≤ K*W*(A-C*(Real.sqrt z)^2) := by
    rwa [← Real.sqrt_mul' Q hz,Real.sq_sqrt hz,mul_comm C z]
  have hb := endpoints (Real.sqrt_nonneg Q) (mul_nonneg hn hw) (Real.sqrt_nonneg h₁)
    (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (test _ hl left)
    (test _ (hh.le.trans h2) right)
  change (max 0 (Real.sqrt u - Real.sqrt Q * Real.sqrt h))^2 ≤ K*W*(A-C*(Real.sqrt h)^2) at hb
  rw [← Real.sqrt_mul' Q hh.le,Real.sq_sqrt hh.le,mul_comm C h] at hb
  change (max 0 (Real.sqrt (1-ρ*t) - Real.sqrt ((J+ρ*s)*h)))^2 /
    ((s+t*J)*gap h s t f) ≤ K
  rw [div_le_iff₀ (mul_pos (by positivity) hd),← mul_assoc]
  have h3 := sub_le_sub (Real.sqrt_le_sqrt hu)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hq hh.le))
  refine ((pow_le_pow_left₀ (le_max_left 0 _) (max_le_max le_rfl h3) 2).trans hb).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub ha (mul_le_mul_of_nonneg_left hc hh.le)) (mul_nonneg hn hw)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hn) hd.le)


open Finset

/-- Secants in displacement coordinates, including the value at zero.
Arguments are clipped at the endpoint where the base becomes zero. -/
def sec (n : ℕ) (v : ℝ) := ∑ i ∈ range n, (max 0 v)^i

lemma sec_pos (hn : 0 < n) (v : ℝ) : 0 < sec n v := by
  have h := single_le_sum (f := fun i => (max 0 v)^i)
    (fun i _ => pow_nonneg (le_max_left _ _) i) (mem_range.mpr hn)
  exact lt_of_lt_of_le (by simp) h

lemma sec_mono (n : ℕ) : Monotone (sec n) := fun _ _ h =>
  sum_le_sum fun i _ => pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl h) i

lemma sec_mul {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    sec n v * (v-1) = v^n-1 := by rw [sec,max_eq_right hv,geom_sum_mul]

def rel (n : ℕ) (ρ s t : ℝ) := sec n (1-ρ*t) / sec n (1+ρ*s)

lemma rel_eq (hρ : 0 < ρ) (hs : 0 < s) (ht : 0 < t) (hu : ρ*t ≤ 1) (n : ℕ) :
    quotient n ρ s t = rel n ρ s t := by
  have h₁ := sec_mul (sub_nonneg.mpr hu) n
  have h₂ := sec_mul (show 0 ≤ 1+ρ*s by positivity) n
  rw [quotient,show 1-(1-ρ*t)^n = sec n (1-ρ*t)*(ρ*t) by linarith only [h₁],
    show (1+ρ*s)^n-1 = sec n (1+ρ*s)*(ρ*s) by linarith only [h₂]]
  unfold rel
  rw [mul_div_mul_comm, mul_div_mul_left _ _ hρ.ne',mul_assoc,
    div_mul_div_cancel₀ hs.ne',div_self ht.ne',mul_one]

lemma rel_anti {ρ' s' t' : ℝ} (hn : 0 < n) (hr : 0 ≤ ρ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hρ' : ρ ≤ ρ') (hs' : s ≤ s') (ht' : t ≤ t') :
    rel n ρ' s' t' ≤ rel n ρ s t := by
  have h1 := sec_mono n (sub_le_sub_left
    (mul_le_mul hρ' ht' ht (hr.trans hρ')) 1)
  have h2 := sec_mono n (add_le_add (le_refl 1)
    (mul_le_mul hρ' hs' hs (hr.trans hρ')))
  exact (div_le_div_of_nonneg_right h1 (sec_pos hn _).le).trans
    (div_le_div_of_nonneg_left (sec_pos hn _).le (sec_pos hn _) h2)

lemma inv_sec {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    sec n y / y^n ≤ sec n x / x^n := by
  have hy := hx.trans_le hxy
  induction n with
  | zero => simp [sec]
  | succ n ih =>
    have eq (v : ℝ) (hv : 0 < v) :
        sec (n+1) v / v^(n+1) = (sec n v / v^n + 1)/v := by
      rw [sec,sum_range_succ,max_eq_right hv.le,sec,max_eq_right hv.le,pow_succ]
      field_simp
    rw [eq x hx,eq y hy]
    refine (div_le_div_of_nonneg_right (add_le_add ih (le_refl 1)) hy.le).trans ?_
    exact div_le_div_of_nonneg_left (add_nonneg
      (div_nonneg (sum_nonneg fun _ _ => pow_nonneg (le_max_left _ _) _) (by positivity))
      zero_le_one) hx hxy

lemma width_s {a : ℝ} (hn : 0 < n) (hr : 0 < ρ) (hta : 0 ≤ a) (ha : a ≤ s)
    (ht : 0 ≤ t) (hu : ρ*t ≤ 1) :
    a+t*rel n ρ a t ≤ s+t*rel n ρ s t := by
  let u := 1-ρ*t
  have h0 : 0 ≤ u := sub_nonneg.mpr hu
  have ht' := sec_pos hn u
  have hex (z : ℝ) (hz : 0 ≤ z) :
      z+t*rel n ρ z t = u^n*z + (t*sec n u)*((1+ρ*z)^n/sec n (1+ρ*z)) := by
    have hw := sec_pos hn (1+ρ*z)
    have h1 : u^n = 1-sec n u*(ρ*t) := by
      have h := sec_mul h0 n
      unfold u at *
      linarith only [h]
    have h2 : (1+ρ*z)^n = 1+sec n (1+ρ*z)*(ρ*z) := by
      linarith only [sec_mul (show 0 ≤ 1+ρ*z by positivity) n]
    rw [h1,h2]
    change z+t*(sec n u/sec n (1+ρ*z)) = _
    generalize sec n (1+ρ*z) = b at hw ⊢
    field_simp
    ring
  rw [hex a hta,hex s (hta.trans ha)]
  refine add_le_add (mul_le_mul_of_nonneg_left ha (pow_nonneg h0 n))
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg ht ht'.le))
  have hw : 0 < 1+ρ*a := by positivity
  have hw' := add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left ha hr.le)
  have h := inv_sec hw hw' n
  rw [div_le_div_iff₀ (pow_pos (hw.trans_le hw') _) (pow_pos hw _)] at h
  rw [div_le_div_iff₀ (sec_pos hn _) (sec_pos hn _),mul_comm,mul_comm ((1+ρ*s)^n)]
  exact h


lemma width_t {b : ℝ} (hn : 0 < n) (hr : 0 < ρ) (hb : b ≤ t)
    (hu : ρ*t ≤ 1) :
    b*rel n ρ s b ≤ t*rel n ρ s t := by
  have he (v : ℝ) (hv : v ≤ t) :
      ρ*(v*sec n (1-ρ*v)) = 1-(1-ρ*v)^n := by
    have h1 := sec_mul (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hv hr.le).trans hu)) n
    linarith only [h1]
  unfold rel
  rw [← mul_div_assoc,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sec_pos hn _).le
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [he b hb, he t le_rfl]
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hu)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hb hr.le) _) _) _

lemma width {a b ρ' : ℝ} (hn : 0 < n) (hr : 0 < ρ) (hr' : ρ ≤ ρ')
    (ha : 0 ≤ a) (hs : a ≤ s) (hb : 0 ≤ b) (ht : b ≤ t) (hu : ρ*t ≤ 1) (hu' : ρ'*b ≤ 1) :
    a+b*rel n ρ' a b ≤ s+t*rel n ρ s t := by
  refine (width_s hn (hr.trans_le hr') ha hs hb hu').trans ?_
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (rel_anti hn hr.le (ha.trans hs) hb hr' le_rfl le_rfl) hb).trans
    (width_t hn hr ht hu))

/-- Minimum denominator and maximum second pole over all displacements. -/
lemma a_min (hs : 0 < s) (hs' : s < 1) (hf : 0 ≤ f) :
    (1+Real.sqrt f)^2 ≤ 1/(1-s)+f/s := by
  have h := sq_nonneg (s - (1-s)*Real.sqrt f)
  have hd := sub_pos.mpr hs'
  field_simp
  linarith only [h,Real.sq_sqrt hf,congrArg (fun x => s*x) (Real.sq_sqrt hf),
    congrArg (fun x => s^2*x) (Real.sq_sqrt hf)]

lemma c_max (ht : 0 < t) (hf : 0 ≤ f) : 1/(1+t)-f/t ≤ (1-Real.sqrt f)^2 := by
  have h := sq_nonneg (t - (1+t)*Real.sqrt f)
  field_simp
  linarith only [h,Real.sq_sqrt hf,congrArg (fun x => t*x) (Real.sq_sqrt hf),
    congrArg (fun x => t^2*x) (Real.sq_sqrt hf)]


structure Box where
  sl : ℝ
  sr : ℝ
  tl : ℝ
  tr : ℝ

namespace Box
variable {B : Box} {K : ℝ}

def Contains (B : Box) (s t : ℝ) : Prop :=
  B.sl ≤ s ∧ s ≤ B.sr ∧ B.tl ≤ t ∧ t ≤ B.tr

def Valid (B : Box) (m : ℕ) (l r f K : ℝ) : Prop :=
  ∀ ρ ∈ Set.Icc l r, ∀ s t : ℝ, B.Contains s t → 0 < s → s < 1 → 0 < t → ρ*t < 1 →
    freePrice m ρ s t f ≤ K

def A (B : Box) (f : ℝ) :=
  max (1/(1-B.sl)+f/B.sr) ((1+Real.sqrt f)^2)

def C (B : Box) (f : ℝ) :=
  min (1/(1+B.tl)-f/B.tr) ((1-Real.sqrt f)^2)

def check (B : Box) (m : ℕ) (l r f K h : ℝ) :=
  let b := min B.tl (1/r)
  let W := B.sl+b*rel (m+1) r B.sl b
  let Q := rel (m+1) r B.sr B.tr + l*B.sl
  (max 0 (Real.sqrt (1-l*B.tl) - Real.sqrt (Q*h)))^2 ≤ K*W*(B.A f-h*B.C f)

/-- Two endpoint inequalities suffice on a whole closed rectangle,
even if it straddles the boundary of the admissible displacements. -/
theorem valid (hm : 0 < m) (hl : 0 < l) (hf : 0 ≤ f) (hk : 0 ≤ K)
    (hs0 : 0 ≤ B.sl) (ht0 : 0 ≤ B.tl)
    (left : B.check m l r f K (rel m 1 B.tr B.sr))
    (right : B.check m l r f K (rel m 1 B.tl B.sl)) :
    B.Valid m l r f K := by
  intro ρ hρ s t hst hs hs' ht hu
  obtain ⟨ha,hb,hc,hd⟩ := hst
  have hr := hl.trans_le hρ.1
  have hr' := hr.trans_le hρ.2
  have hn := Nat.succ_pos m
  have hp (k : ℕ) (h : 0 < k) (u a b : ℝ) : 0 < rel k u a b :=
    div_pos (sec_pos h _) (sec_pos h _)
  let b := min B.tl (1/r)
  have h0 : 0 ≤ b := le_min ht0 (by positivity)
  have h1 : r*b ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hr').mp (min_le_right _ _)
  have h2 : 0 ≤ B.sl+b*rel (m+1) r B.sl b :=
    add_nonneg hs0 (mul_nonneg h0 (hp _ hn _ _ _).le)
  refine rectangle hm hr hs hs' ht hu hf hk h2 (hp m hm _ _ _).le ?_ ?_ ?_ ?_ ?_ ?_ ?_ left right
  · exact sub_le_sub_left (mul_le_mul hρ.1 hc ht0 hr.le) _
  · rw [rel_eq hr hs ht hu.le]
    exact add_le_add (rel_anti hn hr.le hs.le ht.le hρ.2 hb hd)
      (mul_le_mul hρ.1 ha hs0 hr.le)
  · rw [rel_eq hr hs ht hu.le]
    exact width hn hr hρ.2 hs0 ha h0 ((min_le_left _ _).trans hc) hu.le h1
  · exact max_le (add_le_add
      (div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hs') (sub_le_sub_left ha _))
      (div_le_div_of_nonneg_left hf hs hb)) (a_min hs hs' hf)
  · exact le_min (sub_le_sub
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (add_le_add le_rfl hc))
      (div_le_div_of_nonneg_left hf ht hd)) (c_max ht hf)
  · rw [rel_eq zero_lt_one ht hs (by simpa using hs'.le)]
    exact rel_anti hm zero_le_one ht.le hs.le le_rfl hd hb
  · rw [rel_eq zero_lt_one ht hs (by simpa using hs'.le)]
    exact rel_anti hm zero_le_one ht0 hs0 le_rfl hc ha

/-- Positive-slack origin box. -/
theorem positive_origin (hm : 0 < m) (hl : 0 < l) (hf : 0 < f)
    {d : ℝ} (hd : d ≤ 1)
    (hd' : d ≤ rel (m+1) r B.sr B.tr * rel m 1 B.tr B.sr)
    (hk : (1-Real.sqrt d)^2 / f ≤ K) : B.Valid m l r f K := by
  intro ρ hρ s t hst hs hs' ht hu
  have hr := hl.trans_le hρ.1
  have hh := quotient_pos hm zero_lt_one ht hs (show 1*s < 1 by simpa)
  have hj := quotient_pos (Nat.succ_pos m) hr hs ht hu
  refine le_trans ?_ hk
  refine origin (u := 1-ρ*t) (Q := quotient (m+1) ρ s t + ρ*s) (h := quotient m 1 t s)
    (W := s+t*quotient (m+1) ρ s t) (A := 1/(1-s)+f/s) (C := 1/(1+t)-f/t)
    (sub_le_self _ (by positivity)) ?_ hd hs (le_add_of_nonneg_right (by positivity)) hf ?_
  · rw [rel_eq hr hs ht hu.le,rel_eq zero_lt_one ht hs (by simpa using hs'.le)]
    refine hd'.trans (mul_le_mul ?_ ?_ (div_pos (sec_pos hm _) (sec_pos hm _)).le ?_)
    · exact (rel_anti (Nat.succ_pos m) hr.le hs.le ht.le hρ.2 hst.2.1 hst.2.2.2).trans
        (le_add_of_nonneg_right (by positivity))
    · exact rel_anti hm zero_le_one ht.le hs.le le_rfl hst.2.2.2 hst.2.1
    · rw [← rel_eq hr hs ht hu.le]
      positivity
  · have h := gap_pos hh (quotient_one hm ht hs (by simpa using hs') zero_lt_one)
      hs hs' ht (le_refl (0:ℝ))
    simp only [gap,zero_div,add_zero,sub_zero] at h
    linarith only [h,mul_nonneg hh.le (div_pos hf ht).le]


end Box

/-- First and second secants with zero displacement interpreted by
continuity, calculated by finite geometric sums. -/
def slope (n : ℕ) (v : ℝ) := sec n (1+v)/n
def curve (n : ℕ) (v : ℝ) := (∑ i ∈ range n, sec i (1+v))/n

lemma slope_pos (hn : 0 < n) (v : ℝ) : 0 < slope n v :=
  div_pos (sec_pos hn _) (by positivity)

lemma slope_mono (n : ℕ) : Monotone (slope n) := fun _ _ h =>
  div_le_div_of_nonneg_right (sec_mono n (add_le_add le_rfl h)) (by positivity)

lemma curve_nn (n : ℕ) (v : ℝ) : 0 ≤ curve n v :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    pow_nonneg (le_max_left _ _) _) (by positivity)

lemma curve_mono (n : ℕ) : Monotone (curve n) := fun _ _ h =>
  div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => sec_mono i (add_le_add le_rfl h)) (by positivity)

lemma slope_eq (hn : 0 < n) {v : ℝ} (hv : 0 ≤ 1+v) :
    slope n v = 1+v*curve n v := by
  have h (i : ℕ) : v*sec i (1+v) = (1+v)^i-1 := by
    simpa [mul_comm] using sec_mul hv i
  have he := sum_congr (s₁ := range n) rfl (fun i _ => h i)
  rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at he
  have hn' : (0:ℝ) < n := by positivity
  unfold slope curve
  rw [sec,max_eq_right hv]
  field_simp
  linarith only [he]

lemma slope_zero (hn : 0 < n) : slope n 0 = 1 := by simp [slope_eq hn (v := 0) (by norm_num)]

lemma slope_rel (hn : 0 < n) (ρ s t : ℝ) :
    rel n ρ s t = slope n (-(ρ*t))/slope n (ρ*s) := by
  have hn' : (0:ℝ) < n := by positivity
  rw [slope,slope,← sub_eq_add_neg,div_div_div_cancel_right₀ hn'.ne']
  rfl

lemma cauchy {a b J D S k : ℝ} (hs : 0 < s) (ht : 0 < t) (hj : 0 < J)
    (hd : D^2 ≤ k*(J*b)) (he : S^2 ≤ k*a) :
    (t*D+s*S)^2 ≤ k*((s+t*J)*(s*a+t*b)) := by
  apply (mul_le_mul_iff_right₀ hj).mp
  linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ t*(s+t*J) by positivity),
    mul_le_mul_of_nonneg_left he (show 0 ≤ s*J*(s+t*J) by positivity),
    mul_nonneg (mul_pos hs ht).le (sq_nonneg (D-J*S))]

lemma rationalize {W X a b J D S k u v u₀ v₀ : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hj : 0 < J) (hk : 0 ≤ k)
    (hw : s+t*J ≤ W) (hx : s*a+t*b ≤ X) (hx' : 0 < X)
    (hu : 0 ≤ u₀) (hv : 0 < v₀) (hu' : u₀ ≤ u) (hv' : v₀ ≤ v)
    (hd : D^2 ≤ k*(Real.sqrt u₀ + Real.sqrt v₀)^2*(J*b))
    (he : S^2 ≤ k*(Real.sqrt u₀ + Real.sqrt v₀)^2*a)
    (h : u-v ≤ t*D+s*S) :
    (max 0 (Real.sqrt u - Real.sqrt v))^2 / (W*X) ≤ k := by
  have hw' : 0 < W := lt_of_lt_of_le (by positivity) hw
  rw [div_le_iff₀ (mul_pos hw' hx')]
  rcases le_total (Real.sqrt u) (Real.sqrt v) with h1|h1
  · rw [max_eq_left (sub_nonpos.mpr h1),zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [max_eq_right (sub_nonneg.mpr h1)]
  have h2 : (Real.sqrt u - Real.sqrt v)*(Real.sqrt u₀+Real.sqrt v₀) ≤ t*D+s*S := by
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (Real.sqrt_le_sqrt hu') (Real.sqrt_le_sqrt hv')) (sub_nonneg.mpr h1)).trans ?_
    linarith only [Real.sq_sqrt (hu.trans hu'),Real.sq_sqrt (hv.le.trans hv'),h]
  have h3 := (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr h1) (by positivity)) h2 2).trans
    (cauchy hs ht hj hd he)
  have h4 := (mul_le_mul_of_nonneg_left hx (show 0 ≤ s+t*J by positivity)).trans
    (mul_le_mul_of_nonneg_right hw hx'.le)
  apply (mul_le_mul_iff_left₀ (show 0 < (Real.sqrt u₀+Real.sqrt v₀)^2 by positivity)).mp
  linarith only [h3,mul_le_mul_of_nonneg_left h4
    (show 0 ≤ k*(Real.sqrt u₀+Real.sqrt v₀)^2 by positivity)]

lemma linearize (hm : 0 < m) (hr : 0 < ρ) (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (hu : ρ*t < 1) :
    let h := quotient m 1 t s
    let J := quotient (m+1) ρ s t
    slope m t * (1-ρ*t-(J+ρ*s)*h) =
      t*(curve m t + ρ*curve (m+1) (-(ρ*t)) - ρ*slope m t) +
      s*(J*(curve m (-s) + ρ*curve (m+1) (ρ*s)) - ρ*slope m (-s)) ∧
    gap h s t 0 = s*(1/(1-s)+curve m (-s))+t*(h*(1/(1+t)+curve m t)) := by
  intro h J
  have hn := Nat.succ_pos m
  have hh : h * slope m t = slope m (-s) := by
    unfold h
    rw [rel_eq zero_lt_one ht hs (by simpa using hs'.le),slope_rel hm,one_mul,one_mul,
      div_mul_cancel₀ _ (slope_pos hm _).ne']
  have hj : J * slope (m+1) (ρ*s) = slope (m+1) (-(ρ*t)) := by
    unfold J
    rw [rel_eq hr hs ht hu.le,slope_rel hn,div_mul_cancel₀ _ (slope_pos hn _).ne']
  have hb := slope_eq hm (v := -s) (by linarith)
  have hd := slope_eq hm (v := t) (by positivity)
  constructor
  · have hL := slope_eq hn (v := -(ρ*t)) (by linarith)
    have hN := slope_eq hn (v := ρ*s) (by positivity)
    linarith only [hd, congrArg ((J+ρ*s)*·) hh, congrArg (J*·) hb, congrArg (J*·) hN, hj, hL]
  · have ha := div_mul_cancel₀ (1:ℝ) (sub_pos.mpr hs').ne'
    have hc := div_mul_cancel₀ (1:ℝ) (show 1+t ≠ 0 by positivity)
    simp only [gap,zero_div,sub_zero,add_zero]
    linarith only [ha, congrArg (h*·) hc, hh, congrArg (h*·) hd, hb]

/-- Zero slack. No division by a displacement is required in either
endpoint test, even when both lower endpoints are zero. -/
theorem Box.zero_origin {B : Box} {K : ℝ} (hm : 0 < m) (hl : 0 < l)
    (hk : 0 ≤ K) (hu₀ : r*B.tr ≤ 1) :
    let h₀ := rel m 1 B.tr B.sr
    let J₀ := rel (m+1) r B.sr B.tr
    let z := (Real.sqrt (1-r*B.tr)+Real.sqrt (J₀*h₀))^2
    let a := 1+curve m (-B.sr)
    let b := h₀*(1/(1+B.tr)+curve m 0)
    let D := max 0 (curve m B.tr + r*curve (m+1) 0 - l)
    let S := max 0 (curve m 0 + r*curve (m+1) (r*B.sr) - l*slope m (-B.sr))
    D^2 ≤ K*z*(J₀*b) → S^2 ≤ K*z*a → B.Valid m l r 0 K := by
  intro h₀ J₀ z a b D S hd he ρ hρ s t hst hs hs' ht hu
  have hn := Nat.succ_pos m
  have hr := hl.trans_le hρ.1
  have hr' := hr.trans_le hρ.2
  have hst' := hst.2.1
  have htt := hst.2.2.2
  have htr := ht.trans_le htt
  have h1 : 1*s < 1 := by simpa
  let h := quotient m 1 t s
  let J := quotient (m+1) ρ s t
  have hh₀ : 0 < h₀ := div_pos (sec_pos hm _) (sec_pos hm _)
  have hj₀ : 0 < J₀ := div_pos (sec_pos hn _) (sec_pos hn _)
  have hh : 0 < h := quotient_pos hm zero_lt_one ht hs h1
  have hj : 0 < J := quotient_pos hn hr hs ht hu
  have hh' : h ≤ 1 := quotient_one hm ht hs h1 zero_lt_one
  have hj' : J ≤ 1 := quotient_one hn hs ht hu hr
  have hx : h₀ ≤ h := by
    unfold h
    rw [rel_eq zero_lt_one ht hs h1.le]
    exact rel_anti hm zero_le_one ht.le hs.le le_rfl htt hst'
  have hy : J₀ ≤ J := by
    unfold J
    rw [rel_eq hr hs ht hu.le]
    exact rel_anti hn hr.le hs.le ht.le hρ.2 hst' htt
  obtain ⟨H,G⟩ := linearize hm hr hs hs' ht hu
  refine rationalize (a := a) (b := b) hs ht hj₀ hk ?_ ?_
    (gap_pos hh hh' hs hs' ht le_rfl) (sub_nonneg.mpr hu₀)
    (mul_pos hj₀ hh₀) ?_ ?_ hd he ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hy ht.le)
  · rw [G]
    refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_
      (curve_mono m (neg_le_neg hst'))) hs.le) (mul_le_mul_of_nonneg_left
      (mul_le_mul hx (add_le_add ?_ (curve_mono m ht.le))
        (add_nonneg (by positivity) (curve_nn m 0)) hh.le) ht.le)
    · exact (one_le_div (sub_pos.mpr hs')).mpr (sub_le_self _ hs.le)
    · exact div_le_div_of_nonneg_left zero_le_one (by positivity) (add_le_add le_rfl htt)
  · exact sub_le_sub_left (mul_le_mul hρ.2 htt ht.le hr'.le) _
  · exact mul_le_mul (hy.trans (le_add_of_nonneg_right (by positivity))) hx hh₀.le
      (add_nonneg hj.le (by positivity))
  · have hd1 : 1 ≤ slope m t := (slope_zero hm).symm.le.trans (slope_mono m ht.le)
    have hD : curve m t + ρ*curve (m+1) (-(ρ*t)) - ρ*slope m t ≤ D := by
      refine le_max_of_le_right (sub_le_sub (add_le_add (curve_mono m htt)
        (mul_le_mul hρ.2 (curve_mono _ (neg_nonpos.mpr (mul_pos hr ht).le))
          (curve_nn _ _) hr'.le)) ?_)
      exact hρ.1.trans (le_mul_of_one_le_right hr.le hd1)
    have hS : J*(curve m (-s) + ρ*curve (m+1) (ρ*s)) - ρ*slope m (-s) ≤ S := by
      refine le_max_of_le_right (sub_le_sub
        ((mul_le_of_le_one_left (add_nonneg (curve_nn m _)
          (mul_nonneg hr.le (curve_nn _ _))) hj').trans ?_)
        (mul_le_mul hρ.1 (slope_mono m (neg_le_neg hst')) (slope_pos hm _).le hr.le))
      exact add_le_add (curve_mono m (neg_nonpos.mpr hs.le))
        (mul_le_mul hρ.2 (curve_mono _ (mul_le_mul hρ.2 hst' hs.le hr'.le))
          (curve_nn _ _) hr'.le)
    apply (mul_le_mul_iff_right₀ (slope_pos hm t)).mp
    rw [H]
    exact (add_le_add (mul_le_mul_of_nonneg_left hD ht.le)
      (mul_le_mul_of_nonneg_left hS hs.le)).trans (le_mul_of_one_le_left
        (add_nonneg (mul_nonneg ht.le (le_max_left _ _))
          (mul_nonneg hs.le (le_max_left _ _))) hd1)

/-- Eliminate the two remaining roots at an ordinary leaf. -/
def squareTest (u v c : ℝ) : Prop :=
  0 ≤ v ∧ 0 ≤ c ∧ (u ≤ v+c ∨ (u-v-c)^2 ≤ 4*v*c)

lemma squareTest.sound {u v c : ℝ} (h : squareTest u v c) :
    (max 0 (Real.sqrt u - Real.sqrt v))^2 ≤ c := by
  obtain ⟨hv,hc,H⟩ := h
  have h' : u-v-c ≤ 2*Real.sqrt v*Real.sqrt c := by
    rcases H with H|H
    · exact (show u-v-c ≤ 0 by linarith).trans (by positivity)
    · have h2 : (2*Real.sqrt v*Real.sqrt c)^2 = 4*v*c := by
        rw [mul_pow,mul_pow,Real.sq_sqrt hv,Real.sq_sqrt hc]
        ring
      exact le_of_sq_le_sq (H.trans_eq h2.symm) (by positivity)
  have h'' : Real.sqrt u ≤ Real.sqrt c + Real.sqrt v :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      linarith only [h',Real.sq_sqrt hv,Real.sq_sqrt hc]⟩
  exact (pow_le_pow_left₀ (le_max_left 0 _)
    (max_le (Real.sqrt_nonneg c) (sub_le_iff_le_add.mpr h'')) 2).trans_eq (Real.sq_sqrt hc)

namespace Box
variable {B : Box} {K h d : ℝ}

/-- Only ordered field operations on rational endpoints. d is any
nonnegative rational lower approximation to the square root of f. -/
def poly (B : Box) (m : ℕ) (l r f K h d : ℝ) : Prop :=
  let b := min B.tl (1/r)
  let W := B.sl+b*rel (m+1) r B.sl b
  let Q := rel (m+1) r B.sr B.tr + l*B.sl
  let A := max (1/(1-B.sl)+f/B.sr) (1+2*d+f)
  let C := min (1/(1+B.tl)-f/B.tr) (1-2*d+f)
  squareTest (1-l*B.tl) (Q*h) (K*W*(A-h*C))

theorem poly.sound (hr : 0 < r) (hk : 0 ≤ K) (hh : 0 ≤ h)
    (hs : 0 ≤ B.sl) (ht : 0 ≤ B.tl)
    (hd : d^2 ≤ f) (p : B.poly m l r f K h d) : B.check m l r f K h := by
  have hf := (sq_nonneg d).trans hd
  have hd' := le_of_sq_le_sq (hd.trans_eq (Real.sq_sqrt hf).symm) (Real.sqrt_nonneg _)
  have h1 : 1+2*d+f ≤ (1+Real.sqrt f)^2 := by linarith only [hd',Real.sq_sqrt hf]
  have h2 : (1-Real.sqrt f)^2 ≤ 1-2*d+f := by linarith only [hd',Real.sq_sqrt hf]
  have h3 : 0 ≤ min B.tl (1/r) := le_min ht (by positivity)
  have h4 (u : ℝ) : 0 < rel (m+1) r B.sl u :=
    div_pos (sec_pos (Nat.succ_pos m) _) (sec_pos (Nat.succ_pos m) _)
  unfold poly at p
  refine p.sound.trans (mul_le_mul_of_nonneg_left (sub_le_sub
    (max_le_max le_rfl h1) (mul_le_mul_of_nonneg_left (min_le_min le_rfl h2) hh))
    (mul_nonneg hk (add_nonneg hs (mul_nonneg h3 (h4 _).le))))

theorem Valid.weaken {K' : ℝ} (p : B.Valid m l r f K) (hK : K ≤ K') :
    B.Valid m l r f K' := fun ρ hρ s t hst hs hs' ht hu =>
  (p ρ hρ s t hst hs hs' ht hu).trans hK

/-- The cut may be rounded. The only requirement is that both children
use the same cut. -/
theorem Valid.split_s {c : ℝ}
    (p : Valid {B with sr := c} m l r f K) (q : Valid {B with sl := c} m l r f K) :
    B.Valid m l r f K := by
  rintro ρ hρ s t ⟨ha,hb,hc,hd⟩
  rcases le_total s c with h|h
  · exact p ρ hρ s t ⟨ha,h,hc,hd⟩
  · exact q ρ hρ s t ⟨h,hb,hc,hd⟩

theorem Valid.split_t {c : ℝ}
    (p : Valid {B with tr := c} m l r f K) (q : Valid {B with tl := c} m l r f K) :
    B.Valid m l r f K := by
  rintro ρ hρ s t ⟨ha,hb,hc,hd⟩
  rcases le_total t c with h|h
  · exact p ρ hρ s t ⟨ha,hb,hc,h⟩
  · exact q ρ hρ s t ⟨ha,hb,h,hd⟩

theorem empty (hl : 0 < l) (h : B.sr ≤ 0 ∨ B.tr ≤ 0 ∨ 1 ≤ l*B.tl) :
    B.Valid m l r f K := by
  rintro ρ hρ s t ⟨_,hb,hc,hd⟩ hs _ ht hu
  rcases h with h|h|h
  · exact (hs.not_ge (hb.trans h)).elim
  · exact (ht.not_ge (hd.trans h)).elim
  · exact (hu.not_ge (h.trans ((mul_le_mul_of_nonneg_left hc hl.le).trans
      (mul_le_mul_of_nonneg_right hρ.1 ht.le)))).elim

theorem Valid.root (p : B.Valid m l r f K) (hl : 0 < l)
    (ha : B.sl ≤ 0) (hb : 1 ≤ B.sr) (hc : B.tl ≤ 0) (hd : 1/l ≤ B.tr) :
    ∀ x ∈ Set.Icc l r, FreeBound m x f K := by
  intro x hx s t hs hs' ht hu
  refine p x hx s t ⟨ha.trans hs.le,hs'.le.trans hb,hc.trans ht.le,le_trans ?_ hd⟩ hs hs' ht hu
  rw [le_div_iff₀ hl,mul_comm]
  exact (mul_le_mul_of_nonneg_right hx.1 ht.le).trans hu.le

end Box

/-- A subdivision records only cuts, the choice of leaf test and
optional rational witnesses for square-root lower bounds. -/
inductive Partition where
  | empty
  | ordinary (d : ℝ)
  | positive
  | zero (d : ℝ)
  | cutS (c : ℝ) (left right : Partition)
  | cutT (c : ℝ) (left right : Partition)

def Partition.accept (m : ℕ) (l r f K : ℝ) (B : Box) : Partition → Prop
  | .empty => B.sr ≤ 0 ∨ B.tr ≤ 0 ∨ 1 ≤ l*B.tl
  | .ordinary d =>
    0 ≤ B.sl ∧ 0 ≤ B.tl ∧ d^2 ≤ f ∧
    B.poly m l r f K (rel m 1 B.tr B.sr) d ∧
    B.poly m l r f K (rel m 1 B.tl B.sl) d
  | .positive =>
    let v := rel (m+1) r B.sr B.tr * rel m 1 B.tr B.sr
    0 < f ∧ v ≤ 1 ∧ squareTest 1 v (K*f)
  | .zero d =>
    let h₀ := rel m 1 B.tr B.sr
    let J₀ := rel (m+1) r B.sr B.tr
    let u := 1-r*B.tr
    let v := J₀*h₀
    let z := u+v+2*d
    let a := 1+curve m (-B.sr)
    let b := h₀*(1/(1+B.tr)+curve m 0)
    let D := max 0 (curve m B.tr + r*curve (m+1) 0 - l)
    let S := max 0 (curve m 0 + r*curve (m+1) (r*B.sr) - l*slope m (-B.sr))
    f = 0 ∧ 0 ≤ B.tr ∧ r*B.tr ≤ 1 ∧ d^2 ≤ u*v ∧ D^2 ≤ K*z*(J₀*b) ∧ S^2 ≤ K*z*a
  | .cutS c p q =>
    accept m l r f K {B with sr := c} p ∧ accept m l r f K {B with sl := c} q
  | .cutT c p q =>
    accept m l r f K {B with tr := c} p ∧ accept m l r f K {B with tl := c} q

lemma lower_sqrt_sum {u v d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : d^2 ≤ u*v) :
    u+v+2*d ≤ (Real.sqrt u + Real.sqrt v)^2 := by
  have h : d ≤ Real.sqrt u * Real.sqrt v := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hv]
  linarith only [Real.sq_sqrt hu,Real.sq_sqrt hv,h]

theorem Partition.sound {B : Box} {K : ℝ} {P : Partition}
    (hm : 0 < m) (hl : 0 < l) (hr : 0 < r) (hk : 0 ≤ K)
    (p : P.accept m l r f K B) : B.Valid m l r f K := by
  induction P generalizing B with
  | empty => exact Box.empty hl (by simpa only [accept] using p)
  | ordinary d =>
    rw [accept] at p
    obtain ⟨hs,ht,hd,hL,hR⟩ := p
    have h (x y : ℝ) : 0 ≤ rel m 1 x y :=
      (div_pos (sec_pos hm _) (sec_pos hm _)).le
    exact Box.valid hm hl ((sq_nonneg d).trans hd) hk hs ht
      (hL.sound hr hk (h _ _) hs ht hd) (hR.sound hr hk (h _ _) hs ht hd)
  | positive =>
    rw [accept] at p
    obtain ⟨hf,hv,h⟩ := p
    apply Box.positive_origin hm hl hf hv le_rfl
    have he := h.sound
    rw [Real.sqrt_one,max_eq_right (sub_nonneg.mpr
      ((Real.sqrt_le_sqrt hv).trans_eq Real.sqrt_one))] at he
    exact (div_le_iff₀ hf).mpr he
  | zero d =>
    rw [accept] at p
    obtain ⟨rfl,ht,hu,hd,hD,hS⟩ := p
    have hh : 0 < rel m 1 B.tr B.sr := div_pos (sec_pos hm _) (sec_pos hm _)
    have hj : 0 < rel (m+1) r B.sr B.tr :=
      div_pos (sec_pos (Nat.succ_pos m) _) (sec_pos (Nat.succ_pos m) _)
    have hz := mul_le_mul_of_nonneg_left
      (lower_sqrt_sum (sub_nonneg.mpr hu) (mul_pos hj hh).le hd) hk
    apply Box.zero_origin hm hl hk hu
    · exact hD.trans (mul_le_mul_of_nonneg_right hz (mul_nonneg hj.le
        (mul_nonneg hh.le (add_nonneg (by positivity) (curve_nn m 0)))))
    · exact hS.trans (mul_le_mul_of_nonneg_right hz
        (add_nonneg zero_le_one (curve_nn m _)))
  | cutS c _ _ hp hq =>
    rw [accept] at p
    exact Box.Valid.split_s (c := c) (hp p.1) (hq p.2)
  | cutT c _ _ hp hq =>
    rw [accept] at p
    exact Box.Valid.split_t (c := c) (hp p.1) (hq p.2)


/-- Two independent accepted subdivisions suffice. A single subdivision
can instead be used via FreeBound.ceiling when the slack is constant. -/
theorem Partition.bound {K : ℝ} {P : Partition}
    (hm : 0 < m) (hl : 0 < l) (hr : 0 < r) (hk : 0 ≤ K)
    (p : P.accept m l r f K ⟨0,1,0,1/l⟩) :
    ∀ x ∈ Set.Icc l r, FreeBound m x f K :=
  (Partition.sound hm hl hr hk p).root hl le_rfl le_rfl le_rfl le_rfl

theorem Partition.ceiling {a b : ℝ} {P Q : Partition}
    (hn : 0 < n) (hnum : n ≤ m) (ha : 0 < a) (hband : ρ ∈ Set.Icc a b)
    (hl : 0 ≤ l) (hlg : l ≤ g) (hgr : g ≤ r) (hlr : l < r)
    (h1 : 0 < L) (h2 : 0 < R) (hgf : g ≤ f)
    (p : P.accept m a b l L ⟨0,1,0,1/a⟩)
    (q : Q.accept m a b r R ⟨0,1,0,1/a⟩) :
    Ceiling n ρ f ((r-l)/((r-g)/L+(g-l)/R)) := by
  have hρ := ha.trans_le hband.1
  have hb := hρ.trans_le hband.2
  have hm := hn.trans_le hnum
  exact band_ceiling (Partition.bound hm ha hb h1.le p) (Partition.bound hm ha hb h2.le q)
    hn hnum hρ hband hl hlg hgr hlr h1 h2 hgf

/-! Closed forms for evaluating a certificate without expanding sums. -/
lemma sec_closed (n : ℕ) (v : ℝ) :
    sec n v = if v = 1 then (n : ℝ) else ((max 0 v)^n-1)/(max 0 v-1) := by
  split
  · subst v
    simp [sec]
  · rename_i h
    have hn : max 0 v ≠ 1 := by
      rcases le_total 0 v with hv|hv
      · rwa [max_eq_right hv]
      · rw [max_eq_left hv]
        norm_num
    rw [eq_div_iff (sub_ne_zero.mpr hn)]
    simpa only [sec,max_eq_right (le_max_left (0:ℝ) v)] using
      sec_mul (le_max_left (0:ℝ) v) n

lemma curve_zero (hn : 0 < n) : curve n 0 = (n-1:ℝ)/2 := by
  have h (k : ℕ) : 2*(∑ i ∈ range k, (i : ℝ)) = k*((k:ℝ)-1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,Nat.cast_succ]
      linarith only [ih]
  have hn' : 0 < (n:ℝ) := by positivity
  simp only [curve,add_zero,sec_closed,ite_true]
  field_simp
  linarith only [h n]

lemma curve_closed (hn : 0 < n) (v : ℝ) :
    curve n v = if v = 0 then (n-1:ℝ)/2 else
      (slope n v-1)/(max 0 (1+v)-1) := by
  split
  · subst v
    exact curve_zero hn
  · rename_i h
    let x := max 0 (1+v)
    have hx : x ≠ 1 := by
      unfold x
      rcases le_total 0 (1+v) with hv|hv
      · rw [max_eq_right hv]
        exact fun h' => h (by linarith)
      · rw [max_eq_left hv]
        norm_num
    rw [eq_div_iff (sub_ne_zero.mpr hx)]
    have h0 : 0 ≤ x := le_max_left _ _
    have he := slope_eq hn (v := x-1) (by linarith)
    have hsec (i : ℕ) : sec i (1+(x-1)) = sec i (1+v) := by
      rw [show 1+(x-1) = x by ring,sec,sec,max_eq_right h0]
    simp only [slope,curve,hsec] at he
    unfold slope curve
    unfold x at he
    linarith only [he]

/- Smoke tests for the arithmetic on two individual leaves. These
displacements and allowances are examples, not a cover of either rank. -/
theorem ordinary64 : Box.Valid ⟨1/64,17/1024,1/64,17/1024⟩ 63 (99/100) 1 (1/64) 10 := by
  apply Partition.sound (P := .ordinary (1/8)) (by decide) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num [Partition.accept,Box.poly,squareTest,rel,sec_closed,max_def,min_def]

theorem origin32 : Box.Valid ⟨0,1/4096,0,1/4096⟩ 31 (99/100) 1 0 14 := by
  apply Partition.sound (P := .zero (99/100)) (by decide) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num [Partition.accept,rel,curve_closed (show 0 < 31 by decide),
    curve_closed (show 0 < 32 by decide),slope,sec_closed,max_def]

end TwoColours.Reduced
