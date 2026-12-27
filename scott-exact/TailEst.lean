module

public import TailMany

@[expose] public section

/-! Entropy price estimates for the hand range of the large-rank argument.
The shifted square-root estimate is needed in the central strip. -/
open Set Real
noncomputable section
namespace TwoColours.Tail
open Entropy

lemma entropy_ge {F : ℝ} (hf : 0 ≤ F) : F ≤ root F := by
  obtain ⟨hl,he⟩ := root_spec hf
  linarith [log_nonneg hl]

/-- The derivative of the difference of squares vanishes at 1.3521
and 3. The shifted constant pays for 81/4 in the central estimate. -/
private lemma shifted {F : ℝ} (hf : 0 ≤ F) : 0.2958 + √(8.1126*F) ≤ root F := by
  obtain ⟨h1,he⟩ := root_spec hf
  rw [add_comm,← le_sub_iff_add_le,Real.sqrt_le_iff]
  refine ⟨by linarith,?_⟩
  conv_lhs => rw [← he]
  apply sub_nonneg.mp
  apply minima (f := fun x => (x-0.2958)^2 - 8.1126*(x-1-log x))
    (a := 1.3521) (by constructor <;> norm_num) _ _ _ h1
  · intro x hx
    have h := zero_lt_one.trans_le hx
    have hi := hasDerivAt_id' x
    refine ((((hi.sub_const 0.2958).pow 2).sub
      (((hi.sub_const 1).sub (hasDerivAt_log h.ne')).const_mul 8.1126))).congr_deriv ?_
    norm_num
    field_simp
    ring
  · norm_num
  · linarith [log_three_gt_d9]

lemma central_price {L n τ d φ x : ℝ}
    (hl : 173 ≤ L) (hn : 0 ≤ n) (hn' : n ≤ L^2) (ht : τ ∈ Ioc (0:ℝ) 1)
    (hf : φ*τ ≤ 1-τ) (hd : n*d^2*τ ≤ 1-τ)
    (hx : x ≤ (1001/1000)*(81/(4*L^2)+L*d+φ)) :
    τ*n/root (n*(1-τ))*x ≤ 357/1000*(L+1) := by
  let F := n*(1-τ)
  have hl0 : 0 < L := by linarith
  have hf0 : 0 ≤ F := mul_nonneg hn (sub_nonneg.mpr ht.2)
  have hr := (root_spec hf0).1
  have hr0 : 0 < root F := by linarith
  have ht0 := ht.1
  have h1 : τ*n*(81/(4*L^2)) ≤ 81/4 := by
    calc
      _ ≤ L^2*(81/(4*L^2)) := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left hn ht.2).trans hn') (by positivity)
      _ = _ := by field_simp
  have hs : (τ*n*d)^2 ≤ F := by
    calc
      _ = τ*n*(n*d^2*τ) := by ring
      _ ≤ n*(1-τ) := mul_le_mul (mul_le_of_le_one_left hn ht.2) hd
        (by positivity) hn
  have h2 : τ*n*d ≤ 0.3511*√(8.1126*F) := by
    have hs' := Real.sq_sqrt (show 0 ≤ 8.1126*F by positivity)
    have hs0 := Real.sqrt_nonneg (8.1126*F)
    nlinarith only [hs,hs',hs0,hf0,sq_nonneg (τ*n*d-0.3511*√(8.1126*F))]
  have h3 : τ*n*φ ≤ F := by
    unfold F
    linarith only [mul_le_mul_of_nonneg_left hf hn]
  have he := (root_spec hf0).2
  have h4 : τ*n*(81/(4*L^2)+L*d+φ) ≤ 0.3511*L*root F + 1.3*root F := by
    rcases le_total 2 (root F) with h|h
    · have hlog := log_le_log (by norm_num : (0:ℝ) < 2) h
      linarith only [hl,h1,h3,h,he,hlog,log_two_gt_d9,
        mul_le_mul_of_nonneg_left h2 hl0.le,mul_le_mul_of_nonneg_left (shifted hf0) hl0.le]
    · have hb : F ≤ (0.3511*root F-0.1171)^2 := by
        rcases le_total (root F) 1.45 with h'|h'
        · have hlog := log_le_sub_one_of_pos (inv_pos.mpr hr0)
          rw [log_inv,← one_div,le_sub_iff_add_le,le_div_iff₀ hr0] at hlog
          have ht : F ≤ 0.32*(root F-1) := by
            apply le_of_mul_le_mul_right _ hr0
            nlinarith only [hlog,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h'),
              congrArg (· * root F) he,hr]
          nlinarith only [ht,sq_nonneg (root F-1.64),hr]
        · have hlog := log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 2) hr0)
          rw [log_div (by norm_num) hr0.ne',le_sub_iff_add_le,le_div_iff₀ hr0] at hlog
          apply le_of_mul_le_mul_right _ hr0
          have hq := mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h)
          linarith only [hlog,congrArg (· * root F) he,
            mul_le_mul_of_nonneg_right log_two_gt_d9.le hr0.le,
            hq,mul_nonneg hq (sub_nonneg.mpr h),h,h']
      have hh : τ*n*d ≤ 0.3511*root F-0.1171 := by
        nlinarith only [hs,hb,hr,sq_nonneg (τ*n*d-(0.3511*root F-0.1171))]
      linarith only [hl,h1,h3,entropy_ge hf0,hr,mul_le_mul_of_nonneg_left hh hl0.le]
  rw [div_mul_eq_mul_div,div_le_iff₀ hr0]
  have h5 : (1001:ℝ)/1000*(0.3511*L+1.3) ≤ 357/1000*(L+1) := by linarith
  change τ*n*x ≤ _ * root F
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg ht0.le hn),h4,
    mul_le_mul_of_nonneg_right h5 hr0.le]


lemma central_price_sq {L n τ d φ x : ℝ}
    (hl : 173 ≤ L) (hn : 0 ≤ n) (hn' : n ≤ L^2) (ht : τ ∈ Ioc (0:ℝ) 1)
    (hf : τ = exp (-φ)) (hd : L^2*d^2 ≤ φ) (hp : φ ∈ Icc (0:ℝ) (641/1000))
    (hx0 : 0 ≤ x) (hx : x ≤ (1001/1000)*(81/(4*L^2)+L*d+φ)) :
    τ*n/root (n*(1-τ))*x^2 ≤ 290/100 := by
  let F := n*(1-τ)
  let R := τ*n/root F
  have hl0 : 0 < L := by linarith
  have hf0 : 0 ≤ F := mul_nonneg hn (sub_nonneg.mpr ht.2)
  have hr := (root_spec hf0).1
  have hr0 : 0 < root F := by linarith
  have ht0 := ht.1
  have hn0 : 0 ≤ R := by unfold R; positivity
  have he := Real.sq_sqrt hn0
  have he' := Real.sqrt_nonneg R
  have hs : √R ≤ L := by
    rw [Real.sqrt_le_iff]
    exact ⟨hl0.le, (div_le_self (mul_nonneg ht0.le hn) hr).trans
      ((mul_le_of_le_one_left hn ht.2).trans hn')⟩
  have hb : √R * (81/(4*L^2)) ≤ 81/692 := by
    refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
    field_simp
    linarith
  have ha : √R*(L*d+φ) ≤ 1.582 := by
    have h1 : (L*d+φ)^2 ≤ 2.5*(φ+φ^2/2) := by
      have h0 : 2*(L*d) ≤ 1.5+φ/4 := by
        have hw : L*d ≤ 0.801 := by nlinarith [hp.2,show (L*d)^2 = L^2*d^2 by ring]
        nlinarith only [hd,hw,sq_nonneg (L*d-0.8),show (L*d)^2 = L^2*d^2 by ring]
      linarith only [hd,mul_le_mul_of_nonneg_right h0 hp.1,
        show (L*d)^2 = L^2*d^2 by ring]
    have h2 : τ*(φ+φ^2/2) ≤ 1-τ := by
      have h := sum_le_exp_of_nonneg hp.1 3
      norm_num [Finset.sum_range_succ,Nat.factorial] at h
      rw [hf,exp_neg,inv_mul_eq_div,le_sub_iff_add_le,← one_div (exp φ),← add_div,div_le_one (exp_pos _)]
      linarith
    have h3 : R*(L*d+φ)^2 ≤ 2.5 := by
      rw [show R = τ*n/root F from rfl,div_mul_eq_mul_div,div_le_iff₀ hr0]
      have h4 := entropy_ge hf0
      unfold F at h4
      linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg ht0.le hn),
        mul_le_mul_of_nonneg_left h2 hn,h4]
    rw [← he,← mul_pow] at h3
    nlinarith
  have h : √R*x ≤ 1.701 := by
    linarith only [mul_le_mul_of_nonneg_left hx he',ha,hb]
  change R*x^2 ≤ _
  rw [← he,← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans (by norm_num)

lemma budget_log {φ : ℝ} : φ*exp (-φ) ≤ 1-exp (-φ) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp φ) (Real.exp_pos (-φ)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  linarith

lemma budget_sq {d : ℝ} (hd : d^2 < 1) (n : ℝ) (hn : 0 ≤ n) :
    n*d^2 ≤ -n*log (1-d^2) := by
  have h := Real.log_le_sub_one_of_pos (sub_pos.mpr hd)
  linarith only [mul_le_mul_of_nonneg_left h hn]


variable {r : ℕ} {C : Clock r} {L p : ℝ}

lemma away_price (hp : p ∈ Ioo (0:ℝ) 1) {φ : ℝ} (hφ : 0.64 ≤ φ)
    (ht : C.τ p = exp (-φ)) :
    clockRate C p ≤ 1.12 := by
  have hb : (53:ℝ)/28 ≤ exp φ := by
    refine le_trans ?_ ((sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.64) 5).trans
      (Real.exp_le_exp.mpr hφ))
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hu : C.τ p ≤ 28/53 := by
    rw [ht,Real.exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith
  let N := scale (r-1) p
  have hn : 0 ≤ N := mul_nonneg (by positivity) (le_max_of_le_left zero_le_one)
  have hf := mul_nonneg hn (sub_nonneg.mpr (C.budget p hp).2)
  have h0 := zero_lt_one.trans_le (root_spec hf).1
  unfold clockRate
  split
  · unfold rate
    rw [div_le_iff₀ h0]
    have he : C.τ p ≤ 1.12*(1-C.τ p) := by linarith
    exact (mul_le_mul_of_nonneg_right he hn).trans (by
      rw [mul_assoc,mul_comm (1-C.τ p)]
      exact mul_le_mul_of_nonneg_left (entropy_ge hf) (by norm_num))
  · norm_num

lemma right_price (hp : p ∈ Ioo (0:ℝ) 1)
    (hclose : p < C.h p → p ≤ 0.50008)
    (hx : (↑(r-1:ℕ):ℝ)*eta C p ≤ 21/r) :
    clockRate C p * ((↑(r-1:ℕ):ℝ)*eta C p) ≤ 22 := by
  have ha := (C.budget p hp)
  have hx0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (r-1)) (eta_nn C hp)
  have hn : 0 ≤ scale (r-1) p := mul_nonneg (by positivity) (le_max_of_le_left zero_le_one)
  have h := root_spec (mul_nonneg hn (sub_nonneg.mpr ha.2))
  have hb : clockRate C p ≤ (r:ℝ)*1.001 := by
    unfold clockRate
    split
    next he =>
      have hq : p/(1-p) ≤ 1.001 :=
        (div_le_iff₀ (sub_pos.mpr hp.2)).mpr (by linarith [hclose he])
      refine (div_le_self (mul_nonneg ha.1.le hn) h.1).trans ?_
      refine (mul_le_of_le_one_left hn ha.2).trans ?_
      exact mul_le_mul (by exact_mod_cast (show r-1 ≤ r by omega))
        (max_le (by norm_num) hq) (le_max_of_le_left zero_le_one) (by positivity)
    next => positivity
  refine (mul_le_mul hb hx hx0 (by positivity)).trans ?_
  by_cases hr : r = 0
  · subst r; norm_num
  · have hr0 : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    field_simp
    linarith

/-- The large-rank price bound uses only an upper bound on the scaled
deviation x, a lower bound on the log budget at the join, and a
quadratic lower bound on the log budget in the central piece. -/
lemma left_center (hp : p ∈ Ioo (0:ℝ) 1) (hp' : p ≤ 1/2)
    (hl : 173 ≤ L) (hr : L^2 = r)
    {φ : ℝ} (ht : C.τ p = exp (-φ)) (hf : φ ∈ Icc (0:ℝ) 0.641)
    (hd : L^2*(1-2*p)^2 ≤ φ)
    (hx : (↑(r-1:ℕ):ℝ)*eta C p ≤ 1.001*(81/(4*L^2)+L*(1-2*p)+φ)) :
    clockRate C p * ((↑(r-1:ℕ):ℝ)*eta C p) ≤ 0.357*(L+1) ∧
    clockRate C p * ((↑(r-1:ℕ):ℝ)*eta C p)^2 ≤ 2.90 := by
  have hn := Nat.cast_nonneg (α := ℝ) (r-1)
  have hn' : (↑(r-1:ℕ):ℝ) ≤ L^2 := by rw [hr]; exact_mod_cast (show r-1 ≤ r by omega)
  have ht' := C.budget p hp
  have hf' : φ*C.τ p ≤ 1-C.τ p := by rw [ht]; exact budget_log
  have hd' := (mul_le_mul_of_nonneg_right hd ht'.1.le).trans hf'
  have he := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn'
    (sq_nonneg (1-2*p))) ht'.1.le).trans hd'
  have hx' : (↑(r-1:ℕ):ℝ)*eta C p ≤ 1001/1000*(81/(4*L^2)+L*(1-2*p)+φ) := by
    norm_num at hx ⊢
    exact hx
  unfold clockRate
  split
  · unfold rate scale
    rw [max_eq_left ((div_le_one (sub_pos.mpr hp.2)).mpr (by linarith)),mul_one]
    constructor
    · convert central_price hl hn hn' ht' hf' he hx' using 1; norm_num
    · convert central_price_sq hl hn hn' ht' ht hd (by norm_num at hf ⊢; exact hf)
        (mul_nonneg hn (eta_nn C hp)) hx' using 1; norm_num
  · constructor <;> rw [zero_mul] <;> linarith


lemma price_bound (hl : 173 ≤ L) (hr : L^2 = r) (hp : p ∈ Ioo (0:ℝ) 1)
    (hcap : eta C p ≤ 1/(2*L)) {φ : ℝ} (ht : C.τ p = exp (-φ))
    (hleft : p < 1/2 → φ < 0.64 →
      L^2*(1-2*p)^2 ≤ φ ∧
      (↑(r-1:ℕ):ℝ)*eta C p ≤ 1.001*(81/(4*L^2)+L*(1-2*p)+φ))
    (hclose : 1/2 ≤ p → p < C.h p → p ≤ 0.50008)
    (hright : 1/2 ≤ p → (↑(r-1:ℕ):ℝ)*eta C p ≤ 21/r) :
    clockRate C p * eta C p ≤ 1/L := by
  have hl0 : 0 < L := by linarith
  by_cases hf : 0.64 ≤ φ
  · refine (mul_le_mul (away_price hp hf ht) hcap (eta_nn C hp) (by norm_num)).trans ?_
    field_simp
    norm_num
  have hh : clockRate C p * ((↑(r-1:ℕ):ℝ)*eta C p) ≤ 0.357*(L+1) := by
    rcases lt_or_ge p (1/2) with ha|ha
    · obtain ⟨hd,hx⟩ := hleft ha (lt_of_not_ge hf)
      have h0 : 0 ≤ φ := (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans hd
      exact (left_center hp ha.le hl hr ht ⟨h0,by linarith⟩ hd hx).1
    · exact (right_price hp (hclose ha) (hright ha)).trans (by linarith)
  have hr' : (2:ℝ) ≤ r := by rw [← hr]; nlinarith
  have hr'' : 2 ≤ r := by exact_mod_cast hr'
  have hn : (0:ℝ) < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
  apply (mul_le_mul_iff_left₀ hn).mp
  rw [mul_assoc,mul_comm (eta C p)]
  refine hh.trans ?_
  rw [Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one,← hr,div_mul_eq_mul_div,
    le_div_iff₀ hl0]
  nlinarith

end TwoColours.Tail
