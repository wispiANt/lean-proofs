module

public import TailMany
public import RightTail

@[expose] public section

/-! The diagonal and late prefactors for a single intersection in the large-rank argument.
Below the freeze point the decay absorbs both the missing growth and division by h. -/
open Set Real
noncomputable section
namespace TwoColours.Tail

private lemma exp_bound : exp (1.445:ℝ) ≤ 4.25 := by
  have h1 : exp 1 ≤ 2.719 := by linarith [exp_one_lt_d9]
  have h2 : 1.116 ≤ exp (0.11:ℝ) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.11) 3)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h3 : (exp (1.445:ℝ))^2 ≤ (4.25:ℝ)^2 := by
    rw [← exp_natCast_mul, show ((↑(2:ℕ):ℝ)*1.445) = (↑(3:ℕ):ℝ)*1-0.11 by norm_num,
      exp_sub,exp_natCast_mul,div_le_iff₀ (exp_pos _)]
    linarith only [pow_le_pow_left₀ (exp_pos _).le h1 3,h2]
  nlinarith

variable {r : ℕ} {C : Clock r} {v x L : ℝ} {m : ℝ → ℝ}

lemma gaussian (hv : v ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    (4*v*(1-v))^k ≤ exp (-(k:ℝ)*(1-2*v)^2) := by
  rw [neg_mul,← mul_neg,exp_natCast_mul]
  have := hv.1
  have := sub_pos.mpr hv.2
  apply pow_le_pow_left₀ (by positivity)
  linarith only [add_one_le_exp (-((1-2*v)^2))]

lemma ratio_exp (hr : L^2 = r) (hv : v ∈ Ioo (0:ℝ) 1)
    (ht : exp (-0.641) ≤ C.τ v) (ha : (4*v*(1-v))^r ≤ C.τ v)
    (hx : x ≤ 1.001*(L*(1-2*v)+0.642)) :
    ratio C v * exp x ≤ 4.25 := by
  let t := L*(1-2*v)
  have ht0 := (C.budget v hv).1
  by_cases hc : t ≤ 0.801
  · have h : x ≤ 1.445 := by unfold t at hc; linarith
    exact (mul_le_of_le_one_left (exp_pos _).le ((div_le_one ht0).mpr ha)).trans
      ((exp_le_exp.mpr h).trans exp_bound)
  have h : 0.641-t^2+x ≤ 1.445 := by
    change x ≤ 1.001*(t+0.642) at hx
    nlinarith only [hx,hc,sq_nonneg (t-0.801)]
  have he : ratio C v ≤ exp (0.641-t^2) := by
    rw [ratio,div_le_iff₀ ht0]
    refine (gaussian hv r).trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht (exp_pos _).le))
    rw [← exp_add,← hr,exp_le_exp]
    unfold t
    linarith
  refine (mul_le_mul_of_nonneg_right he (exp_pos x).le).trans ?_
  rw [← exp_add]
  exact (exp_le_exp.mpr h).trans exp_bound

lemma frozen_ratio_exp (hl : 173 ≤ L) (hr : L^2 = r) (hv : v ∈ Ioo (0:ℝ) (3/8))
    (ht : exp (-0.641) ≤ C.τ v)
    (hx : x ≤ 1.001*(L*(1-2*v)+0.642)) :
    ratio C v * exp x ≤ v/L := by
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
  have hv0 := hv.1
  have hl0 : 0 < L := by linarith
  have hr' : 1 ≤ r := by
    have : (1:ℝ) ≤ r := by nlinarith
    exact_mod_cast this
  let t := L*(1-2*v)
  have hlow : L/4 ≤ t := by unfold t; nlinarith [hv.2]
  have ht2 : 5*L ≤ t^2/2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hlow 2,hl,
      mul_le_mul_of_nonneg_right hl hl0.le]
  have h : -(↑(r-1:ℕ):ℝ)*(1-2*v)^2 + x + 0.641 ≤ -(t^2/2) := by
    rw [Nat.cast_sub hr',Nat.cast_one,← hr]
    have he : -(L^2-1)*(1-2*v)^2 = -t^2+(1-2*v)^2 := by unfold t; ring
    rw [he]
    change x ≤ 1.001*(t+0.642) at hx
    nlinarith only [hx,hv0,hv.2,show (1-2*v)^2 ≤ 1 by nlinarith [hv.2],
      sq_nonneg (t-2),hl,hlow]
  have hb : exp (-(t^2/2)) ≤ 1/(4*L) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (t^2/2)])
  have he : (4*v*(1-v))^(r-1)*exp x ≤ 1/(4*L)*C.τ v := by
    refine (mul_le_mul_of_nonneg_right (gaussian hv' (r-1)) (exp_pos x).le).trans ?_
    rw [← exp_add]
    refine le_trans ?_ (mul_le_mul hb ht (exp_pos _).le (by positivity))
    rw [← exp_add,exp_le_exp]
    linarith
  rw [ratio,div_mul_eq_mul_div,div_le_iff₀ (C.budget _ hv').1,
    show (4*v*(1-v))^r = (4*v*(1-v))*(4*v*(1-v))^(r-1) by
      rw [← pow_succ',Nat.sub_add_cancel hr'],mul_assoc]
  have := sub_pos.mpr hv'.2
  have := (C.budget _ hv').1
  calc
    _ ≤ 4*v*(1/(4*L)*C.τ v) := mul_le_mul (by nlinarith) he (by positivity) (by positivity)
    _ = _ := by ring

private lemma left_pair {g K : ℝ} (hl : 173 ≤ L) (hv : v ∈ Ioc (0:ℝ) (1/2))
    (hm : 1 ≤ m v) (hm' : 3/8 ≤ v → L+1 ≤ m v)
    (hk : 1 ≤ K) (ha : ratio C v*g ≤ K)
    (hf : v < 3/8 → ratio C v*g ≤ v/L) :
    scaleB C m 1 v * g ≤ 2*K/(L+1) ∧ ratio C v / C.h v * g ≤ 8*K/3 := by
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
  have hv0 := hv.1
  have hl0 : 0 < L := by linarith
  have hk0 : 0 < K := by linarith
  have hm0 : 0 < m v := by linarith
  have hq : 1/2 ≤ 1-v := by linarith [hv.2]
  have hq0 := sub_pos.mpr hv'.2
  have hh := C.hpos (Ioo_subset_Icc_self hv')
  have hh' := C.above _ hv'
  have hu : ratio C v*g ≤ K/(L+1)*m v ∧ ratio C v*g ≤ (8*K/3)*C.h v := by
    by_cases h : v < 3/8
    · constructor
      · refine (hf h).trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hm))
        rw [div_le_div_iff₀ hl0 (by positivity)]
        nlinarith
      · refine (hf h).trans ((div_le_self hv0.le (by linarith)).trans
          (hh'.trans (le_mul_of_one_le_left hh.le (by linarith))))
    · have h1 := hm' (le_of_not_gt h)
      constructor
      · refine ha.trans ?_
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h1 hk0.le
      · exact ha.trans (by nlinarith only [mul_le_mul_of_nonneg_left (show 3/8 ≤ C.h v by linarith) hk0.le])
  refine ⟨?_,by rw [div_mul_eq_mul_div,div_le_iff₀ hh]; exact hu.2⟩
  rw [scaleB,pow_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_right_comm]
  calc
    _ ≤ K/(L+1)*m v * C.h v := mul_le_mul hu.1 hh' hv0.le (by positivity)
    _ = 2*K/(L+1)*(C.h v*(1/2)*m v) := by ring
    _ ≤ _ := by gcongr

/-- All four prefactors used by the left ordinary, extra and late estimates.
The growth hypothesis also permits the left derivative at the join. -/
theorem left_decay (hl : 173 ≤ L) (hr : L^2 = r) (hv : v ∈ Ioc (0:ℝ) (1/2))
    (ht : exp (-0.641) ≤ C.τ v) (ha : (4*v*(1-v))^r ≤ C.τ v)
    (hm : 1 ≤ m v) (hm' : 3/8 ≤ v → L+1 ≤ m v)
    (hx : x ≤ 1.001*(L*(1-2*v)+0.642)) :
    scaleB C m 1 v ≤ 2/(L+1) ∧ scaleB C m 1 v * exp x ≤ 8.5/L ∧
    ratio C v / C.h v ≤ 8/3 ∧ ratio C v / C.h v * exp x ≤ 12 := by
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
  have h0 : 0 ≤ 1.001*(L*(1-2*v)+0.642) := by
    have : 0 ≤ 1-2*v := by linarith [hv.2]
    have : 0 ≤ L := by linarith
    positivity
  have hb : ratio C v * 1 ≤ 1 := by
    rw [mul_one,ratio]
    exact (div_le_one (C.budget v hv').1).mpr ha
  have h1 := left_pair hl hv hm hm' le_rfl hb (fun hv0 => by
    simpa only [exp_zero] using frozen_ratio_exp hl hr ⟨hv.1,hv0⟩ ht h0)
  have h2 := left_pair hl hv hm hm' (by norm_num)
    (ratio_exp hr hv' ht ha hx) (fun hv0 => frozen_ratio_exp hl hr ⟨hv.1,hv0⟩ ht hx)
  norm_num at h1 h2
  refine ⟨h1.1,?_,h1.2,by linarith [h2.2]⟩
  have ht : 0 < L := by linarith
  refine h2.1.trans ?_
  norm_num
  gcongr
  linarith

lemma right_growth (hr : 29929 ≤ r) (hv : v ∈ Ico (1/2:ℝ) 1)
    (hm : v ≤ tailE r → 10 ≤ m v)
    (hm' : tailE r < v → 1-v+r*(2*v-1) ≤ (1-v)*m v) :
    10*(r:ℝ)/(2*r+9) ≤ (1-v)*m v := by
  have h : (29929:ℝ) ≤ r := by exact_mod_cast hr
  have hd : 0 < 2*(r:ℝ)+9 := by positivity
  by_cases hv' : v ≤ tailE r
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm hv') (sub_nonneg.mpr hv.2.le))
    rw [tailE,le_div_iff₀ hd] at hv'
    rw [div_le_iff₀ hd]
    linarith
  · have hu := lt_of_not_ge hv'
    refine le_trans ?_ (hm' hu)
    change ((r:ℝ)+9)/(2*r+9) < v at hu
    rw [div_lt_iff₀ hd] at hu
    rw [div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left hu.le (show (0:ℝ) ≤ 2*r-1 by linarith)]

theorem right_decay (hr : 29929 ≤ r) (hv : v ∈ Ico (1/2:ℝ) 1)
    (ha : (4*v*(1-v))^r ≤ C.τ v)
    (hm : v ≤ tailE r → 10 ≤ m v)
    (hm' : tailE r < v → 1-v+r*(2*v-1) ≤ (1-v)*m v) :
    scaleB C m 1 v ≤ (2+9/(r:ℝ))/10 ∧ ratio C v / C.h v ≤ 2 := by
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hv.1],hv.2⟩
  have hv0 := hv'.1
  have hh := C.hpos (Ioo_subset_Icc_self hv')
  have hh' := C.above _ hv'
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hb : ratio C v ≤ 1 := (div_le_one (C.budget _ hv').1).mpr ha
  have hg := right_growth hr hv hm hm'
  have hm0 : 0 < (1-v)*m v := lt_of_lt_of_le (by positivity) hg
  refine ⟨?_,(div_le_iff₀ hh).mpr (by linarith [hv.1])⟩
  rw [scaleB,pow_one,mul_assoc (C.h v),div_le_iff₀ (by positivity)]
  calc
    _ ≤ C.h v := (mul_le_of_le_one_left hv0.le hb).trans hh'
    _ = (2+9/(r:ℝ))/10 * (C.h v*(10*r/(2*r+9))) := by field_simp
    _ ≤ _ := by gcongr

end TwoColours.Tail
