module

public import EF.RankData

@[expose] public section
namespace EF.Weighted
open ThreeWise.General (width scale scale_pos base base_ge scale_bound scale_succ scale_twelve)
variable {q α R : ℝ} {n k r : ℕ}

theorem base_eighth (hr : 4 ≤ r) : 1/8 ≤ base r ^ (r-1) := by
  by_cases h : r < 7
  · have : r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num [base,width,scale]
  have aux (m : ℕ) (hm : 7 ≤ m) : 4*((m-1:ℕ):ℝ)*width m ≤ 3*scale m := by
    induction m,hm using Nat.le_induction with
    | base => norm_num [width,scale]
    | succ m hm ih =>
      rw [scale_succ (by omega),Nat.add_sub_cancel]
      unfold width at *
      simp only [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_one] at ih ⊢
      have hh : (7:ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  have b := one_add_mul_sub_le_pow (a := base r) (by linarith [base_ge hr]) (r-1)
  have h3 : ((r-1:ℕ):ℝ) * ((width r:ℝ)/scale r) ≤ 3/4 := by
    rw [← mul_div_assoc,div_le_iff₀ (scale_pos _)]
    linarith [aux r (by omega)]
  unfold base at *
  linarith

private theorem bernoulli_cap {m : ℕ} (hm : 0 < m) :
    (1+1/(3*(m:ℝ)))^m ≤ 3/2 := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  let x := 1+1/(3*(m:ℝ))
  have hx : 0 < x := by unfold x; positivity
  have hb := one_add_mul_sub_le_pow (a := x⁻¹)
    (show (-1:ℝ) ≤ x⁻¹ by linarith [inv_pos.mpr hx]) m
  have aux : 2/3 ≤ 1+(m:ℝ)*(x⁻¹-1) := by
    unfold x
    field_simp
    linarith
  have he := aux.trans hb
  rw [inv_pow,le_inv_comm₀ (by norm_num) (by positivity)] at he
  norm_num at he
  exact he

theorem RankData.four (H : RankData r n k q α R) (hr : 4 ≤ r) :
    (scale r-1)*k ≤ (n:ℝ) ∧ 0.875*scale r*q*k ≤ (n:ℝ) ∧ (1+q^3)*k < (n:ℝ) := by
  have hw := H.hw
  have hq : 0 < q := by linarith
  have hk : (2:ℝ) ≤ k := by exact_mod_cast H.hk
  have hn := H.hn
  have h6 : 6*k < n := (Nat.mul_le_mul_right k (by unfold width;omega : 6 ≤ width r)).trans_lt hn
  have hn' : 6*(k:ℝ)+1 ≤ n := by exact_mod_cast h6
  have ng : (12:ℝ) ≤ n-2*(k:ℝ)+3 := by linarith
  have r8 : R ≤ 8 := by
    have e : 1-width r*(1/scale r) = base r := by unfold base;ring
    have hb := H.cap (1/scale r) (by intro;omega)
      (by intro;rw [mul_one_div,div_self (scale_pos r).ne'])
      (by rw [e]; linarith [base_ge hr])
    rw [e,div_pow,one_pow] at hb
    exact hb.trans ((div_le_iff₀ (by linarith [base_eighth hr])).mpr (by linarith [base_eighth hr]))
  have init := H.lower' (by omega) (c := 1/3) (by
    linarith only [r8,ng,mul_le_mul_of_nonneg_right hw (show 0 ≤ (n:ℝ)-2*k+3 by linarith)])
  have sm := H.small.2 hr
  have L := scale_twelve hr
  have hp := scale_pos r
  have np : (0:ℝ) < n := by linarith
  have hl : scale r*q*α < 1 := sm.2.1
  have low (c : ℝ) (hc : c*k ≤ α*n) : c*scale r*q*k < (n:ℝ) := by
    linarith only [mul_lt_mul_of_pos_right hl np,mul_le_mul_of_nonneg_left hc (mul_pos hp hq).le]
  have hx : 4*q*k < (n:ℝ) := by
    linarith only [low _ init,mul_le_mul_of_nonneg_right L (show 0 ≤ q*k by positivity)]
  let x := (k:ℝ)/(n-k:ℝ)
  have dp : 0 < (n:ℝ)-k := by linarith
  have xp : 0 < x := div_pos (by linarith) dp
  have xe : x*((n:ℝ)-k) = k := div_mul_cancel₀ _ dp.ne'
  have xq : q*x < 1/3 := by
    apply lt_of_mul_lt_mul_right _ dp.le
    linarith only [hx,xe,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) k),
      congrArg (fun z : ℝ => q*z) xe]
  have rv := H.extra (n-k:ℝ) (x^2) x (by linarith) dp (sq_nonneg _)
    (by rw [← mul_pow,xe];nlinarith) xp.le xe.ge (by linarith)
  let m := r-1
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by unfold m;omega)
  have hm : 3 ≤ (m:ℝ) := by exact_mod_cast (show 3 ≤ m by unfold m;omega)
  have hh : 2*(m:ℝ)*k < n := by exact_mod_cast hn
  have xm : 3*(m:ℝ)*x ≤ 2 := by
    apply le_of_mul_le_mul_right _ dp
    linarith only [hh,congrArg (fun z : ℝ => (m:ℝ)*z) xe,
      mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) k)]
  have b : q*x^2/(1-q*x) ≤ 1/(3*(m:ℝ)) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith only [xq,mul_le_mul_of_nonneg_left xm (mul_pos hq xp).le]
  have r15 : R ≤ 3/2 := rv.trans ((pow_le_pow_left₀
    (add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith)))
    (add_le_add_right b 1) _).trans (bernoulli_cap (by omega)))
  have best := H.lower (by omega) (c := q-1/8) (by linarith)
  have mid := H.lower' (by omega) (c := 0.875) (by
    linarith only [r15,ng,mul_le_mul_of_nonneg_right hw (show 0 ≤ (n:ℝ)-2*k+3 by linarith)])
  have big := low _ mid
  refine ⟨?_,big.le,?_⟩
  · have size : 1.5*scale r ≤ (n:ℝ)-2*k+3 := by
      have hl' : 0.875*scale r*k ≤ (n:ℝ) := by
        linarith only [big,mul_le_mul_of_nonneg_right hw (mul_pos hp (by linarith : 0 < (k:ℝ))).le]
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ 0.875*scale r-2 by linarith)]
    have aux := H.lower' (by omega) (c := 1-1/scale r) (by
      rw [sub_sub_cancel,mul_one_div,div_mul_eq_mul_div,le_div_iff₀ hp]
      linarith only [size,mul_le_mul_of_nonneg_right hw (show 0 ≤ (n:ℝ)-2*k+3 by linarith),
        mul_le_mul_of_nonneg_right r15 hp.le])
    have b' := low _ aux
    rw [show (1-1/scale r)*scale r = scale r-1 by field_simp] at b'
    linarith only [b',mul_le_mul_of_nonneg_right hw
      (mul_nonneg (show 0 ≤ scale r-1 by linarith) (Nat.cast_nonneg (α := ℝ) k))]
  apply lt_of_mul_lt_mul_left _ hq.le
  have b' : q*(1+q^3) ≤ (1+q)^3*(q-1/8) := by
    linarith only [hw,mul_le_mul_of_nonneg_right hw hq.le,mul_le_mul_of_nonneg_right hw (sq_nonneg q),sq_nonneg q]
  linarith only [mul_le_mul_of_nonneg_right b' (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left best (show 0 ≤ (1+q)^3 by positivity),
    mul_lt_mul_of_pos_right sm.2.2 (mul_pos hq np)]
end EF.Weighted
