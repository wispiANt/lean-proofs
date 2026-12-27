module

public import CrossBiased.Limits

@[expose] public section
open Filter Topology Real
namespace CrossBiased
noncomputable section
variable {F : Filter ℕ} {t m L r s : ℕ}

theorem matched_limit (ht : 2 ≤ t) (hm : Tendsto id F atTop)
    (hp : ∀ᶠ m in F, m%2 = (t-1)%2) :
    Tendsto (fun m : ℕ => (m:ℝ)*(benchmark t m-1/4) + √(m:ℝ)*(2*coeff t))
      F (𝓝 (second t (-1) 1)) := by
  have hz : ∀ᶠ m in F, ratio id m = 1 := by
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with m h
    change 0 < m at h
    simp [ratio,ne_of_gt h]
  have h := product_limit (r := edge t) (s := fun m => edge t m+1) ht hm hm
    (tendsto_nhds_of_eventually_eq hz) (d := -1) (by
      filter_upwards [hp,hm.eventually (eventually_ge_atTop (t+1))] with m a b
      simp only [id_eq,edge] at *
      refine ⟨by omega,by omega,by omega,?_⟩
      push_cast; ring)
  refine h.congr' ?_
  filter_upwards [hz] with m he
  rw [he,one_pow,show coeff t*(1+1) = 2*coeff t by ring]
  rfl

theorem matched_first (ht : 2 ≤ t) (hm : Tendsto id F atTop)
    (hp : ∀ᶠ m in F, m%2 = (t-1)%2) :
    Tendsto (fun m : ℕ => √(m:ℝ)*(benchmark t m-1/4)) F (𝓝 (-(2*coeff t))) :=
  first_of_second hm tendsto_const_nhds (matched_limit ht hm hp)

theorem threshold_mono {p : ℝ} (hp : 0 < p) (hp' : p < 1) (h : r ≤ s) :
    tail L p s ≤ tail L p r := by
  apply Finset.sum_le_sum
  intro i hi
  have u := bin_pos' hp hp' (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  split_ifs <;> first | exact u.le | exact le_rfl | omega

theorem median_half (L : ℕ) : tail L (1/2) ((L+2)/2) ≤ 1/2 := by
  have e := tail_reflect (show (L+2)/2 ≤ L+1 by omega)
  have f := threshold_mono (L := L) (by norm_num : (0:ℝ)<1/2) (by norm_num)
    (show L+1-(L+2)/2 ≤ (L+2)/2 by omega)
  linarith

theorem fair_strict (ht : 2 ≤ t) (h : r+s = L+t) (hr : r ≤ L) (hs : s ≤ L) :
    tail L (1/2) r*tail L (1/2) s < 1/4 := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hq : (1:ℝ)/2 < 1 := by norm_num
  have e := tail_reflect (show r ≤ L+1 by omega)
  have f := threshold_mono (L := L) hp hq (show L+1-r+1 ≤ s by omega)
  rw [split_tail (show L+1-r ≤ L by omega)] at f
  have a := bin_pos' hp hq (show L+1-r ≤ L by omega)
  have b := tail_nonneg' hp hq L r
  have c := tail_nonneg' hp hq L s
  have d : tail L (1/2) r+tail L (1/2) s < 1 := by linarith
  nlinarith [sq_nonneg (tail L (1/2) r-tail L (1/2) s)]

theorem comparison_bound (ht : 2 ≤ t) (hm : t ≤ m)
    (hr : r ≤ L) (hs : s ≤ L) {x : ℝ} (hx : rightBias t m ≤ x) (hx' : x < 1) :
    tail L (leftBias t m) r*tail L (rightBias t m) s ≤
      tail L x ((r+s)/2)*tail L x ((r+s+1)/2) := by
  obtain ⟨a,b,c⟩ := bias_order ht hm
  have e := b.le.trans hx
  exact (mul_le_mul (tail_mono' a hx' e L r) (tail_mono' (a.trans b) hx' hx L s)
    (tail_nonneg' (a.trans b) (by linarith) ..) (tail_nonneg' (a.trans_le e) hx' ..)).trans
      (balance_equal (a.trans_le e) hx' hr hs)

theorem large_length {D : ℝ} (hd : 1 ≤ D) (ht : 2 ≤ t) (hm : t ≤ m)
    (h : r+s = L+t) (hr : r ≤ L) (hs : s ≤ L)
    (hZ : 4*D ≤ √(L:ℝ)/√(m:ℝ)) (hK : 16*(1+2*D*√(L:ℝ)/√(m:ℝ))^2 ≤ L) :
    √(m:ℝ)*(tail L (leftBias t m) r*tail L (rightBias t m) s-1/4) ≤ -D*c₀/4 := by
  have hdp : 0 < D := by linarith
  have hp : 0 < m := by omega
  have hl : 0 < L := by omega
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have a : 0 < √(L:ℝ) := by positivity
  have b : 0 < √(m:ℝ) := by positivity
  let x := 1/2-D/(√(L:ℝ)*√(m:ℝ))
  have hx : rightBias t m ≤ x := by
    unfold rightBias bias x
    apply sub_le_sub_left
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [le_div_iff₀ b] at hZ
    have u := mul_le_mul_of_nonneg_right hZ b.le
    rw [mul_assoc,←sq,Real.sq_sqrt (by positivity)] at u
    linarith only [u,mul_le_mul_of_nonneg_right ht' (mul_pos a b).le]
  have hx' : x < 1/2 := sub_lt_self _ (by positivity)
  have hx₀ := (bias_order ht hm).1.trans_le ((bias_order ht hm).2.1.le.trans hx)
  let k := (L+2)/2
  have hk : k ≤ L := by unfold k; omega
  have he : (L:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show L ≤ 2*k by unfold k; omega)
  have he' : 2*(k:ℝ) ≤ L+2 := by exact_mod_cast (show 2*k ≤ L+2 by unfold k; omega)
  obtain ⟨u,⟨u₀,u₁⟩,e⟩ := tail_slope hk hx₀ (by norm_num : (1:ℝ)/2 < 1) hx'
  let K := 1+2*D*√(L:ℝ)/√(m:ℝ)
  change 16*K^2 ≤ (L:ℝ) at hK
  have h2 : 2 ≤ K := by
    by_cases le : 1 ≤ 2*D*√(L:ℝ)/√(m:ℝ)
    · unfold K; linarith
    have w := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 2*D by positivity)
    rw [←mul_div_assoc] at w
    nlinarith
  have hu : (L:ℝ)*(1-2*u) ≤ K := by
    apply le_trans (mul_le_mul_of_nonneg_left (show 1-2*u ≤ 1-2*x by linarith)
      (Nat.cast_nonneg (α := ℝ) L))
    have eq : (L:ℝ)*(1-2*x) = K-1 := by
      unfold x K
      field_simp
      nlinarith only [congrArg (fun z : ℝ => 2*D*z) (Real.sq_sqrt (Nat.cast_nonneg L))]
    linarith
  have hc := atom_close hk (show |2*(k:ℝ)-L| ≤ K by rw [abs_le]; constructor <;> linarith)
    (hx₀.trans u₀).le u₁.le hu (by nlinarith)
  have hlow : c₀/2 ≤ √(L:ℝ)*bin L u k := by
    apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ) by positivity)
    linarith only [hc,mul_le_mul_of_nonneg_left (neg_le_abs (√(L:ℝ)*bin L u k-c₀))
      (Nat.cast_nonneg (α := ℝ) L),
      mul_le_mul_of_nonneg_right (show 2+3*K^2 ≤ (L:ℝ)/2 by nlinarith) cpos.le]
  have hu₀ := hx₀.trans u₀
  have hd' : √(L:ℝ)*(c₀/2) ≤ k*bin L u k/u := by
    rw [le_div_iff₀ hu₀]
    have e' := mul_le_mul_of_nonneg_left hlow a.le
    rw [←mul_assoc,←sq,Real.sq_sqrt (by positivity)] at e'
    linarith only [e',mul_le_mul_of_nonneg_left u₁.le (show 0 ≤ √(L:ℝ)*(c₀/2) by
      have := cpos; positivity),mul_le_mul_of_nonneg_right he (bin_pos' hu₀ (by linarith) hk).le]
  have hslope : D*(c₀/2) ≤ √(m:ℝ)*(tail L (1/2) k-tail L x k) := by
    rw [e,show 1/2-x = D/(√(L:ℝ)*√(m:ℝ)) by unfold x; ring]
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd'
      (show 0 ≤ D/(√(L:ℝ)*√(m:ℝ)) by positivity)) b.le)
    exact le_of_eq (by field_simp)
  have hx₁ : x < 1 := by linarith
  have f := comparison_bound ht hm hr hs hx hx₁
  have g := threshold_mono (L := L) hx₀ hx₁ (show k ≤ (r+s)/2 by unfold k; omega)
  have j := threshold_mono (L := L) hx₀ hx₁ (show k ≤ (r+s+1)/2 by unfold k; omega)
  have v := (tail_mono' hx₀ (by norm_num) hx'.le L k).trans (median_half L)
  have w := f.trans (mul_le_mul g (j.trans v) (tail_nonneg' hx₀ hx₁ ..) (tail_nonneg' hx₀ hx₁ ..))
  linarith only [hslope,mul_le_mul_of_nonneg_left w b.le,
    mul_le_mul_of_nonneg_left (median_half L) b.le,show k = (L+2)/2 from rfl]
end
end CrossBiased
