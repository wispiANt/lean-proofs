module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter Topology
namespace WindowMerge

private theorem scale_sqrt (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ D : ℝ in atTop, ∀ l l₁ l₂ : ℝ, γ*D ≤ l → γ*D ≤ l₁ → γ*D ≤ l₂ →
      let ε := Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12)
      D^3*Real.sqrt ε ≤ 1/1000 := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 (γ/12) (by positivity)
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/3000000)] with D hD
  intro l l₁ l₂ h₀ h₁ h₂ ε
  have he (t : ℝ) (h : γ*D ≤ t) : Real.exp (-t/12) ≤ Real.exp (-(γ/12)*D) :=
    Real.exp_le_exp.mpr (by linarith)
  have hε : ε ≤ 3*Real.exp (-(γ/12)*D) := by
    unfold ε
    linarith only [he l h₀,he l₁ h₁,he l₂ h₂]
  have hε₀ : 0 ≤ ε := by unfold ε; positivity
  change D^(6:ℝ)*Real.exp (-(γ/12)*D) < _ at hD
  rw [Real.rpow_ofNat] at hD
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,Real.sq_sqrt hε₀,← pow_mul]
  linarith only [hD,mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ D^6)]

set_option maxHeartbeats 650000 in
open Filter Topology in
theorem merge_error_scales (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ D : ℝ in atTop, ∀ l l₁ l₂ ρ : ℝ,
      γ*D ≤ l → γ*D ≤ l₁ → γ*D ≤ l₂ → ρ ≤ 1 →
      let ε := Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12)
      let e := 3*ε+2*ρ*Real.sqrt ε
      ∀ H p : ℝ, 0 ≤ H → H ≤ D → 2 ≤ p → p ≤ 3 →
        ε*H ≤ 1/(2*D) ∧
        4*H^2*ε+(2*p*H^p*ε)^(2/p)/100 ≤ 1 ∧
        4*p*(p-1)*(2*H)^(p-2)*e*H^2 ≤ 1 := by
  filter_upwards [scale_sqrt γ hγ,eventually_ge_atTop (1:ℝ)] with D h hD
  intro l l₁ l₂ ρ h₀ h₁ h₂ hρ ε e H p hH hHD hp hp'
  have hD₀ : 0 < D := by linarith
  have hp₀ : 0 < p := by linarith
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hs : D^3*Real.sqrt ε ≤ 1/1000 := h _ _ _ h₀ h₁ h₂
  have hs' : Real.sqrt ε ≤ 1 := (le_mul_of_one_le_left (Real.sqrt_nonneg _)
    (one_le_pow₀ hD (n := 3))).trans (hs.trans (by norm_num))
  have he : ε ≤ Real.sqrt ε := by nlinarith [Real.sq_sqrt hε,Real.sqrt_nonneg ε]
  have hε' := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ D^3)).trans hs
  have h₂₃ : D^2 ≤ D^3 := pow_le_pow_right₀ hD (by decide)
  have hH₂ : H^2 ≤ D^2 := pow_le_pow_left₀ hH hHD 2
  have hH₃ : H^p ≤ D^3 := (Real.rpow_le_rpow hH hHD hp₀.le).trans
    ((Real.rpow_le_rpow_of_exponent_le hD hp').trans_eq (by rw [Real.rpow_ofNat]))
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have hHD' : H*D ≤ D^3 := (by nlinarith : H*D ≤ D^2).trans h₂₃
    linarith only [hε',mul_le_mul_of_nonneg_right hHD' hε]
  · have hvs : H^2*ε ≤ 1/1000 :=
      (mul_le_mul_of_nonneg_right (hH₂.trans h₂₃) hε).trans hε'
    have hps : 2*p*H^p*ε ≤ 1 := by
      have h' := mul_le_mul (show 2*p ≤ 6 by linarith) hH₃ (by positivity) (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right h' hε,hε']
    have hpow := Real.rpow_le_one (by positivity : 0 ≤ 2*p*H^p*ε) hps
      (by positivity : 0 ≤ 2/p)
    linarith
  have he' : e ≤ 5*Real.sqrt ε := by
    unfold e
    linarith [mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg ε)]
  have hpow : (2*H)^(p-2) ≤ 2*D :=
    (Real.rpow_le_rpow (by positivity) (by linarith : 2*H ≤ 2*D) (by linarith : 0 ≤ p-2)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2*D)
        (by linarith : p-2 ≤ 1)).trans_eq (Real.rpow_one _))
  have hp₁ : 0 ≤ p-1 := by linarith
  have hp₂ : 4*p*(p-1) ≤ 24 := by nlinarith
  calc
    _ ≤ 4*p*(p-1)*(2*H)^(p-2)*(5*Real.sqrt ε)*H^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by positivity)) (by positivity)
    _ ≤ 24*(2*D)*(5*Real.sqrt ε)*D^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hp₂ hpow (by positivity) (by norm_num))
        (by positivity)) hH₂ (by positivity) (by positivity)
    _ ≤ 1 := by linarith only [hs]
open Filter Topology in
theorem merge_coefficient_scales (h K C : ℝ) (hh : 2 < h) (hh' : h < 17/8)
    (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ κ τ H m R ρ : ℝ,
      τ*R = t → 0 ≤ τ → 0 ≤ κ → 0 ≤ H → 0 < m → 0 ≤ R →
      κ ≤ K/m → H ≤ C*m*R → ρ ≤ 1 →
      let k := 320*κ*τ
      let p : ℝ := 17/8
      let coeff (u : ℝ) := 16*(u-1)*Real.sqrt (2*ρ)+8*k*(H/(u^(1/p)*(1-(u-1)/(p-1))^(1-1/p)))
      let B := if ρ ≤ 1/2097152 then (0:ℝ) else 64
      coeff 2 ≤ 1/16+B ∧ coeff h ≤ 1/16+B ∧ k*(2+4/(h-2))^2*H ≤ 1/16 := by
  let p : ℝ := 17/8
  let D (u : ℝ) := u^(1/p)*(1-(u-1)/(p-1))^(1-1/p)
  have hD (u : ℝ) (hu : 2 ≤ u) (hu' : u < p) : 0 < D u := by
    have hp : 1 < p := by unfold p; norm_num
    have h₁ : 0 < u := by linarith
    have h₂ : 0 < 1-(u-1)/(p-1) := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
    unfold D; positivity
  let L (t : ℝ) := 320*K*C*t
  have hl (u : ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), 8*L t/D u ≤ 1/32 := by
    have ht : Continuous (fun t => 8*L t/D u) := by unfold L; fun_prop
    exact ((ht.tendsto 0).eventually_lt_const (show 8*L 0/D u < 1/32 by simp [L])).mono
      (fun _ h => h.le)
  have ha : ∀ᶠ t in 𝓝 (0:ℝ), L t*(2+4/(h-2))^2 ≤ 1/16 := by
    have ht : Continuous (fun t => L t*(2+4/(h-2))^2) := by unfold L; fun_prop
    exact ((ht.tendsto 0).eventually_lt_const (show L 0*(2+4/(h-2))^2 < 1/16 by simp [L])).mono
      (fun _ h => h.le)
  filter_upwards [hl 2,hl h,ha] with t h₂ hh₀ hη
  intro κ τ H m R ρ ht hτ hκ hH hm hR hk hH' hρ k p' coeff B
  have hprod : k*H ≤ L t := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 320)) hτ) hH' hH (by positivity)).trans_eq ?_
    unfold L
    rw [← ht]; field_simp
  have hu (u : ℝ) (hu : 2 ≤ u) (hu' : u < p) (hu₀ : 8*L t/D u ≤ 1/32) :
      coeff u ≤ 1/16+B := by
    have hs : 16*(u-1)*Real.sqrt (2*ρ) ≤ 1/32+B := by
      have hp : p < 3 := by unfold p; norm_num
      have hsq := Real.sqrt_nonneg (2*ρ)
      unfold B
      split_ifs with h
      · have hr : Real.sqrt (2*ρ) ≤ 1/1024 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
        nlinarith
      have hr : Real.sqrt (2*ρ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
      nlinarith
    have hj : 8*k*(H/D u) ≤ 1/32 := by
      rw [← mul_div_assoc, mul_assoc]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num))
        (hD u hu hu').le).trans hu₀
    change 16*(u-1)*Real.sqrt (2*ρ)+8*k*(H/D u) ≤ _
    linarith only [hs,hj]
  refine ⟨hu 2 le_rfl (by unfold p; norm_num) h₂,hu h hh.le hh' hh₀,?_⟩
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hprod (sq_nonneg _)).trans hη
theorem enlarged_pool_correlation (A B N : ℕ) (m r d : ℝ)
    (hm : 0 < m) (hr : 0 < r) (hd : 0 < d) (hN : (N:ℝ) = r*d)
    (hsize : 5*m ≤ 3*r) (henlarge : (A:ℝ)+B ≤ (6/5)*m*d) :
    let ρ := Real.sqrt (((A:ℝ)/(N-B:ℕ))*((B:ℝ)/(N-A:ℕ)))
    ρ ≤ min 1 (5*m/r) := by
  intro ρ
  have ht : (A:ℝ)+B ≤ 18/25*(N:ℝ) := by
    rw [hN]; nlinarith
  have hn : 0 < (N:ℝ) := by rw [hN]; positivity
  have ha : (A:ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) B]
  have hb : (B:ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) A]
  have hnA : (0:ℝ) < N-A := by linarith
  have hnB : (0:ℝ) < N-B := by linarith
  have hratio (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ (A:ℝ)+B) :
      x/(N-y) ≤ min 1 (5*m/r) := by
    have hd' : 0 < (N:ℝ)-y := by linarith
    refine le_min ((div_le_one hd').mpr (by linarith)) ((div_le_div_iff₀ hd' hr).mpr ?_)
    have h₁ : x*r ≤ (6/5*m*d)*r := mul_le_mul_of_nonneg_right (by linarith) hr.le
    have h₂ : 5*m*(7/25*(N:ℝ)) ≤ 5*m*((N:ℝ)-y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hN] at h₂
    rw [hN]
    nlinarith [show 0 ≤ m*d*r by positivity]
  unfold ρ
  rw [Nat.cast_sub (by exact_mod_cast hb.le : B ≤ N),Nat.cast_sub (by exact_mod_cast ha.le : A ≤ N)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by
    rw [sq]
    exact mul_le_mul (hratio A B (by positivity) (by positivity) le_rfl)
      (hratio B A (by positivity) (by positivity) (by linarith)) (by positivity) (by positivity)⟩
open Filter Topology in
theorem uniform_merge_scales (h C γ : ℝ) (hh : 2 < h) (hh' : h < 17/8)
    (hC : 0 < C) (hγ : 0 < γ)
    (τ R d : ℕ → ℝ) (hτ : ∀ n, 0 ≤ τ n) (hR : ∀ n, 0 ≤ R n)
    (hd : Tendsto d atTop atTop)
    (ht : Tendsto (fun n => τ n*R n) atTop (𝓝 0))
    (hR' : Tendsto (fun n => R n/d n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ (m r l l₁ l₂ H : ℝ) (A B N : ℕ),
      1 ≤ m → 5*m ≤ 3*r → (N:ℝ) = r*d n →
      (A:ℝ)+B ≤ (6/5)*m*d n → γ*(m*d n) ≤ l → γ*(m*d n) ≤ l₁ → γ*(m*d n) ≤ l₂ →
      0 ≤ H → H ≤ C*m*R n →
      let ρ := Real.sqrt (((A:ℝ)/(N-B:ℕ))*((B:ℝ)/(N-A:ℕ)))
      let ε := Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12)
      let e := 3*ε+2*ρ*Real.sqrt ε
      let k := 320*(d n/l)*τ n
      let p : ℝ := 17/8
      let coeff (u : ℝ) := 16*(u-1)*Real.sqrt (2*ρ)+8*k*(H/(u^(1/p)*(1-(u-1)/(p-1))^(1-1/p)))
      let loss (u : ℝ) := 4*u*(u-1)*(2*H)^(u-2)*e*H^2
      let extra := if r ≤ 10485760*m then (64:ℝ) else 0
      coeff 2 ≤ 1/16+extra ∧ coeff h ≤ 1/16+extra ∧ k*(2+4/(h-2))^2*H ≤ 1/16 ∧
      loss 2 ≤ 1 ∧ loss h ≤ 1 ∧
      ∀ w ∈ Set.Icc 0 H, ε*w ≤ 1/(2*(m*d n)) ∧
        4*w^2*ε+(2*h*w^h*ε)^(2/h)/100 ≤ 1 := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 (merge_error_scales γ hγ)
  filter_upwards [hd.eventually (eventually_ge_atTop D),hd.eventually (eventually_gt_atTop 0),
    ht.eventually (merge_coefficient_scales h (1/γ) C hh hh' (by positivity) hC.le),
    hR'.eventually_lt_const (show (0:ℝ) < 1/C by positivity)] with n hdn hd₀ hk hratio
  intro m r l l₁ l₂ H A B N hm hsize hN ha hl hl₁ hl₂ hH hHR ρ ε e k p coeff loss extra
  have hm' : 0 < m := by linarith
  have hr : 0 < r := by linarith
  have hl' : 0 < l := (show 0 < γ*(m*d n) by positivity).trans_le hl
  have hκ : d n/l ≤ (1/γ)/m := by
    rw [div_div,div_le_div_iff₀ hl' (by positivity)]
    linarith
  have hρ : ρ ≤ min 1 (5*m/r) := enlarged_pool_correlation A B N m r (d n) hm' hr hd₀ hN hsize ha
  have hρ₁ := hρ.trans (min_le_left _ _)
  have hH' : H ≤ m*d n := by
    have he := (div_lt_div_iff₀ hd₀ hC).mp hratio
    nlinarith [mul_le_mul_of_nonneg_left he.le hm'.le]
  have hb : (if ρ ≤ 1/2097152 then (0:ℝ) else 64) ≤ extra := by
    unfold extra
    by_cases hrm : r ≤ 10485760*m
    · rw [if_pos hrm]; split <;> norm_num
    have hsmall : ρ ≤ 1/2097152 := (hρ.trans (min_le_right _ _)).trans ((div_le_iff₀ hr).mpr (by linarith))
    rw [if_neg hrm,if_pos hsmall]
  obtain ⟨h₁,h₂,h₃⟩ := hk (d n/l) (τ n) H m (R n) ρ rfl (hτ n) (by positivity)
    hH hm' (hR n) hκ hHR hρ₁
  have hs := hD (m*d n) (hdn.trans (le_mul_of_one_le_left hd₀.le hm)) l l₁ l₂ ρ hl hl₁ hl₂ hρ₁
  exact ⟨h₁.trans (add_le_add le_rfl hb),h₂.trans (add_le_add le_rfl hb),h₃,
    (hs H 2 hH hH' le_rfl (by norm_num)).2.2,(hs H h hH hH' hh.le (by linarith)).2.2,
    fun w hw => ⟨(hs w h hw.1 (hw.2.trans hH') hh.le (by linarith)).1,
      (hs w h hw.1 (hw.2.trans hH') hh.le (by linarith)).2.1⟩⟩
end WindowMerge
