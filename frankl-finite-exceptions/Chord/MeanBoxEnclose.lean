module

public import Chord.MeanBoxCorner
public import Chord.MeanBoxTestSound
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! The integers made by `finish` enclose the kernel on the whole box. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

private theorem c (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
private theorem hH : (0 : ℝ) < 1048576 := by norm_num
private theorem hQ : (0 : ℝ) < 2147483648 := by norm_num

theorem min'_eq (x y : ℕ) : min' x y = min x y := by
  unfold min'; cases h : Nat.ble x y
  · exact (min_eq_right (le_of_not_ge fun h' => by simp [Nat.ble_eq_true_of_le h'] at h)).symm
  · exact (min_eq_left (Nat.le_of_ble_eq_true h)).symm
theorem max'_eq (x y : ℕ) : max' x y = max x y := by
  unfold max'; cases h : Nat.ble x y
  · exact (max_eq_left (le_of_not_ge fun h' => by simp [Nat.ble_eq_true_of_le h'] at h)).symm
  · exact (max_eq_right (Nat.le_of_ble_eq_true h)).symm

theorem Y_mono {a b : ℝ} (h : a ≤ b) : Y a ≤ Y b :=
  sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) 1
theorem Y_nonneg {a : ℝ} (h : 0 ≤ a) : 0 ≤ Y a := by have := Y_mono h; simpa [Y] using this
theorem Y_large {a : ℝ} (h : 1/1024 ≤ a) : 1/2048 ≤ Y a := by
  refine le_trans ?_ (Y_mono h)
  have := Real.add_one_le_exp (1/1024 : ℝ)
  have e : Real.exp (1/1024)*Real.exp (-(1/1024)) = 1 := by rw [← Real.exp_add]; simp
  unfold Y; nlinarith [Real.exp_pos (-(1/1024) : ℝ)]

noncomputable def grow (a u : ℝ) : ℝ := a*Real.exp u*N₀ a u

theorem grow_eq {a : ℝ} (ha : 0 < a) (u : ℝ) : grow a u = a*ratio a u*Y a*Real.exp u := by
  rw [grow,ratio]; have := (Y_pos ha).ne'; field_simp

theorem quot_le {n d : ℕ} {x y : ℝ} (hd : 0 < y) (hn : (n : ℝ) ≤ 1048576*x*y) (hx : 0 ≤ x) (h : y ≤ d) :
    ((n/d : ℕ) : ℝ) ≤ 1048576*x := by
  have hd' : (0 : ℝ) < d := hd.trans_le h
  refine (fl n d).trans ((div_le_iff₀ hd').mpr (hn.trans ?_))
  exact mul_le_mul_of_nonneg_left h (mul_nonneg hH.le hx)

theorem le_quot {n d : ℕ} {x y : ℝ} (hd : 0 < d) (hn : 1048576*x*y ≤ n) (hx : 0 ≤ x) (h : (d : ℝ) ≤ y) :
    1048576*x ≤ ((Nat.succ (n/d) : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ((le_div_iff₀ hd').mpr (le_trans ?_ hn)).trans (cl n hd)
  exact mul_le_mul_of_nonneg_left h (mul_nonneg hH.le hx)

theorem Near.lo {n : ℕ} {x : ℝ} (h : Near n x 2048) (hx : 0 ≤ x) : ((n-2048 : ℕ) : ℝ) ≤ 2147483648*x := by
  have := (abs_le.mp h).2
  have := sub_le_max (n := n) (m := 2048) (x := 2147483648*x+2048) (y := 2048) (by linarith) (by norm_num)
  rwa [add_sub_cancel_right,max_eq_left (mul_nonneg hQ.le hx)] at this
theorem Near.hi {n : ℕ} {x : ℝ} (h : Near n x 2048) : 2147483648*x ≤ ((n+2048 : ℕ) : ℝ) := by
  have := (abs_le.mp h).1; push_cast; linarith

/-- The box and the point (a,θ) in it. -/
structure InBox (a₀ a₁ th₀ th₁ : ℕ) (a θ : ℝ) : Prop where
  left : (a₀ : ℝ)/1024 ≤ a
  right : a ≤ (a₁ : ℝ)/1024
  pos : 0 < a
  low : (th₀ : ℝ)/16384 ≤ θ
  high : θ ≤ (th₁ : ℝ)/16384
  size : a₁ ≤ 16384
  size' : th₁ ≤ 16384

theorem finish_sound {a₀ a₁ th₀ th₁ N₀' N₁' Y₁ q₀ ral Rh q₁ x₀ rl p₀ : ℕ} {a θ : ℝ} {k : Bounds → Bool}
    (hb : InBox a₀ a₁ th₀ th₁ a θ)
    (hN₀ : Near N₀' (N₀ (a₁/1024) (th₀/16384*(a₀/1024))) 2048)
    (hN₁ : Near N₁' (N₁ (a₁/1024) (th₀/16384*(a₀/1024))) 2048)
    (hY : Near Y₁ (Y (a₁/1024)) 2048)
    (hq₀ : Near q₀ (Real.exp (-(th₀/16384*(a₀/1024)))) 2048)
    (hral : (ral : ℝ) ≤ 1048576*ratio a (θ*a)) (hRh : 1048576*moment a (θ*a) ≤ Rh)
    (hq₁ : ((q₁-2048 : ℕ) : ℝ) ≤ 2147483648*Real.exp (-(θ*a)))
    (hx₀ : 1048576*damp a ≤ x₀) (hrl : (rl : ℝ) ≤ 1048576*(a*ratio a (θ*a)))
    (hp₀ : (p₀ : ℝ) ≤ 1048576*Real.exp (-(th₀/16384*(a₀/1024)))*grow a (θ*a))
    (hz : a₀ = 0 → a₁ ≤ 1024)
    (h : finish a₀ a₁ th₀ th₁ N₀' N₁' Y₁ q₀ ral Rh q₁ x₀ rl p₀ k = true) :
    ∃ B, k B = true ∧ Encloses B a (ratio a (θ*a)) (moment a (θ*a)) (excess a (θ*a)) (grow a (θ*a)) := by
  obtain ⟨b₀,b₁,ha,t₀,t₁,hA₁,hT₁⟩ := hb
  have ha₁ : (0 : ℝ) < a₁ := by linarith
  have ha₁n : 0 < a₁ := by exact_mod_cast ha₁
  have hA : (0 : ℝ) < a₁/1024 := by positivity
  have hθ : 0 ≤ θ := (div_nonneg (c th₀) (by norm_num)).trans t₀
  have hu : 0 ≤ θ*a := mul_nonneg hθ ha.le
  set u₀ : ℝ := th₀/16384*(a₀/1024) with hu₀
  have hu₀' : 0 ≤ u₀ := by positivity
  have huu : u₀ ≤ θ*a := mul_le_mul t₀ b₀ (by positivity) hθ
  have hra := ratio_pos ha (θ*a); have hR := moment_pos ha (θ*a)
  have hYa : (0 : ℝ) < Y (a₁/1024) := Y_pos hA
  have hYl : 1/2048 ≤ Y (a₁/1024) := Y_large (by
    have : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha₁n
    linarith)
  -- ratio and moment at the far corner
  have hrah : 1048576*ratio a (θ*a) ≤ ((Nat.succ ((N₀'+2048)*1048576/(Y₁-2048)) : ℕ) : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (ratio_mono ha b₁ huu) hH.le).trans ?_
    have hd : 0 < Y₁-2048 := by
      have h₁ := (abs_le.mp hY).1
      have : (2048 : ℝ) < Y₁ := by linarith
      exact Nat.sub_pos_of_lt (by exact_mod_cast this)
    refine le_quot (y := 2147483648*Y (a₁/1024)) hd ?_ (ratio_pos hA _).le (hY.lo hYa.le)
    have e : ratio (a₁/1024) u₀*Y (a₁/1024) = N₀ (a₁/1024) u₀ := div_mul_cancel₀ _ hYa.ne'
    have := hN₀.hi; rw [Nat.cast_mul]
    calc _ = 2147483648*N₀ (a₁/1024) u₀*1048576 := by rw [← e]; ring
      _ ≤ _ := by exact mul_le_mul_of_nonneg_right this (by norm_num)
  have hRl : (((N₁'-2048)*1048576/(N₀'+2048) : ℕ) : ℝ) ≤ 1048576*moment a (θ*a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (moment_mono ha b₁ huu) hH.le)
    have hp := N₀_pos hA u₀
    refine quot_le (y := 2147483648*N₀ (a₁/1024) u₀) (mul_pos hQ hp) ?_ (moment_pos hA _).le hN₀.hi
    have e : moment (a₁/1024) u₀*N₀ (a₁/1024) u₀ = N₁ (a₁/1024) u₀ := div_mul_cancel₀ _ hp.ne'
    have := hN₁.lo (N₁_pos hA u₀).le; rw [Nat.cast_mul]
    calc _ ≤ 2147483648*N₁ (a₁/1024) u₀*1048576 := by exact mul_le_mul_of_nonneg_right this (by norm_num)
      _ = _ := by rw [← e]; ring
  set rah := Nat.succ ((N₀'+2048)*1048576/(Y₁-2048)) with hrahd
  set Rl := (N₁'-2048)*1048576/(N₀'+2048)
  -- excess
  have hx₁ : ((a₁*(2147483648-(Y₁+2048))*1024/(Y₁+2048) : ℕ) : ℝ) ≤ 1048576*damp a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (damp_anti ha b₁) hH.le)
    refine quot_le (y := 2147483648*Y (a₁/1024)) (mul_pos hQ hYa) ?_ (damp_pos hA).le hY.hi
    have e : damp (a₁/1024)*Y (a₁/1024) = a₁/1024*Real.exp (-(a₁/1024)) := div_mul_cancel₀ _ hYa.ne'
    have h₁ : ((2147483648-(Y₁+2048) : ℕ) : ℝ) ≤ 2147483648*Real.exp (-(a₁/1024)) := by
      have := sub_le_max (n := 2147483648) (x := 2147483648) (by norm_num) hY.hi
      rwa [show (2147483648 : ℝ)-2147483648*Y (a₁/1024) = 2147483648*Real.exp (-(a₁/1024)) by unfold Y; ring,
        max_eq_left (mul_pos hQ (Real.exp_pos _)).le] at this
    rw [Nat.cast_mul,Nat.cast_mul]
    calc _ ≤ (a₁ : ℝ)*(2147483648*Real.exp (-(a₁/1024)))*1024 := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ ha₁.le) (by norm_num)
      _ = _ := by linear_combination (-1048576*2147483648 : ℝ)*e
  have hkl : ((ral*(a₁*(2147483648-(Y₁+2048))*1024/(Y₁+2048))/1048576 : ℕ) : ℝ) ≤ 1048576*excess a (θ*a) := by
    refine (fl _ _).trans ?_
    rw [Nat.cast_mul]
    have := mul_le_mul hral hx₁ (c _) (mul_pos hH hra).le
    rw [div_le_iff₀ (by norm_num)]; refine this.trans_eq ?_; rw [excess]; push_cast; ring
  have hkh : 1048576*excess a (θ*a) ≤ ((min 524288 (Nat.succ (rah*x₀/1048576)) : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    refine le_min ?_ (le_trans ?_ (cl _ (by norm_num)))
    · have := excess_le_half ha hu; push_cast; linarith
    · rw [Nat.cast_mul]
      have := mul_le_mul hrah hx₀ (mul_pos hH (damp_pos ha)).le (c _)
      rw [le_div_iff₀ (by norm_num)]; refine le_trans (le_of_eq ?_) this; rw [excess]; push_cast; ring
  set kl := ral*(a₁*(2147483648-(Y₁+2048))*1024/(Y₁+2048))/1048576
  set kh := min 524288 (Nat.succ (rah*x₀/1048576)) with hkhd
  have hkh' : kh ≤ 524288 := min_le_left _ _
  have hrh : 1048576*(a*ratio a (θ*a)) ≤ ((Nat.succ (a₁*rah/1024) : ℕ) : ℝ) := by
    refine le_trans ?_ (cl _ (by norm_num))
    rw [le_div_iff₀ (by norm_num),Nat.cast_mul]
    have := mul_le_mul b₁ hrah (mul_pos hH hra).le (by positivity); push_cast; linarith
  -- the slope of the excess
  have hD₁ : (((524288-kh)*1024/a₁ : ℕ) : ℝ) ≤ 1048576*((1/2-excess a (θ*a))/a) := by
    refine (fl _ _).trans ?_
    rw [Nat.cast_mul,Nat.cast_sub hkh',← mul_div_assoc,div_le_div_iff₀ ha₁ ha]
    have hk : (kh : ℝ) ≤ 524288 := by exact_mod_cast hkh'
    have h₁ := mul_le_mul_of_nonneg_left b₁ (sub_nonneg.mpr hk)
    have h₂ := mul_le_mul_of_nonneg_right hkh ha₁.le
    push_cast; linarith
  have hD₂ (h0 : 0 < a₀) : 1048576*((1/2-excess a (θ*a))/a) ≤ ((Nat.succ ((524288-kl)*1024/a₀) : ℕ) : ℝ) := by
    have h0' : (0 : ℝ) < a₀ := by exact_mod_cast h0
    refine le_trans ?_ (cl _ h0)
    rw [Nat.cast_mul,← mul_div_assoc,div_le_div_iff₀ ha h0']
    have h₁ : 1048576*(1/2-excess a (θ*a)) ≤ ((524288-kl : ℕ) : ℝ) := by
      have := (le_max_left _ _).trans (max_le_sub (n := 524288) (x := 524288) (by norm_num) hkl); linarith
    have h₂ : 0 ≤ 1048576*(1/2-excess a (θ*a)) := by have := excess_le_half ha hu; linarith
    have h₃ := mul_le_mul h₁ b₀ (by positivity) (c _)
    push_cast at h₃ ⊢; linarith
  have hqe : 0 < Real.exp (-u₀) := Real.exp_pos _
  have hq₀' : 1048576*Real.exp (-u₀) ≤ ((q₀/2048+2 : ℕ) : ℝ) := by
    have h₁ := (abs_le.mp hq₀).1; have h₂ := cl q₀ (d := 2048) (by norm_num)
    push_cast at h₂ ⊢; linarith
  have hgp : 0 ≤ grow a (θ*a) := (mul_pos (mul_pos ha (Real.exp_pos _)) (N₀_pos ha _)).le
  have hp₀' : (p₀ : ℝ) ≤ ((q₀/2048+2 : ℕ) : ℝ)*grow a (θ*a) := hp₀.trans (mul_le_mul_of_nonneg_right hq₀' hgp)
  have hgah : 1048576*grow a (θ*a) ≤ ((Bool.rec (Nat.succ (rah*(Y₁+2048)/(q₁-2048))) 1152921504606846976
      (Nat.ble q₁ 2048) : ℕ) : ℝ)*a := by
    have ee : Real.exp (θ*a)*Real.exp (-(θ*a)) = 1 := by rw [← Real.exp_add]; simp
    rw [grow_eq ha]
    cases hc : Nat.ble q₁ 2048
    · have hd : 0 < q₁-2048 := Nat.sub_pos_of_lt (lt_of_not_ge fun h => by simp [Nat.ble_eq_true_of_le h] at hc)
      have h₁ : 1048576*(ratio a (θ*a)*Y a*Real.exp (θ*a)) ≤ ((Nat.succ (rah*(Y₁+2048)/(q₁-2048)) : ℕ) : ℝ) := by
        refine le_quot (y := 2147483648*Real.exp (-(θ*a))) hd ?_
          (mul_nonneg (mul_nonneg hra.le (Y_nonneg ha.le)) (Real.exp_pos _).le) hq₁
        have h₂ := mul_le_mul hrah ((mul_le_mul_of_nonneg_left (Y_mono b₁) hQ.le).trans hY.hi)
          (mul_nonneg hQ.le (Y_nonneg ha.le)) (c _)
        rw [Nat.cast_mul]; refine le_trans (le_of_eq ?_) h₂
        linear_combination (1048576*2147483648*ratio a (θ*a)*Y a)*ee
      have := mul_le_mul_of_nonneg_right h₁ ha.le
      simp only; linarith
    · have hup : θ*a ≤ 16 := by
        have h₁ : (a₁ : ℝ) ≤ 16384 := by exact_mod_cast hA₁
        have h₂ : (th₁ : ℝ) ≤ 16384 := by exact_mod_cast hT₁
        nlinarith
      have h₁ : Real.exp (θ*a) ≤ 3^16 := by
        refine (Real.exp_le_exp.mpr hup).trans ?_
        rw [show (16 : ℝ) = (16 : ℕ)*1 by norm_num,Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 16
      have h₂ : ratio a (θ*a)*Y a ≤ a/2 := by
        rw [ratio,div_mul_cancel₀ _ (Y_pos ha).ne']; exact N₀_le_half ha hu
      have h₃ : a ≤ 16 := b₁.trans (by rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast hA₁)
      have h₄ := mul_le_mul h₂ h₁ (Real.exp_pos _).le (by linarith)
      have h₅ : 1048576*(ratio a (θ*a)*Y a*Real.exp (θ*a)) ≤ 1152921504606846976 := by norm_num at h₄ ⊢; linarith
      have := mul_le_mul_of_nonneg_right h₅ ha.le
      simp only; push_cast; linarith
  have hq₀p : 0 < q₀/2048+2 := by omega
  unfold finish at h
  simp only [seq_eq,ite'_eq,min'_eq,max'_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,
    show ∀ x y, Nat.div x y = x/y from fun _ _ => rfl] at h
  split_ifs at h with hc
  · have hc' : a₁ ≤ 1024 := Nat.le_of_ble_eq_true hc
    have ha₂ : a ≤ 1 := b₁.trans (by rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast hc')
    have hθ₁ : θ ≤ 1 := t₁.trans (by rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast hT₁)
    have hs := slope_bounds ha ha₂ ⟨hθ,hθ₁⟩
    have hD₃ : (((16384+th₀)*64/6-a₁*128 : ℕ) : ℝ) ≤ 1048576*((1/2-excess a (θ*a))/a) := by
      have h₀ : (0 : ℝ) ≤ 1048576*((1/2-excess a (θ*a))/a) :=
        mul_nonneg hH.le (div_nonneg (sub_nonneg.mpr (excess_le_half ha hu)) ha.le)
      have := sub_le_max (fl ((16384+th₀)*64) 6) (le_refl ((a₁*128 : ℕ) : ℝ))
      refine this.trans (max_le ?_ h₀)
      push_cast; linarith [hs.1]
    have hD₄ : 1048576*((1/2-excess a (θ*a))/a) ≤ ((Nat.succ ((16384+th₁)*64/6+a₁*128) : ℕ) : ℝ) := by
      have := cl ((16384+th₁)*64) (d := 6) (by norm_num); push_cast at this ⊢; linarith [hs.2]
    refine ⟨_,h,hral,hrah,hRl,hRh,hrl,hrh,hkl,hkh,?_,?_,hq₀p,hp₀',hgah⟩
    · rw [Nat.cast_max]; exact max_le hD₁ hD₃
    · cases h0 : Nat.ble a₀ 0
      · have : 0 < a₀ := Nat.pos_of_ne_zero fun h => by simp [h] at h0
        simp only [Nat.cast_min]; exact le_min (hD₂ this) hD₄
      · exact hD₄
  · have h0 : 0 < a₀ := Nat.pos_of_ne_zero fun h' => hc (Nat.ble_eq_true_of_le (hz h'))
    exact ⟨_,h,hral,hrah,hRl,hRh,hrl,hrh,hkl,hkh,hD₁,hD₂ h0,hq₀p,hp₀',hgah⟩

end Chord.AnalyticKernel.MeanBox
