module

public import Chord.KBoxTailPoly
public import Chord.ChordCompactKernelInputs

@[expose] public section

/-! The two curvature estimates for a ≥ 16, with no table. -/

open Set MeasureTheory intervalIntegral

namespace Chord.AnalyticKernel.MeanBox

private theorem ii {f : ℝ → ℝ} (h : Continuous f) : IntervalIntegrable f volume 0 1 := h.intervalIntegrable _ _

/-- What the tail needs: r = a·ratio, z = 1-mr, E = e^{-a}, G = W/(V r). -/
structure TailIn (a m r z E k G p : ℝ) : Prop where
  rpos : 0 < r
  rle : r ≤ a
  hz : m*r = 1-z
  z₀ : 0 ≤ z
  z₁ : z ≤ 1
  az : a*z ≤ 16*((1+2*m)/15)*r
  E₀ : 0 ≤ E
  Ea : E*a^2 ≤ 1/2000
  hk : k*(1-E) = r*E
  k₀ : 0 ≤ k
  hG : ∀ θ, p ≤ θ*m → 1 ≤ G*(z*(1-m)+(1-z)*θ+1/100000)
  G₀ : 0 ≤ G

theorem exp_tail {a : ℝ} (ha : 16 ≤ a) : Real.exp (-a)*a^2 ≤ 1/2000 := by
  have h₁ : a/8*(27/10) ≤ Real.exp (a/8) := by
    have h := Real.add_one_le_exp (a/8-1)
    have e : Real.exp (a/8) = Real.exp (a/8-1)*Real.exp 1 := by rw [← Real.exp_add]; ring_nf
    have h₁ : (27/10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [e]; exact mul_le_mul (by linarith) h₁ (by norm_num) (Real.exp_pos _).le
  have h₂ : (a/8*(27/10))^8 ≤ Real.exp a := by
    have h := pow_le_pow_left₀ (by positivity) h₁ 8
    rwa [← Real.exp_nat_mul,show ((8 : ℕ) : ℝ)*(a/8) = a by push_cast; ring] at h
  have h₃ : (27/5 : ℝ)^6 ≤ (a/8*(27/10))^6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
  have h₅ : 2000*a^2 ≤ Real.exp a := by
    have h₇ := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (a/8*(27/10))^2)
    have h₈ : (a/8*(27/10))^6*(a/8*(27/10))^2 = (a/8*(27/10))^8 := by ring
    linarith [sq_nonneg a]
  have e : Real.exp (-a)*Real.exp a = 1 := by rw [← Real.exp_add]; simp
  linarith [mul_le_mul_of_nonneg_left h₅ (Real.exp_pos (-a)).le]

theorem tailIn {a m p : ℝ} (ha : 16 ≤ a) (hm : m ∈ Ioc 0 (1/2)) (hp : 0 ≤ p) :
    TailIn a m (a*ratio a (m*a)) (1-m*(a*ratio a (m*a))) (Real.exp (-a)) (excess a (m*a))
      (grow a (m*a)/(1+p*grow a (m*a))/(a*ratio a (m*a))) p := by
  have ha₀ : 0 < a := by linarith
  obtain ⟨m0,m2⟩ := hm
  have hEa := exp_tail ha
  have hE := Real.exp_pos (-a)
  have hY := Y_pos ha₀
  have hYe : Y a = 1-Real.exp (-a) := rfl
  have hr := ratio_pos ha₀ (m*a)
  have hN := N₀_pos ha₀ (m*a)
  have hrY : a*ratio a (m*a)*Y a = a*N₀ a (m*a) := by rw [ratio]; field_simp
  set r := a*ratio a (m*a) with hre
  have hr₀ : 0 < r := mul_pos ha₀ hr
  set E := Real.exp (-a)
  set q := Real.exp (-(m*a)) with hqe
  have hq : 0 < q := Real.exp_pos _
  have hEs : E*256 ≤ 1/2000 := (mul_le_mul_of_nonneg_left (by nlinarith : (256 : ℝ) ≤ a^2) hE.le).trans hEa
  have hg : q*grow a (m*a) = a*N₀ a (m*a) := by
    have : q*Real.exp (m*a) = 1 := by rw [hqe,← Real.exp_add]; simp
    unfold grow; linear_combination (a*N₀ a (m*a))*this
  -- the closed form
  have hz : (1-m*r)*Y a*(1-m) = q-E := by
    have h₁ := compact_scaled_g_neg (m := m) (by linarith) a
    have h₂ := mean_mul_psi a m
    have h₃ := g_eq false m a
    simp only [tilt,Bool.false_eq_true,ite_false] at h₃
    rw [h₃] at h₁
    rw [show -m*a = -(m*a) by ring] at h₁ h₂
    rw [show Real.exp (-(m*a))*(a*Real.exp (m*a)*N₀ a (m*a)) = a*N₀ a (m*a) from hg,eq_div_iff (by linarith)] at h₁
    linear_combination (-m*(1-m))*hrY-m*h₁-h₂+(1-m)*hYe
  have hN₁ : q*(a-Y a) ≤ a*N₀ a (m*a) := by
    have h : ∫ t in (0 : ℝ)..1, q*(1-Real.exp (-(a*t))) ≤ N₀ a (m*a) := by
      refine integral_mono_on zero_le_one (ii (by fun_prop)) (ii (continuous_weight a _)) fun t ht => ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_))
      · nlinarith [mul_nonneg (mul_pos m0 ha₀).le ht.1]
      · linarith [mul_nonneg ha₀.le ht.1]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop))] at h
    have e := mul_I a; unfold I at e
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at h
    have h' := mul_le_mul_of_nonneg_left h ha₀.le
    linear_combination h'+q*e-q*hYe
  have hN₂ : a*N₀ a (m*a) ≤ a-Y a := by
    have h : N₀ a (m*a) ≤ ∫ t in (0 : ℝ)..1, (1-Real.exp (-(a*t))) := by
      refine integral_mono_on zero_le_one (ii (continuous_weight a _)) (ii (by fun_prop)) fun t ht => ?_
      refine mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)) (Real.exp_le_one_iff.mpr ?_)
      · linarith [mul_nonneg ha₀.le ht.1]
      · linarith [mul_nonneg (mul_pos m0 ha₀).le (sub_nonneg.mpr ht.2)]
    rw [intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop))] at h
    have e := mul_I a; unfold I at e
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at h
    have h' := mul_le_mul_of_nonneg_left h ha₀.le
    linear_combination h'-e+hYe
  have hqE : E ≤ q := Real.exp_le_exp.mpr (by nlinarith)
  have hY1 : Y a ≤ 1 := by linarith
  have hYm : 0 < Y a*(1-m) := mul_pos hY (by linarith)
  have hz₀ : 0 ≤ 1-m*r := by
    refine nonneg_of_mul_nonneg_left (b := Y a*(1-m)) ?_ hYm; linarith
  refine ⟨hr₀,?_,by ring,hz₀,by linarith [mul_pos m0 hr₀],?_,hE.le,hEa,?_,?_,?_,?_⟩
  · refine le_of_mul_le_mul_right (a := Y a) ?_ hY
    rw [hrY]; refine hN₂.trans ?_; nlinarith
  · -- a z ≤ (16/15) r/(1-m)
    have h₁ : q*(a-1) ≤ r*Y a := by rw [hrY]; nlinarith
    have h₂ : 15*(a*q) ≤ 16*(r*Y a) := by nlinarith
    have h₃ : a*(1-m*r)*(Y a*(1-m)) ≤ a*q := by
      have : a*(1-m*r)*(Y a*(1-m)) = a*(q-E) := by linear_combination a*hz
      rw [this]; nlinarith
    have h₄ : 1 ≤ (1+2*m)*(1-m) := by nlinarith
    have h₅ : r*Y a ≤ (1+2*m)*(1-m)*(r*Y a) := le_mul_of_one_le_left (mul_pos hr₀ hY).le h₄
    refine le_of_mul_le_mul_right (a := Y a*(1-m)) ?_ hYm
    linarith
  · rw [← hYe,excess,damp]; field_simp; rw [hre]
  · exact mul_nonneg hr.le (div_nonneg (mul_nonneg ha₀.le hE.le) hY.le)
  · intro θ hθ
    have hg₀ : 0 < grow a (m*a) := mul_pos (mul_pos ha₀ (Real.exp_pos _)) hN
    have hd : 0 < 1+p*grow a (m*a) := by positivity
    rw [div_div,div_mul_eq_mul_div,le_div_iff₀ (mul_pos hd hr₀),one_mul]
    have h₁ : p*r ≤ (1-(1-m*r))*θ := by nlinarith
    have h₂ : r ≤ grow a (m*a)*((1-m*r)*(1-m)+1/100000) := by
      refine le_of_mul_le_mul_right (a := Y a) ?_ hY
      rw [hrY,← hg]
      have : q ≤ ((1-m*r)*(1-m)+1/100000)*Y a := by nlinarith
      nlinarith
    nlinarith
  · have hg₀ : 0 < grow a (m*a) := mul_pos (mul_pos ha₀ (Real.exp_pos _)) hN
    positivity

variable {a m r z E k G p V : ℝ}

/-- W/r is at least the linear bound -/
theorem tail_weight (T : TailIn a m r z E k G p) (hm : m ∈ Ioc 0 (1/2)) (last : Bool)
    (hp : p ≤ (83/50-(58/25)*m)*m) (hV : lowerEOriginVariance m (edge last m) = V) (hV₀ : 0 ≤ V) :
    tailW last z m ≤ V*G := by
  have h := T.hG _ hp
  unfold tailW; dsimp only; rw [hV]
  generalize (if last then 3/4+(9/10)*m else 3/5+(8/5)*m) = τ
  refine mul_le_mul_of_nonneg_left ?_ hV₀
  set D := z*(1-m)+(1-z)*(83/50-(58/25)*m)+1/100000
  have hD : 0 < D := by
    have := mul_nonneg T.z₀ (by linarith [hm.2] : 0 ≤ 1-m)
    have := mul_nonneg (sub_nonneg.mpr T.z₁) (by linarith [hm.2] : 0 ≤ 83/50-(58/25)*m)
    unfold D; linarith
  refine le_of_mul_le_mul_right (a := D) (le_trans ?_ h) hD
  linarith [sq_nonneg (τ*D-1)]

theorem edge_mem (last : Bool) (hm : m ∈ Ioc 0 (1/2)) :
    0 ≤ lowerEOriginVariance m (edge last m) ∧ edge last m ∈ Icc (1/2) (28/25) ∧ -tailφ last ≤ 1-edge last m ∧ 0 ≤ tailφ last ∧
      -(6/25)*(1-2*m)*(if last then 1 else 0) ≤ 2*(1-edge last m)+m := by
  obtain ⟨h₀,h₁⟩ := hm
  have hm' : 0 ≤ 1-m := by linarith
  cases last <;> simp only [edge,tailφ,ite_true,Bool.false_eq_true,ite_false]
  · refine ⟨?_,⟨by linarith,by linarith⟩,by linarith,le_rfl,by linarith⟩
    unfold lowerEOriginVariance; have : 0 ≤ 1+(2-m)/3 := by linarith
    positivity
  · refine ⟨?_,⟨by norm_num,by norm_num⟩,by norm_num,by norm_num,by linarith⟩
    unfold lowerEOriginVariance; positivity

theorem tail_K₁ {ra g : ℝ} (ha : 16 ≤ a) (hr : a*ra = r) (T : TailIn a m r z E k G p) (hG : g/(1+p*g) = r*G)
    (hm : m ∈ Ioc 0 (1/2)) (last : Bool) (hp : p ≤ (83/50-(58/25)*m)*m) :
    0 ≤ K₁r m (edge last m) (lowerEOriginVariance m (edge last m)) p a ra k g := by
  have hW := tail_weight T hm last hp rfl (edge_mem last hm).1
  obtain ⟨P₁,P₂,-,-⟩ := tailP_nonneg last hm.1.le hm.2 T.z₀ T.z₁
  obtain ⟨-,⟨d₀,d₁⟩,-,-,hf⟩ := edge_mem last hm
  obtain ⟨m0,m2⟩ := hm
  have hr₀ := T.rpos
  have ha₀ : 0 < a := by linarith
  have hra : ra = r/a := by rw [← hr]; field_simp
  have hra₀ : 0 ≤ ra := hra ▸ (div_pos hr₀ ha₀).le
  have hra₁ : ra ≤ 1 := hra ▸ (div_le_one ha₀).mpr T.rle
  have A0 : 0 ≤ kA₀ m := by unfold kA₀; linarith
  have A1 : 0 ≤ kA₁ m := by unfold kA₁; linarith
  have hA : 0 ≤ kA₀ m+a*kA₁ m := by positivity
  set w := tailW last z m
  set V := lowerEOriginVariance m (edge last m)
  set f := 1-edge last m
  -- 1 ≤ r(m+(1+2m)/15)
  have hs : 1 ≤ r*(m+(1+2*m)/15) := by
    have : 16*z ≤ 16*((1+2*m)/15)*r := le_trans (mul_le_mul_of_nonneg_right ha T.z₀) T.az
    linarith [T.hz]
  have hw : r*w ≤ V*(g/(1+p*g)) := by rw [hG]; nlinarith
  have hS : r*(w+f-(m+(1+2*m)/15)) ≤ V*(g/(1+p*g))-1+f*r := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hS hA
  have h₂ : 0 ≤ ra*(3*k) := mul_nonneg hra₀ (by linarith [T.k₀])
  have h₃ : 0 ≤ (kA₀ m+a*kA₁ m)*k := mul_nonneg hA T.k₀
  have c0 : 0 ≤ 2-kκ m+kA₀ m+kb₀ m := by unfold kκ kA₀ kb₀; linarith
  have h₄ : ra*(2-kκ m+kA₀ m+kb₀ m) ≤ r*((2-kκ m+kA₀ m+kb₀ m)/16) := by
    have : 16*ra ≤ r := by rw [← hr]; exact mul_le_mul_of_nonneg_right ha hra₀
    nlinarith
  have hl : -(if last then (6/25)*(1-2*m) else 0) ≤ (2*f+m)*ra := by
    have h := mul_le_mul_of_nonneg_right hf hra₀
    cases last
    · simp only [Bool.false_eq_true,ite_false] at h ⊢; linarith
    · simp only [ite_true] at h ⊢; nlinarith
  have h₅ := mul_le_mul_of_nonneg_left hl hr₀.le
  have h₆ : 0 ≤ r*((a-16)*tail₁ last z m) := mul_nonneg hr₀.le (mul_nonneg (by linarith) P₁)
  have h₇ : 0 ≤ r*tailP 2 last z m := mul_nonneg hr₀.le P₂
  simp only [tailP] at h₇
  unfold tail₁ at h₆ h₇
  unfold K₁r
  rw [hr]
  have e : ra*(kκ m-2+(2*f+m)*r+3*k-kA₀ m-2*(a*kA₁ m)-(kb₀ m+kb₂ m*a^2)) =
      -(ra*(2-kκ m+kA₀ m+kb₀ m))+r*((2*f+m)*ra)+ra*(3*k)-r*(2*kA₁ m)-r*(a*kb₂ m) := by rw [← hr]; ring
  rw [e]
  linarith

set_option maxHeartbeats 4000000 in
theorem tail_K₂ {ra g : ℝ} (ha : 16 ≤ a) (hr : a*ra = r) (hE : Real.exp (-a) = E) (T : TailIn a m r z E k G p)
    (hG : g/(1+p*g) = r*G) (hp₀ : 0 ≤ p) (hg : 0 ≤ g) (hS : 0 ≤ 2*((1/2-k)/a)-m*ra)
    (hm : m ∈ Ioc 0 (1/2)) (last : Bool) (hp : p ≤ (83/50-(58/25)*m)*m) :
    0 ≤ K₂r m (edge last m) (lowerEOriginVariance m (edge last m)) p a ra k g := by
  obtain ⟨hV,⟨d₀,d₁⟩,hφ,φ₀,-⟩ := edge_mem last hm
  have hW := tail_weight T hm last hp rfl hV
  obtain ⟨-,-,P₃,P₄⟩ := tailP_nonneg last hm.1.le hm.2 T.z₀ T.z₁
  obtain ⟨m0,m2⟩ := hm
  obtain ⟨hr₀,hra,hz,z₀,z₁,haz,E₀,hEa,hk,k₀,-,G₀⟩ := T
  have ha₀ : 0 < a := by linarith
  set c := (1+2*m)/15 with hc
  have c₀ : 0 ≤ c := by rw [hc]; linarith
  have c₁ : c ≤ 2/15 := by rw [hc]; linarith
  have B0 : 0 ≤ kb₀ m := by unfold kb₀; linarith
  have B2 : 0 ≤ kb₂ m := by unfold kb₂; linarith
  have B2' : kb₂ m ≤ 1/90 := by unfold kb₂; linarith
  have K0 : 0 ≤ kb₀ m+2-kκ m := by unfold kb₀ kκ; linarith
  have K1 : kb₀ m+2-kκ m ≤ 7/10 := by unfold kb₀ kκ; linarith
  set w := tailW last z m
  set V := lowerEOriginVariance m (edge last m)
  set δ := edge last m
  have a2 : 256 ≤ a^2 := by nlinarith
  have E1 : E*256 ≤ 1/2000 := (mul_le_mul_of_nonneg_left a2 E₀).trans hEa
  have E2 : E*a ≤ 1/32000 := by nlinarith
  have Ys : 0 < 1-E := by linarith
  have hzr : 16*z ≤ 16*c*r := le_trans (mul_le_mul_of_nonneg_right ha z₀) haz
  -- z(1-δ)(1-δ+m) ≤ tailZ
  have hZ : ∃ h, 0 ≤ h ∧ h ≤ 1/2 ∧ (1-δ)*(1-δ+m) ≤ h ∧ z*h ≤ tailZ last z m := by
    unfold δ
    cases last <;> simp only [edge,tailZ,ite_true,Bool.false_eq_true,ite_false]
    · refine ⟨(1+m)*(1+4*m)/9,by positivity,by nlinarith,le_of_eq (by ring),?_⟩
      have h₁ : z*m ≤ c*(1-z) := by
        have := mul_le_mul_of_nonneg_right (show z ≤ c*r by linarith) m0.le
        linarith [show c*r*m = c*(1-z) by rw [← hz]; ring]
      have := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ 5+4*m)
      rw [hc] at this; linarith only [this]
    · exact ⟨9/625,by norm_num,by norm_num,by linarith,le_rfl⟩
  obtain ⟨h,h₀,h₁,hh,hZ⟩ := hZ
  -- quantities
  have hk1 : k ≤ 2*(r*E) := by nlinarith
  have hQ₀ : 0 ≤ r+k := by linarith
  have hQ₁ : r+k ≤ r*(1+2*E) := by linarith
  have hQ₂ : r+k ≤ 2*r := by nlinarith
  set Gm := 2-kκ m+(kb₀ m+kb₂ m*a^2) with hGm
  have G0 : 0 ≤ Gm := by rw [hGm]; have := mul_nonneg B2 (sq_nonneg a); linarith
  have G1 : Gm ≤ 7/10+a^2/90 := by rw [hGm]; have := mul_le_mul_of_nonneg_right B2' (sq_nonneg a); linarith
  have g₂0 : 0 ≤ δ*(δ+1-m) := mul_nonneg (by linarith) (by linarith)
  have g₂1 : δ*(δ+1-m) ≤ 12/5 := by nlinarith
  have hH : kH m δ (1-E) ≤ h+8*E := by
    have x₁ := mul_le_mul_of_nonneg_right g₂1 (mul_nonneg E₀ E₀)
    have x₂ : E*E ≤ E := by nlinarith
    have x₃ := mul_nonneg E₀ g₂0
    have x₄ := mul_le_mul_of_nonneg_left (show 3*δ+2-m ≤ 28/5 by linarith) E₀
    have e : kH m δ (1-E) = (1-δ)*(1-δ+m)+E*(3*δ+2-m)-2*(E*(δ*(δ+1-m)))+δ*(δ+1-m)*(E*E) := by unfold kH; ring
    rw [e]; linarith
  -- first term
  have hS' : a*(2*((1/2-k)/a)-m*ra) = z-2*k := by
    have : a*((1/2-k)/a) = 1/2-k := mul_div_cancel₀ _ ha₀.ne'
    linear_combination 2*this-m*hr-hz
  have hzk : 0 ≤ z-2*k := hS' ▸ mul_nonneg ha₀.le hS
  have hX₀ : 0 ≤ (z-2*k)/(1-E) := div_nonneg hzk Ys.le
  have hX₁ : (z-2*k)/(1-E) ≤ z*(1+2*E) := by
    rw [div_le_iff₀ Ys]
    have : 0 ≤ z*(E*(1-2*E)) := mul_nonneg z₀ (mul_nonneg E₀ (by linarith))
    linarith
  have hM₀ : 0 ≤ tailφ last*Gm+2*(r*(1+2*E)*(h+8*E)) := by positivity
  have hB : -(tailφ last*Gm+2*(r*(1+2*E)*(h+8*E))) ≤ Gm*(1-δ*(1-E))-2*((r+k)*kH m δ (1-E)) := by
    have x₁ := mul_le_mul_of_nonneg_left hH hQ₀
    have x₂ := mul_le_mul_of_nonneg_right hQ₁ (by positivity : 0 ≤ h+8*E)
    have x₃ := mul_le_mul_of_nonneg_left (show -tailφ last ≤ 1-δ*(1-E) by linarith [mul_nonneg (show 0 ≤ δ by linarith) E₀]) G0
    linarith
  have hT₁ : -(z*(1+2*E)*(tailφ last*Gm+2*(r*(1+2*E)*(h+8*E)))) ≤
      (z-2*k)/(1-E)*(Gm*(1-δ*(1-E))-2*((r+k)*kH m δ (1-E))) := by
    have x₁ := mul_le_mul_of_nonneg_left hB hX₀
    have x₂ := mul_le_mul_of_nonneg_right hX₁ hM₀
    linarith
  have φ₁ : tailφ last ≤ 3/25 := by cases last <;> norm_num [tailφ]
  have hzG : z*(tailφ last*Gm) ≤ r*(tailφ last*(c*(kb₀ m+2-kκ m)+a*(kb₂ m*(16*c)))) := by
    have x₁ : z*(kb₀ m+2-kκ m) ≤ c*r*(kb₀ m+2-kκ m) := mul_le_mul_of_nonneg_right (by linarith) K0
    have x₂ := mul_le_mul_of_nonneg_left haz (mul_nonneg B2 ha₀.le)
    have x₃ : z*Gm ≤ r*(c*(kb₀ m+2-kκ m)+a*(kb₂ m*(16*c))) := by rw [hGm]; linarith
    linarith [mul_le_mul_of_nonneg_left x₃ φ₀]
  have hErr₁ : z*(2*E)*(tailφ last*Gm) ≤ r*(1/10000) := by
    have x₁ : tailφ last*Gm ≤ 3/25*(7/10+a^2/90) := mul_le_mul φ₁ G1 G0 (by norm_num)
    have x₂ : E*(3/25*(7/10+a^2/90)) ≤ 1/100000 := by linarith only [hEa,E1]
    have x₃ := (mul_le_mul_of_nonneg_left x₁ E₀).trans x₂
    have x₄ : z ≤ r*(2/15) := by have := mul_le_mul_of_nonneg_right c₁ hr₀.le; linarith
    have x₅ := mul_le_mul x₄ x₃ (mul_nonneg E₀ (mul_nonneg φ₀ G0)) (by positivity)
    linarith only [x₅,hr₀]
  have hErr₂ : z*(1+2*E)*(2*(r*(1+2*E)*(h+8*E))) ≤ r*(2*tailZ last z m)+r*(1/10000) := by
    have x₁ : (1+2*E)*((1+2*E)*(h+8*E)) ≤ h+20*E := by
      have y₁ : E*E ≤ E/100000 := by nlinarith
      have y₂ : E*E*E ≤ E/100000 := by nlinarith [mul_nonneg E₀ E₀]
      have y₃ := mul_le_mul_of_nonneg_left h₁ E₀
      have y₄ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg E₀ E₀)
      have y₅ := mul_nonneg E₀ h₀; have y₆ := mul_nonneg (mul_nonneg E₀ E₀) h₀
      linarith only [y₁,y₂,y₃,y₄,E₀]
    have x₂ : z*((1+2*E)*((1+2*E)*(h+8*E))) ≤ tailZ last z m+20*E := by
      have y₁ := mul_le_mul_of_nonneg_left x₁ z₀
      have y₂ := mul_le_mul_of_nonneg_right z₁ E₀
      linarith only [y₁,y₂,hZ]
    have x₃ := mul_le_mul_of_nonneg_left x₂ (by positivity : 0 ≤ 2*r)
    have x₄ := mul_le_mul_of_nonneg_left E1 hr₀.le
    linarith only [x₃,x₄,hr₀]
  -- second term
  have hT₂ : -(r*(1/800)) ≤ E*(r+k)*((r+k)*(3*δ+2-m-2*(δ*(δ+1-m)*(1-E)))-Gm*δ) := by
    have x₀ : -(24/5) ≤ 3*δ+2-m-2*(δ*(δ+1-m)*(1-E)) := by
      have := mul_nonneg g₂0 E₀; linarith
    have x₁ := mul_le_mul_of_nonneg_left x₀ hQ₀
    have x₂ : Gm*δ ≤ (7/10+a^2/90)*(28/25) := mul_le_mul G1 d₁ (by linarith) (by positivity)
    have x₃ : -(48/5*a+1+a^2/80) ≤ (r+k)*(3*δ+2-m-2*(δ*(δ+1-m)*(1-E)))-Gm*δ := by linarith only [x₁,x₂,hQ₂,hra,sq_nonneg a]
    have x₄ := mul_le_mul_of_nonneg_left x₃ (mul_nonneg E₀ hQ₀)
    have x₅ : E*(48/5*a+1+a^2/80) ≤ 1/1600 := by linarith only [E1,E2,hEa]
    have x₆ := mul_le_mul_of_nonneg_left x₅ hQ₀
    linarith only [x₄,x₆,hQ₂]
  -- third term
  have hw : r*w ≤ V*(g/(1+p*g)) := by rw [hG]; nlinarith
  have hs : 1 ≤ r*(m+c) := by linarith
  have hT₃ : a*kb₂ m*(r*(w+(1-δ)-(1+z)*(m+c))) ≤
      a*kb₂ m*(V*(g/(1+p*g))-2+m*r+k+((1-δ)*r+k)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 1+z)
    linarith
  have hT₅ : 0 ≤ (kb₀ m+kb₂ m*a^2)*(V*(g/(1+p*g))/r/(1+p*g)) := by positivity
  have h₆ : 0 ≤ r*((a-16)*tail₃ last z m) := mul_nonneg hr₀.le (mul_nonneg (by linarith) P₃)
  have h₇ : 0 ≤ r*tailP 4 last z m := mul_nonneg hr₀.le P₄
  simp only [tailP] at h₇
  unfold tail₃ at h₆ h₇
  rw [← hc] at h₆ h₇
  have hY : Y a = 1-E := by unfold Y; rw [hE]
  unfold K₂r
  rw [hY,hE,hr]
  have e : a/(1-E)*(2*((1/2-k)/a)-m*ra) = (z-2*k)/(1-E) := by rw [← hS']; ring
  rw [e]
  linarith only [hT₁,hT₂,hT₃,hT₅,h₆,h₇,hzG,hErr₁,hErr₂,hr₀]

end Chord.AnalyticKernel.MeanBox
