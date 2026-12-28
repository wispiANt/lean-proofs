module

public import Chord.ChordCompactECUse
public import Chord.ChordKernelRatioBounds
public import Chord.ChordNegativeCurvature
public import Chord.CompactKernelMoments
public import Chord.CompactTailRationalBounds
public import Chord.MeanDeficitInterpolation

@[expose] public section

/-! Rational bounds for the negative lower E tail in the first mean band. -/

open Set

namespace Chord.AnalyticKernel

private theorem psi_tail_lower {m M a : ℝ} (hm : m ≤ M) (ha : 16 ≤ a) :
    psi 16 M ≤ psi a m := by
  have h16 : (0 : ℝ) ≤ 16 := by norm_num
  have h : ∀ b : ℝ, Continuous (fun t : ℝ => Real.exp (-b*t)) := by intro b; fun_prop
  unfold psi
  apply (intervalIntegral.integral_mono_on h16
    ((h M).intervalIntegrable _ _) ((h m).intervalIntegrable _ _) ?_).trans
  · exact intervalIntegral.integral_mono_interval le_rfl h16 ha
      (Filter.Eventually.of_forall fun t => (Real.exp_pos (-m*t)).le)
      ((h m).intervalIntegrable _ _)
  · intro t ht
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hm) ht.1)

private theorem exp_neg_seven_fourths_le : Real.exp (-(7/4 : ℝ)) ≤ 9/50 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7/4 by norm_num) 6
  norm_num [Finset.sum_range_succ,Nat.factorial_succ] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 9/50)]
  norm_num
  linarith only [h]

private theorem tailPsiLowerLow {a m : ℝ} (ha : 16 ≤ a) (hm : m ≤ 1/16) :
    10 ≤ psi a m := by
  have h := mean_mul_psi 16 (1/16)
  norm_num at h
  exact (show 10 ≤ psi 16 (1/16) by linarith only [h, exp_neg_one_le_three_eighths]).trans
    (psi_tail_lower hm ha)

private theorem tailPsiLowerHigh {a m : ℝ} (ha : 16 ≤ a) (hm : m ≤ 7/64) :
    (64/7)*(1-9/50) ≤ psi a m := by
  have h := mean_mul_psi 16 (7/64)
  norm_num at h
  exact (show (64/7)*(1-9/50) ≤ psi 16 (7/64) by
    linarith only [h, exp_neg_seven_fourths_le]).trans (psi_tail_lower hm ha)

private theorem tail_nonneg_affine {F : ℝ → ℝ} {l w x : ℝ} (hx : x ∈ Icc l w)
    (ha : ∀ p q u v : ℝ, u+v=1 → F (u*p+v*q) = u*F p+v*F q)
    (hl : 0 ≤ F l) (hw : 0 ≤ F w) : 0 ≤ F x := by
  apply nonneg_of_concave_interval_endpoints _ hx hl hw
  refine ⟨convex_Icc _ _, ?_⟩
  intro p _ q _ u v _ _ huv
  exact (ha p q u v huv).symm.le

private noncomputable def tailZ (u δ x : ℝ) : ℝ :=
  (389/10000)*(u*(1+δ)+1-δ)-x*(404/10000+101/100-δ)

private theorem tail_bilinear {M u r₀ δ x : ℝ} (hx : x ∈ Icc 0 (1/16))
    (hδ : δ ∈ Icc (3/5) (28/25))
    (h : (M = 1/16 ∧ u = 7/20 ∧ r₀ = 9) ∨ (M = 7/64 ∧ u = 43/100 ∧ r₀ = 27/4)) :
    0 ≤ tailZ u δ x ∧
    0 ≤ r₀*tailZ u δ x-404/10000+x/2-lowerEBound M δ := by
  have hxaff (d : ℝ) : ∀ p q u' v : ℝ, u'+v=1 →
      tailZ u d (u'*p+v*q) = u'*tailZ u d p+v*tailZ u d q := by
    intro p q u' v hv
    unfold tailZ
    linear_combination -((389/10000 : ℝ)*(u*(1+d)+1-d))*hv
  have hdaff (y : ℝ) : ∀ p q u' v : ℝ, u'+v=1 →
      tailZ u (u'*p+v*q) y = u'*tailZ u p y+v*tailZ u q y := by
    intro p q u' v hv
    unfold tailZ
    linear_combination (-((389/10000 : ℝ)*(u+1)-y*(404/10000+101/100)))*hv
  have hxaff' (d : ℝ) : ∀ p q u' v : ℝ, u'+v=1 →
      (fun y : ℝ => r₀*tailZ u d y-404/10000+y/2-lowerEBound M d) (u'*p+v*q) =
      u'*(r₀*tailZ u d p-404/10000+p/2-lowerEBound M d)+
      v*(r₀*tailZ u d q-404/10000+q/2-lowerEBound M d) := by
    intro p q u' v hv
    dsimp
    rw [hxaff d p q u' v hv]
    linear_combination (404/10000+lowerEBound M d)*hv
  have hdaff' (y : ℝ) : ∀ p q u' v : ℝ, u'+v=1 →
      (fun d : ℝ => r₀*tailZ u d y-404/10000+y/2-lowerEBound M d) (u'*p+v*q) =
      u'*(r₀*tailZ u p y-404/10000+y/2-lowerEBound M p)+
      v*(r₀*tailZ u q y-404/10000+y/2-lowerEBound M q) := by
    intro p q u' v hv
    dsimp
    rw [hdaff y p q u' v hv]
    unfold lowerEBound
    linear_combination ((404/10000 : ℝ)-y/2-38/100+(155/1000)*M)*hv
  constructor
  · refine tail_nonneg_affine hx (hxaff δ) ?_ ?_
    · refine tail_nonneg_affine (F := fun d => tailZ u d 0) hδ (hdaff 0) ?_ ?_
      all_goals rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num [tailZ]
    · refine tail_nonneg_affine (F := fun d => tailZ u d (1/16)) hδ (hdaff (1/16)) ?_ ?_
      all_goals rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num [tailZ]
  · refine tail_nonneg_affine (F := fun y => r₀*tailZ u δ y-404/10000+y/2-lowerEBound M δ) hx (hxaff' δ) ?_ ?_
    · refine tail_nonneg_affine (F := fun d => r₀*tailZ u d 0-404/10000+0/2-lowerEBound M d) hδ (hdaff' 0) ?_ ?_
      all_goals rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num [tailZ,lowerEBound]
    · refine tail_nonneg_affine (F := fun d => r₀*tailZ u d (1/16)-404/10000+(1/16)/2-lowerEBound M d) hδ (hdaff' (1/16)) ?_ ?_
      all_goals rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num [tailZ,lowerEBound]

private theorem tail_scalar {M u r₀ r a x δ m w y : ℝ}
    (h : (M = 1/16 ∧ u = 7/20 ∧ r₀ = 9) ∨ (M = 7/64 ∧ u = 43/100 ∧ r₀ = 27/4))
    (hm : m ∈ Icc 0 M) (hx : x ∈ Icc 0 (1/16)) (hδ : δ ∈ Icc (3/5) (28/25))
    (hr : r₀ ≤ r) (hw : u*(1+δ)*r ≤ w) (hy : y ∈ Icc 1 (101/100))
    (ha : 0 ≤ a) (hax : a*x=1) :
    let A₀ := lowerEOriginA₀ false m
    let A₁ := lowerEOriginA₁ false m
    let j := r*(y-δ)
    0 ≤ x*(1/2-j)-lowerEBound m δ+(A₀+a*A₁)*(w-(1-j+r*x))-A₁*r := by
  intro A₀ A₁ j
  obtain ⟨hZ,hend⟩ := tail_bilinear hx hδ h
  have hm' : m ≤ 7/64 := hm.2.trans (by rcases h with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> norm_num)
  have hA₀ : A₀ ∈ Icc (389/10000) (404/10000) := by
    change 389/10000 ≤ (389/10000 : ℝ)+(129/10000)*m ∧
      (389/10000 : ℝ)+(129/10000)*m ≤ 404/10000
    constructor <;> linarith only [hm.1, hm']
  have hA₁ : 0 ≤ A₁ := by
    change 0 ≤ (2/10000 : ℝ)+(34/10000)*m
    linarith only [hm.1]
  let C := u*(1+δ)+1-δ
  have hC : (3/5 : ℝ) ≤ C := by
    rcases h with ⟨_,hu,_⟩ | ⟨_,hu,_⟩ <;> unfold C <;> rw [hu] <;> linarith only [hδ.1,hδ.2]
  have hr' : 6 ≤ r := le_trans (by rcases h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> norm_num) hr
  have hC' : (1/3 : ℝ) ≤ C-2*x := by linarith only [hC,hx.2]
  have hA₁part : 0 ≤ r*(C-2*x)-1 := by
    have hprod := mul_le_mul (show (6 : ℝ) ≤ r from hr') hC' (by norm_num) (by linarith only [hr'])
    linarith only [hprod]
  have hr₀ : 0 ≤ r := by linarith only [hr']
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hbase : r*(C-x)-1 ≤ w-(1-j+r*x) := by
    have hprod := mul_nonneg hr₀ (sub_nonneg.mpr hy.1)
    dsimp [j,C]
    nlinarith only [hprod,hw]
  have heta : x/2-r*x*(101/100-δ) ≤ x*(1/2-j) := by
    have hprod := mul_nonneg (mul_nonneg hr₀ hx.1) (sub_nonneg.mpr hy.2)
    dsimp [j]
    nlinarith only [hprod]
  have hbound : lowerEBound m δ ≤ lowerEBound M δ := by
    unfold lowerEBound
    linarith only [hm.2]
  calc
    0 ≤ r₀*tailZ u δ x-404/10000+x/2-lowerEBound M δ := hend
    _ ≤ r*tailZ u δ x-404/10000+x/2-lowerEBound M δ := by
      linarith only [mul_le_mul_of_nonneg_right hr hZ]
    _ ≤ x/2-r*x*(101/100-δ)-lowerEBound m δ+A₀*(r*(C-x)-1) := by
      have hc := mul_nonneg (mul_nonneg hr₀ hC₀) (sub_nonneg.mpr hA₀.1)
      have hx' := mul_nonneg (mul_nonneg hr₀ hx.1) (sub_nonneg.mpr hA₀.2)
      unfold tailZ
      change r*((389/10000)*C-x*(404/10000+101/100-δ))-404/10000+x/2-lowerEBound M δ ≤ _
      nlinarith only [hc,hx',hA₀.2,hbound]
    _ ≤ x/2-r*x*(101/100-δ)-lowerEBound m δ+(A₀+a*A₁)*(r*(C-x)-1)-A₁*r := by
      have he : a*A₁*(r*(C-x)-1)-A₁*r = a*A₁*(r*(C-2*x)-1) := by
        linear_combination (A₁*r)*hax
      linarith only [he, mul_nonneg (mul_nonneg ha hA₁) hA₁part]
    _ ≤ _ := by
      have hn : 0 ≤ A₀+a*A₁ := add_nonneg (by linarith only [hA₀.1]) (mul_nonneg ha hA₁)
      linarith only [heta,mul_le_mul_of_nonneg_left hbase hn]

private theorem negative_tail_scaled_weight_bound {m Y q ψ r : ℝ}
    (hm : m ∈ Icc 0 (7/64)) (hY : Y ∈ Icc (100/101) 1) (hq : 0 ≤ q)
    (hM : m*ψ = 1-q) (hr : r*(1-m)*Y = ψ-Y) :
    (57/100)*(q/Y+lowerEOriginCap m*r) ≤ 1-m := by
  let k := (83/50 : ℝ)
  let f := k*(1-k*m)/(1-m)
  have hp : 0 < 1-m := by linarith only [hm.2]
  have hY₀ : 0 < Y := (by norm_num : (0 : ℝ) < 100/101).trans_le hY.1
  have hf : 1 ≤ f := by
    apply (le_div_iff₀ hp).mpr
    dsimp [k]
    linarith only [hm.2]
  have he : Y*(q/Y+lowerEOriginCap m*r) = q+f*(1-q-m*Y) := by
    have ht : m*r*(1-m)*Y = 1-q-m*Y := by
      linear_combination m*hr+hM
    have hprod : Y*(lowerEOriginCap m*r) = f*(1-q-m*Y) := by
      rw [← ht]
      unfold f lowerEOriginCap k
      field_simp [hp.ne']
    rw [mul_add,mul_comm Y (q/Y),div_mul_cancel₀ _ hY₀.ne',hprod]
  have hY' : q+f*(1-q-m*Y) ≤ f := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hf) hq
    have h₂ := mul_nonneg (by linarith only [hf] : 0 ≤ f) (mul_nonneg hm.1 hY₀.le)
    nlinarith only [h₁,h₂]
  have hF : (57/100)*f ≤ (1-m)*Y := by
    have h₀ : (57/100)*((83/50 : ℝ)*(1-(83/50)*m)) ≤ (100/101)*(1-m)^2 := by
      have hsq := sq_nonneg (m-7/64)
      nlinarith only [hm.2,hsq]
    have h₁ := mul_le_mul_of_nonneg_right hY.1 (sq_nonneg (1-m))
    have hs : (57/100)*((83/50 : ℝ)*(1-(83/50)*m)) ≤ ((1-m)*Y)*(1-m) := by
      nlinarith only [h₀,h₁]
    apply (mul_le_mul_iff_of_pos_right hp).mp
    rw [mul_assoc,show f*(1-m) = (83/50)*(1-(83/50)*m) from div_mul_cancel₀ _ hp.ne']
    exact hs
  apply (mul_le_mul_iff_of_pos_right hY₀).mp
  calc
    (57/100)*(q/Y+lowerEOriginCap m*r)*Y = (57/100)*(Y*(q/Y+lowerEOriginCap m*r)) := by ring
    _ ≤ (57/100)*f := by rw [he]; exact mul_le_mul_of_nonneg_left hY' (by norm_num)
    _ ≤ (1-m)*Y := hF

theorem negativeTailFirstMeanBand_estimates {d : ℕ} {a m δ V : ℝ}
    (ha : 16 ≤ a) (hm : m ∈ Icc (0 : ℝ) (7/64))
    (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hV : lowerEOriginVariance m δ ≤ V) (hν : V/(d : ℝ) ≤ lowerEOriginCap m) :
    let s := -a
    let R := kernelRatio m s
    let j := curveJ m δ s
    let r := |R|
    let x := 1/a
    let y := 1/(1-Real.exp (-a))
    let w := curveW d m V s
    R/s = r*x ∧ j = r*(y-δ) ∧ (j-1/2)/s = x*(1/2-j) ∧
    x ∈ Icc 0 (1/16) ∧ a*x = 1 ∧ y ∈ Icc 1 (101/100) ∧
    δ ∈ Icc (3/5) (28/25) ∧
    ((m ≤ 1/16 ∧ 9 ≤ r) ∨ (1/16 ≤ m ∧ 27/4 ≤ r)) ∧
    (57/100)*(1+δ)*r ≤ w := by
  let Y := 1-Real.exp (-a)
  let q := Real.exp (-m*a)
  let K := psi a m-Y
  let r := K/((1-m)*Y)
  let x := 1/a
  let ν := lowerEOriginCap m
  let V₀ := lowerEOriginVariance m δ
  let s := -a
  let R := kernelRatio m s
  let j := curveJ m δ s
  have ha' : 0 < a := by linarith only [ha]
  have hm' : m < 1 := by linarith only [hm.2]
  have hδ' : δ ∈ Icc (3/5) (28/25) := ⟨by linarith only [hδ.1,hm.2], hδ.2⟩
  have hδ₀ : 0 < 1+δ := by linarith only [hδ'.1]
  have hY : Y ∈ Icc (100/101) 1 := by
    have he := exp_neg_le_three_eighths_pow (n := 16) (by exact_mod_cast ha)
    norm_num at he
    unfold Y
    constructor
    · linarith only [he]
    · linarith only [Real.exp_pos (-a)]
  have hY' : 0 < Y := lt_of_lt_of_le (by norm_num) hY.1
  have hy : 1/Y ∈ Icc 1 (101/100) := by
    constructor
    · exact (le_div_iff₀ hY').mpr (by linarith only [hY.2])
    · exact (div_le_iff₀ hY').mpr (by linarith only [hY.1])
  have hq : 0 < q := Real.exp_pos _
  have hK : K = (1-m)*q*g m (-a) := by
    have he := compact_scaled_g_neg hm'.ne a
    change q*g m (-a) = K/(1-m) at he
    rw [mul_assoc, mul_comm (1-m)]
    exact ((div_eq_iff (sub_pos.mpr hm').ne').mp he.symm)
  have hK' : K = (1-m)*Real.exp (-(m*a))*g m (-a) := by
    simpa only [q, neg_mul] using hK
  obtain ⟨hK₀,_,habs,hdiv,hJ⟩ := compact_kernel_inputs false (δ := δ) ha' hm' hK'
  change |R| = r at habs
  change R/s = K/((1-m)*a*Y) at hdiv
  change j = K*(1-δ*Y)/((1-m)*Y^2) at hJ
  have hr : 0 < r := div_pos hK₀ (mul_pos (sub_pos.mpr hm') hY')
  have hdiv' : R/s = r*x := by
    rw [hdiv]
    dsimp [r,x]
    field_simp [ha'.ne', (sub_pos.mpr hm').ne', hY'.ne']
  have hj : j = r*(1/Y-δ) := by
    rw [hJ]
    dsimp [r]
    field_simp [(sub_pos.mpr hm').ne', hY'.ne']
  have heta : (j-1/2)/s = x*(1/2-j) := by simp [s,x, div_eq_mul_inv] <;> ring
  have hν' : 0 ≤ ν := by
    unfold ν lowerEOriginCap
    exact mul_nonneg (mul_nonneg (by norm_num) hm.1) (by linarith only [hm.2])
  have hBase : V₀*r/(q/Y+ν*r) ≤ curveW d m V s := by
    have hV₀ : 0 ≤ V₀ := by
      unfold V₀ lowerEOriginVariance
      exact add_nonneg (mul_nonneg hδ₀.le (sub_pos.mpr hm').le) (by positivity)
    have hw := (compact_finite_scaledW_lower (d := d) (s := -a)
      (sub_pos.mpr hm') hq hν' hV₀ hV hν hK).2
    have he : V₀*r/(q/Y+ν*r) = V₀*K/((1-m)*q+ν*K) := by
      dsimp [r]
      field_simp [(sub_pos.mpr hm').ne',hY'.ne']
    exact he.le.trans hw
  have hx : x ∈ Icc 0 (1/16) :=
    ⟨by positivity, (div_le_div_iff_of_pos_left (by norm_num) ha' (by norm_num)).mpr ha⟩
  have hax : a*x = 1 := by dsimp [x]; field_simp
  have hrK : r*(1-m)*Y = psi a m-Y := by
    unfold r K
    field_simp [(sub_pos.mpr hm').ne',hY'.ne']
  have hc : (57/100)*(q/Y+ν*r) ≤ 1-m :=
    negative_tail_scaled_weight_bound hm hY hq.le
      (by simpa only [q,neg_mul] using mean_mul_psi a m) hrK
  have hw : (57/100)*(1+δ)*r ≤ curveW d m V s := by
    have hD : 0 < q/Y+ν*r := add_pos_of_pos_of_nonneg (div_pos hq hY') (mul_nonneg hν' hr.le)
    have hVb : (1+δ)*(1-m) ≤ V₀ := by
      unfold V₀ lowerEOriginVariance
      exact le_add_of_nonneg_right (by positivity)
    apply le_trans ((le_div_iff₀ hD).mpr ?_) hBase
    have hb := mul_le_mul_of_nonneg_left hc (mul_nonneg hδ₀.le hr.le)
    have hV' := mul_le_mul_of_nonneg_right hVb hr.le
    nlinarith only [hb,hV']
  have hSplit : (m ≤ 1/16 ∧ 9 ≤ r) ∨ (1/16 ≤ m ∧ 27/4 ≤ r) := by
    have hD : 0 < (1-m)*Y := mul_pos (sub_pos.mpr hm') hY'
    have hYp := mul_le_of_le_one_right (sub_pos.mpr hm').le hY.2
    by_cases hm₀ : m ≤ 1/16
    · refine Or.inl ⟨hm₀, (le_div_iff₀ hD).mpr ?_⟩
      linarith only [tailPsiLowerLow ha hm₀,hYp,hm.1,hY.2]
    · refine Or.inr ⟨le_of_not_ge hm₀, (le_div_iff₀ hD).mpr ?_⟩
      linarith only [tailPsiLowerHigh ha hm.2,hYp,le_of_not_ge hm₀,hY.2]
  change R/s = |R| *x ∧ j = |R| *(1/Y-δ) ∧ (j-1/2)/s = x*(1/2-j) ∧
    x ∈ Icc 0 (1/16) ∧ a*x=1 ∧ 1/Y ∈ Icc 1 (101/100) ∧ δ ∈ Icc (3/5) (28/25) ∧
    ((m ≤ 1/16 ∧ 9 ≤ |R|) ∨ (1/16 ≤ m ∧ 27/4 ≤ |R|)) ∧
    (57/100)*(1+δ)* |R| ≤ curveW d m V s
  rw [habs]
  exact ⟨hdiv',hj,heta,hx,hax,hy,hδ',hSplit,hw⟩

theorem negativeLowerE_tailFirstMeanBand_pointwise {d : ℕ} {a m δ V : ℝ}
    (ha : 16 ≤ a) (hm : m ∈ Icc (0 : ℝ) (7/64))
    (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hV : lowerEOriginVariance m δ ≤ V) (hν : V/(d : ℝ) ≤ lowerEOriginCap m) :
    let s := -a
    let R := kernelRatio m s
    let j := curveJ m δ s
    let A₁ := lowerEOriginA₁ false m
    let A := lowerEOriginA₀ false m+a*A₁
    0 ≤ (j-1/2)/s-lowerEBound m δ+A*(curveW d m V s-(1-j+R/s))-A₁* |R| := by
  intro s R j A₁ A
  obtain ⟨hdiv,hj,heta,hx,hax,hy,hδ',hB,hw⟩ := negativeTailFirstMeanBand_estimates ha hm hδ hV hν
  change R/s = |R| *(1/a) at hdiv
  change j = |R| *(1/(1-Real.exp (-a))-δ) at hj
  change (j-1/2)/s = (1/a)*(1/2-j) at heta
  rw [heta,hj,hdiv]
  have hW (u : ℝ) (hu : u ≤ 57/100) : u*(1+δ)*|R| ≤ curveW d m V s := by
    change (57/100)*(1+δ)*|R| ≤ curveW d m V s at hw
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (by linarith only [hδ'.1])) (abs_nonneg R)).trans hw
  rcases hB with ⟨hm₁,hr⟩ | ⟨_,hr⟩
  · exact tail_scalar (Or.inl ⟨rfl,rfl,rfl⟩) ⟨hm.1,hm₁⟩ hx hδ' hr (hW _ (by norm_num)) hy
      (by linarith only [ha]) hax
  · exact tail_scalar (Or.inr ⟨rfl,rfl,rfl⟩) hm hx hδ' hr (hW _ (by norm_num)) hy
      (by linarith only [ha]) hax

end Chord.AnalyticKernel
