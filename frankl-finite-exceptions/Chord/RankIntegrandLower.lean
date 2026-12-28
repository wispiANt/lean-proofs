module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

open Set MeasureTheory

namespace Chord

noncomputable def rankIntegrand (n m : ℕ) (q t : ℝ) : ℝ :=
  (1+t/((n : ℝ)-q))^n*(1-t/((m : ℝ)+q))^(m-1)

noncomputable def rankLogLower (n m : ℕ) (q t : ℝ) : ℝ :=
  (q*t-t^2/2)/(n : ℝ)+((1+q)*t-t^2/2)/((m : ℝ)+q)

theorem rankIntegrand_ge_exp_lower {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {q t : ℝ}
    (hq : 0 ≤ q) (hqn : q < n) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.exp (rankLogLower n m q t) ≤ rankIntegrand n m q t := by
  let N : ℝ := n
  let M : ℝ := m
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hM : 1 ≤ M := Nat.one_le_cast.mpr hm
  have hU : 0 < N-q := sub_pos.mpr hqn
  have hW : 0 < M+q := by linarith
  let U (x : ℝ) := 1+x/(N-q)
  let W (x : ℝ) := 1-x/(M+q)
  let G (x : ℝ) := N*Real.log (U x)+(M-1)*Real.log (W x)-rankLogLower n m q x
  have hUx (x : ℝ) (hx : x ∈ Icc 0 t) : 0 < U x :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hx.1 hU.le)
  have hWx (x : ℝ) (hx : x ∈ Icc 0 t) : 0 < W x :=
    sub_pos.mpr ((div_lt_one hW).mpr (by linarith only [hx.2,ht.2,hM,hq]))
  have hc : ContinuousOn G (Icc 0 t) := by
    have h₁ : Continuous U := by dsimp [U]; fun_prop
    have h₂ : Continuous W := by dsimp [W]; fun_prop
    have h₃ : Continuous (rankLogLower n m q) := by unfold rankLogLower; fun_prop
    exact ((h₁.continuousOn.log (fun x hx => (hUx x hx).ne')).const_mul N |>.add
      ((h₂.continuousOn.log (fun x hx => (hWx x hx).ne')).const_mul (M-1))).sub h₃.continuousOn
  let D (x : ℝ) := N/(N-q+x)-(M-1)/(M+q-x)-((q-x)/N+(1+q-x)/(M+q))
  have hD (x : ℝ) (hx : x ∈ Icc 0 t) : HasDerivAt G (D x) x := by
    have h₁ : HasDerivAt U (1/(N-q)) x := by
      unfold U
      exact ((hasDerivAt_id x).div_const _).const_add _
    have h₂ : HasDerivAt W (-(1/(M+q))) x := by
      unfold W
      exact ((hasDerivAt_id x).div_const _).const_sub 1
    have h₃ : HasDerivAt (rankLogLower n m q) ((q-x)/N+(1+q-x)/(M+q)) x := by
      have h := hasDerivAt_id x
      have hsq := (h.pow 2).div_const 2
      have hpos := (((h.const_mul q).sub hsq).div_const N).add (((h.const_mul (1+q)).sub hsq).div_const (M+q))
      convert hpos using 1
      · funext y
        simp only [rankLogLower,N,M,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,id_eq]
      · simp [N,M]
    have hh := (((h₁.log (hUx x hx).ne').const_mul N).add
      ((h₂.log (hWx x hx).ne').const_mul (M-1))).sub h₃
    convert hh using 1
    dsimp only [D,U,W]
    have hU' : 0 < N-q+x := add_pos_of_pos_of_nonneg hU hx.1
    have hW' : 0 < M+q-x := by linarith only [hM,hq,hx.2,ht.2]
    field_simp [hU.ne',hW.ne',hU'.ne',hW'.ne',hN.ne']
    ring
  have hd (x : ℝ) (hx : x ∈ Icc 0 t) : 0 ≤ D x := by
    have hU' : 0 < N-q+x := add_pos_of_pos_of_nonneg hU hx.1
    have hW' : 0 < M+q-x := by linarith only [hM,hq,hx.2,ht.2]
    have h₁ : 1+(q-x)/N ≤ N/(N-q+x) := by
      apply (le_div_iff₀ hU').mpr
      apply (mul_le_mul_iff_right₀ hN).mp
      rw [← mul_assoc,mul_add N 1 ((q-x)/N),mul_one,mul_div_cancel₀ _ hN.ne']
      nlinarith only [sq_nonneg (x-q)]
    have h₂ : (1+q-x)/(M+q) ≤ (1+q-x)/(M+q-x) :=
      div_le_div_of_nonneg_left (by linarith only [hq,hx.2,ht.2]) hW'
        (sub_le_self _ hx.1)
    have h₃ : (1+q-x)/(M+q-x) = 1-(M-1)/(M+q-x) := by
      field_simp [hW'.ne']
      ring
    rw [h₃] at h₂
    dsimp only [D]
    linarith only [h₁,h₂]
  have hmG : MonotoneOn G (Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hc
    · exact fun x hx => (hD x (interior_subset hx)).hasDerivWithinAt
    · exact fun x hx => hd x (interior_subset hx)
  have hG := hmG ⟨le_rfl,ht.1.le⟩ ⟨ht.1.le,le_rfl⟩ ht.1.le
  have hG₀ : G 0 = 0 := by simp [G,U,W,rankLogLower]
  rw [hG₀] at hG
  have h := Real.exp_le_exp.mpr (sub_nonneg.mp hG)
  have hMm : (M-1) = ((m-1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm, Nat.cast_one]
  rw [show N = (n : ℝ) from rfl,hMm,Real.exp_add,mul_comm (n : ℝ),← Real.rpow_def_of_pos
    (hUx t ⟨ht.1.le,le_rfl⟩),Real.rpow_natCast,mul_comm (((m-1 : ℕ) : ℝ)),← Real.rpow_def_of_pos
    (hWx t ⟨ht.1.le,le_rfl⟩),Real.rpow_natCast] at h
  exact h

theorem integral_rankIntegrand_gt_lower {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {q : ℝ} (hq : 0 ≤ q) (hqn : q < n) :
    1+(q/2-1/6)/(n : ℝ)+(q/2+1/3)/((m : ℝ)+q) <
      ∫ t in (0 : ℝ)..1, rankIntegrand n m q t := by
  let f (t : ℝ) := 1+rankLogLower n m q t
  let g := rankIntegrand n m q
  have hf : Continuous f := by dsimp [f,rankLogLower]; fun_prop
  have hg : Continuous g := by unfold g rankIntegrand; fun_prop
  have hpt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : f t ≤ g t :=
    by simpa only [f,g,add_comm (1 : ℝ)] using
      (Real.add_one_le_exp _).trans (rankIntegrand_ge_exp_lower hn hm hq hqn ht)
  have hclosed : Icc (0 : ℝ) 1 ⊆ {t | f t ≤ g t} := by
    rw [← closure_Ioo zero_ne_one]
    exact closure_minimal (fun t ht => hpt t ht) (isClosed_le hf hg)
  have hstrict : ∃ t ∈ Icc (0 : ℝ) 1, f t < g t := by
    let A := q/(n : ℝ)+(1+q)/((m : ℝ)+q)
    let B := 1/((2 : ℝ)*n)+1/(2*((m : ℝ)+q))
    have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hM : 0 < (m : ℝ)+q := add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hm) hq
    have hA : 0 < A := add_pos_of_nonneg_of_pos (div_nonneg hq hN.le) (div_pos (by positivity) hM)
    have hB : 0 < B := add_pos (one_div_pos.mpr (mul_pos (by norm_num) hN))
      (one_div_pos.mpr (mul_pos (by norm_num) hM))
    let t := min (1/2) (A/(2*B))
    have ht₀ : 0 < t := lt_min (by norm_num) (div_pos hA (by positivity))
    have ht₁ : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hBt : B*t ≤ A/2 := by
      have he := mul_le_mul_of_nonneg_left (min_le_right (1/2 : ℝ) (A/(2*B))) hB.le
      dsimp [t]
      apply he.trans
      rw [div_eq_mul_inv,← mul_assoc,show B*A = (A/2)*(2*B) by ring,mul_assoc,
        mul_inv_cancel₀ (mul_ne_zero (by norm_num) hB.ne'),mul_one]
    have hpoly : rankLogLower n m q t = t*(A-B*t) := by
      dsimp only [rankLogLower,A,B]
      field_simp [hN.ne',hM.ne']
      ring
    have hp : 0 < rankLogLower n m q t := by
      rw [hpoly]
      exact mul_pos ht₀ (by linarith only [hA,hBt])
    exact ⟨t,⟨ht₀.le,ht₁.le⟩,by
      dsimp [f]
      rw [add_comm]
      exact (Real.add_one_lt_exp hp.ne').trans_le
        (rankIntegrand_ge_exp_lower hn hm hq hqn ⟨ht₀,ht₁⟩)⟩
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one hf.continuousOn hg.continuousOn
      (fun t ht => hclosed (Ioc_subset_Icc_self ht)) hstrict
  have he : (∫ t in (0 : ℝ)..1, f t) = 1+(q/2-1/6)/(n : ℝ)+(q/2+1/3)/((m : ℝ)+q) := by
    have hform (t : ℝ) : f t = 1+((q*t-t^2/2)*(n : ℝ)⁻¹)+(((1+q)*t-t^2/2)*((m : ℝ)+q)⁻¹) := by
      simp only [f,rankLogLower,div_eq_mul_inv]
      ring
    simp_rw [hform]
    repeat first
      | rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop)]
      | rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop)]
      | rw [intervalIntegral.integral_mul_const]
      | rw [intervalIntegral.integral_const_mul]
      | rw [intervalIntegral.integral_div]
    norm_num [integral_id,integral_pow,intervalIntegral.integral_const]
    ring
  rwa [he] at h

end Chord
