module

public import Joined.WindowRepairs.NodeLoss

@[expose] public section

/-! Bounds for one displacement at any size: 12.2(a), 12.3 and their interpolation. -/

namespace WindowRepairs

universe u₁ u₂

open Finset Filter Window WindowHomogeneous WindowMerge MeasureTheory
open scoped BigOperators Topology

variable {N K : ℕ} {I : Type u₁} {O : Type u₂} [Fintype I] [Fintype O] [DecidableEq I]
  [DecidableEq O] {v : Fin N → ℝ}

theorem tilt_mono {l t : ℝ} (hl : 0 < l) (hv : ∀ i j, |t/l*(v i-v j)| ≤ 1)
    {f g : Row N → ℝ} (hf : ∀ U, f U ≤ g U) :
    tiltedPoolExpect (K := K) (I := I) (O := O) v l t f ≤
      tiltedPoolExpect (K := K) (I := I) (O := O) v l t g := by
  have h := tilt_nonneg (K := K) (I := I) (O := O) hl hv (f := fun U => g U-f U)
    fun U => sub_nonneg.mpr (hf U)
  rw [pool_tilt_sum] at h ⊢
  rw [pool_tilt_sum]
  simp only [sub_mul,sum_sub_distrib] at h
  linarith

/-- 12.2(a). -/
theorem tilt_square {l d a τ γ s : ℝ} (hP : PoolData K I O v l d a τ) (ha : 0 < a)
    (hγ : 0 < γ) (hl : l = γ*a*d) (hs : |s| * τ ≤ γ*a/2) (E : Row N → Prop) :
    (tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d) fun U => ind (E U))^2 ≤
      rowAvg (K+Fintype.card I) univ (fun U => ind (E U))*Real.exp (16*s^2/(γ*a)) := by
  classical
  have hd := hP.d_pos
  have hne := hP.ordered
  have hl₀ : 0 < l := by rw [hl]; positivity
  have hN : 0 < N := by
    have h₁ := hP.size; have h₂ := hP.part
    rw [h₁] at h₂
    have : 0 < a*d := by positivity
    have : (0:ℝ) < N := by linarith
    exact_mod_cast this
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h := pool_event_transfer (K := K) (I := I) (O := O) hN v (-s/(γ*a)) l hl₀ hP.cap
    (fun i => ?_) E
  · have hc : -s/(γ*a)*l = -s*d := by rw [hl]; field_simp
    have hind : (fun U => if E U then (1:ℝ) else 0) = fun U => ind (E U) := by
      funext U; unfold ind; split_ifs <;> rfl
    dsimp only at h
    rw [hc,hind] at h
    refine h.trans ?_
    have he := reference_pool_uniform (K := K) (I := I) (O := O) (fun U => ind (E U))
    change poolExpect (K := K) (I := I) (O := O) (fun U => ind (E U)) 1 = rowAvg _ univ _ at he
    rw [he]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (rowAvg_nonneg fun _ _ _ => ind_nonneg _)
    have hV : (∑ i, (v i)^2)/N ≤ 1/d := by
      rw [div_le_div_iff₀ hN' hd]; linarith [hP.norm]
    calc
      _ ≤ 16*l*(-s/(γ*a))^2*(1/d) := by gcongr
      _ = _ := by rw [hl]; field_simp
  · have h₁ : |-s/(γ*a)*v i| ≤ 1/2 := by
      rw [abs_mul,abs_div,abs_neg,abs_of_pos (by positivity : 0 < γ*a),div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (hP.bound i) (abs_nonneg s)
      linarith
    have h₂ := abs_le.mp h₁
    nlinarith

/-- 12.3 for an event with `|W| ≤ C₀a`. -/
theorem tilt_tail {l d a τ γ s S C₀ : ℝ} (hP : PoolData K I O v l d a τ) (ha : 0 < a)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1/5) (hl : l = γ*a*d) (hN : 12 ≤ N) (hs : |s| ≤ a*S)
    (hC₀ : 0 < C₀) (h₁ : S*τ ≤ γ/64) (h₂ : 16*S^2 ≤ γ*d) {E : Row N → Prop}
    (hE : ∀ U, E U → |score v U| ≤ C₀*a) :
    (tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d) fun U => ind (E U)) ≤
      4*Real.exp (C₀^2*a/144)*Real.exp (-(s^2/(576*a))) := by
  classical
  have hd := hP.d_pos
  have hne := hP.ordered
  have hl₀ : 0 < l := by rw [hl]; positivity
  have hS : 0 ≤ S := by
    by_contra hh; push Not at hh
    have := abs_nonneg s; nlinarith
  have hτ : 0 ≤ τ := by
    have : 0 < N := by omega
    exact (abs_nonneg _).trans (hP.bound ⟨0,this⟩)
  have hsτ : |s| * τ ≤ γ*a/64 := by
    calc
      _ ≤ a*S*τ := mul_le_mul_of_nonneg_right hs hτ
      _ = a*(S*τ) := by ring
      _ ≤ a*(γ/64) := mul_le_mul_of_nonneg_left h₁ ha.le
      _ = _ := by ring
  have hv : ∀ i j, |-s*d/l*(v i-v j)| ≤ 1 := fun i j => by
    have h₃ : |v i-v j| ≤ 2*τ := by linarith [abs_sub (v i) (v j),hP.bound i,hP.bound j]
    have h₄ : |-s*d/l| = |s|/(γ*a) := by
      rw [hl,abs_div,abs_mul,abs_neg,abs_of_pos hd,abs_of_pos (by positivity : 0 < γ*a*d)]
      field_simp
    rw [abs_mul,h₄,div_mul_eq_mul_div,div_le_one (by positivity)]
    have := mul_le_mul_of_nonneg_left h₃ (abs_nonneg s)
    have : 0 < γ*a := by positivity
    linarith
  rw [mul_assoc,← Real.exp_add]
  rcases le_or_gt (2*C₀*a) |s| with hbig | hsmall
  · have h₅ := tilted_linear_score_tail_scaled hN (K := K) (I := I) (O := O) v a d τ s l S γ
      (|s|/2) ha hd hτ hS hγ hl hP.size hP.bound hP.zero hP.norm hP.cap ?_
      (by nlinarith) (by positivity) (by nlinarith) h₁ (by linarith) h₂
    · refine (tilt_mono hl₀ hv fun U => ?_).trans (h₅.trans ?_)
      · by_cases hU : E U
        · rw [ind_true hU,ite_eq_left]
          have h₆ := hE U hU
          change |s|/2 ≤ |score v U+s|
          have := abs_sub_abs_le_abs_sub s (-score v U)
          rw [abs_neg,sub_neg_eq_add,add_comm s] at this
          linarith
        · rw [ind_false hU]; split_ifs <;> norm_num
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have : -(|s|/2)^2/(144*a) = -(s^2/(576*a)) := by
          rw [div_pow,sq_abs]; field_simp; ring
        rw [this]
        have : 0 ≤ C₀^2*a/144 := by positivity
        linarith
    · have h₆ : (⌊l+l⌋₊:ℝ) ≤ l+l := Nat.floor_le (by positivity)
      have h₇ : 5*(a*d) ≤ 3*N := by rw [← hP.size]; exact hP.part
      have h₈ : l ≤ 1/5*(a*d) := by
        rw [hl,mul_assoc]; exact mul_le_mul_of_nonneg_right hγ₁ (by positivity)
      have : (4:ℝ)*⌊l+l⌋₊ ≤ N := by linarith
      exact_mod_cast this
  · have h₃ : tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d) (fun U => ind (E U)) ≤ 1 := by
      rw [← tilted_pool_mass (K := K) (I := I) (O := O) v l (-s*d) hP.cap]
      exact tilt_mono hl₀ hv fun U => ind_le_one _
    have h₄ : 0 ≤ C₀^2*a/144+-(s^2/(576*a)) := by
      have h₅ : s^2 ≤ (2*C₀*a)^2 := by
        rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) hsmall.le 2
      have h₆ : s^2/(576*a) ≤ C₀^2*a/144 := by
        rw [div_le_iff₀ (by positivity)]
        calc
          s^2 ≤ (2*C₀*a)^2 := h₅
          _ = _ := by ring
      linarith
    have := Real.one_le_exp h₄
    linarith

/-- Interpolation of the two bounds. -/
theorem interpolate {p ω A z a γ : ℝ} (hp : 0 ≤ p) (hω : 0 ≤ ω) (hA : 1 ≤ A) (ha : 0 < a)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (h₁ : p^2 ≤ ω*Real.exp (16*z^2/(γ*a)))
    (h₂ : p ≤ A*Real.exp (-(z^2/(576*a)))) :
    p ≤ ω^(γ/36864)*A*Real.exp (-(z^2/(2304*a))) := by
  set θ := γ/36864 with hθ
  have hθ₀ : 0 < θ := by positivity
  have hθ₁ : 2*θ ≤ 1/2 := by rw [hθ]; linarith
  rcases hp.eq_or_lt with hp₀ | hp₀
  · rw [← hp₀]; positivity
  have h₃ : p = (p^2)^θ*p^(1-2*θ) := by
    rw [← Real.rpow_natCast p 2,← Real.rpow_mul hp,← Real.rpow_add hp₀]
    norm_num
  have hz : 0 ≤ z^2/a := by positivity
  calc
    p = (p^2)^θ*p^(1-2*θ) := h₃
    _ ≤ (ω*Real.exp (16*z^2/(γ*a)))^θ*(A*Real.exp (-(z^2/(576*a))))^(1-2*θ) := by
      gcongr; linarith
    _ = ω^θ*A^(1-2*θ)*Real.exp (16*z^2/(γ*a)*θ+-(z^2/(576*a))*(1-2*θ)) := by
      rw [Real.mul_rpow hω (Real.exp_pos _).le,Real.mul_rpow (by linarith) (Real.exp_pos _).le,
        ← Real.exp_mul,← Real.exp_mul,Real.exp_add]
      ring
    _ ≤ _ := by
      have h₄ : A^(1-2*θ) ≤ A := by
        nth_rewrite 2 [← Real.rpow_one A]
        exact Real.rpow_le_rpow_of_exponent_le hA (by linarith)
      have h₅ : 16*z^2/(γ*a)*θ+-(z^2/(576*a))*(1-2*θ) ≤ -(z^2/(2304*a)) := by
        have e₁ : 16*z^2/(γ*a)*θ = z^2/a*(1/2304) := by rw [hθ]; field_simp; ring
        have e₂ : z^2/(576*a) = z^2/a*(1/576) := by field_simp
        have e₃ : z^2/(2304*a) = z^2/a*(1/2304) := by field_simp
        rw [e₁,e₂,e₃]; nlinarith
      gcongr

end WindowRepairs
