module

public import Chord.RatioHalfJ
public import Chord.RatioCrossingInterval
public import Chord.RatioLogShape
public import Chord.TiltJDeficit

@[expose] public section

/-! The two endpoints control the J ratio for a mean below one half. -/

open Set MeasureTheory

namespace Chord

private theorem logDensityRatio_negative_ordConnected {m δ z : ℝ} (hm₀ : 0 < m)
    (hm₁ : m < 1/2) (hz : 0 < z) :
    {t : ℝ | 0 < t ∧
      kernelDensity (a := 1-m) (sub_pos.mpr (hm₁.trans (by norm_num))) (1-δ) t <
        z*kernelDensity hm₀ δ t}.OrdConnected := by
  have hm₂ : m < 1 := hm₁.trans (by norm_num)
  let S := facingDistance hm₀ hm₂
  let G (s : ℝ) := logSplitSkew m s + ((2-m)/3-δ)*s
  have hl : ConvexOn ℝ (Ioi (0 : ℝ)) (fun s => ((2-m)/3-δ)*s) := by
    refine ⟨convex_Ioi 0,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    ring_nf
    exact le_rfl
  have hG : ConvexOn ℝ (Ioi (0 : ℝ)) G :=
    (strictConvexOn_logSplitSkew hm₀ hm₁).convexOn.add hl
  let F (t : ℝ) := kernelDensity (sub_pos.mpr hm₂) (1-δ) t
  let H (t : ℝ) := kernelDensity hm₀ δ t
  have he (t : ℝ) (ht : 0 < t) : F t < z*H t ↔ G (S t) < Real.log z := by
    have hH := kernelDensity_pos hm₀ δ ht
    have hF := kernelDensity_pos (sub_pos.mpr hm₂) (1-δ) ht
    rw [← div_lt_iff₀ hH,← Real.log_lt_log_iff (div_pos hF hH) hz]
    exact (kernelDensity_log_ratio hm₀ hm₂ ht).symm ▸ Iff.rfl
  have hm (t : ℝ) (ht : 0 < t) : 0 < S t :=
    add_pos (halfKernelInverse_spec (sub_pos.mpr hm₂) ht).1 (halfKernelInverse_spec hm₀ ht).1
  let K := {s ∈ Ioi (0 : ℝ) | G s < Real.log z}
  have hK : K.OrdConnected := (hG.convex_lt _).ordConnected
  have hS := (facingDistance_strictMonoOn hm₀ hm₂).monotoneOn
  refine ⟨fun x hx y hy t ht => ?_⟩
  have hx' : 0 < x := hx.1
  have hy' : 0 < y := hy.1
  have ht' : 0 < t := hx'.trans_le ht.1
  have hKx : S x ∈ K := ⟨hm x hx',(he x hx').mp hx.2⟩
  have hKy : S y ∈ K := ⟨hm y hy',(he y hy').mp hy.2⟩
  have hKt : S t ∈ K := hK.out hKx hKy
    ⟨hS hx' ht' ht.1,hS ht' hy' ht.2⟩
  exact ⟨ht',(he t ht').mpr hKt.2⟩

theorem kernelDensity_weight_integrable {a : ℝ} (ha : 0 < a)
    {d : ℕ} {q v : ℝ} (hv : 0 < v) (hi : a+q-1 < ((d+1 : ℕ) : ℝ)*a) :
    IntegrableOn (fun t => ratioWeight d v t*kernelDensity ha q t) (Ioi 0) := by
  have hI := integrableOn_halfKernel_power ha.le hv hi
  have hI' : IntegrableOn (fun s => ratioWeight d v (halfKernel a s)*Real.exp ((a+q-1)*s)) (Ioi 0) := by
    have h := hI.const_mul v⁻¹
    have he : (fun s => ratioWeight d v (halfKernel a s)*Real.exp ((a+q-1)*s)) =
        (fun s => v⁻¹*(v*Real.exp ((a+q-1)*s)/(1+v*halfKernel a s)^(d+1))) := by
      funext s
      unfold ratioWeight
      simp only [div_eq_mul_inv,one_mul]
      rw [mul_assoc v, ← mul_assoc (v⁻¹) v,inv_mul_cancel₀ hv.ne',one_mul,mul_comm]
    rw [he]
    exact h
  have H := integrableOn_halfKernel_change ha _ _ hI'
  simpa only [kernelDensity,mul_div_assoc] using H

theorem J_ratio_endpoint_low_mean {d : ℕ} {m δ a b c : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1/2) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hp : 1-m+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*(1-m))
    (hn : m+δ-1 < ((d+1 : ℕ) : ℝ)*m) :
    halfJ d (1-m) (1-δ) b/halfJ d m δ b ≤
      max (halfJ d (1-m) (1-δ) a/halfJ d m δ a)
        (halfJ d (1-m) (1-δ) c/halfJ d m δ c) := by
  have hm₂ : m < 1 := hm₁.trans (by norm_num)
  let P (v : ℝ) := halfJ d (1-m) (1-δ) v
  let N (v : ℝ) := halfJ d m δ v
  let z := P b/N b
  let F (t : ℝ) := kernelDensity (sub_pos.mpr hm₂) (1-δ) t
  let H (t : ℝ) := kernelDensity hm₀ δ t
  let Q (t : ℝ) := F t-z*H t
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hP (v : ℝ) (hv : 0 < v) : 0 < P v := halfJ_pos (sub_nonneg.mpr hm₂.le) hv hp
  have hN (v : ℝ) (hv : 0 < v) : 0 < N v := halfJ_pos hm₀.le hv hn
  have hz : 0 < z := div_pos (hP b hb) (hN b hb)
  have hconnected : {t : ℝ | 0 < t ∧ Q t < 0}.OrdConnected := by
    simp only [Q,sub_neg]
    exact logDensityRatio_negative_ordConnected hm₀ hm₁ hz
  have hIF (v : ℝ) (hv : 0 < v) : IntegrableOn (fun t => ratioWeight d v t*F t) (Ioi 0) :=
    kernelDensity_weight_integrable (sub_pos.mpr hm₂) hv hp
  have hIH (v : ℝ) (hv : 0 < v) : IntegrableOn (fun t => ratioWeight d v t*H t) (Ioi 0) :=
    kernelDensity_weight_integrable hm₀ hv hn
  have hIQ (v : ℝ) (hv : 0 < v) : IntegrableOn (fun t => ratioWeight d v t*Q t) (Ioi 0) := by
    convert (hIF v hv).sub ((hIH v hv).const_mul z) using 1
    funext t
    dsimp [Q]
    ring
  have he (v : ℝ) (hv : 0 < v) :
      v*(∫ t in Ioi 0, ratioWeight d v t*Q t) = P v-z*N v := by
    have heq (t : ℝ) : ratioWeight d v t*Q t =
        ratioWeight d v t*F t-z*(ratioWeight d v t*H t) := by dsimp [Q]; ring
    simp_rw [heq]
    rw [integral_sub (hIF v hv) ((hIH v hv).const_mul z),integral_const_mul]
    have hP' : P v = v*(∫ t in Ioi 0, ratioWeight d v t*F t) := by
      unfold P
      rw [halfJ_change (sub_pos.mpr hm₂)]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only [F,ratioWeight]
      simp only [div_eq_mul_inv,one_mul,mul_comm]
    have hN' : N v = v*(∫ t in Ioi 0, ratioWeight d v t*H t) := by
      unfold N
      rw [halfJ_change hm₀]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only [H,ratioWeight]
      simp only [div_eq_mul_inv,one_mul,mul_comm]
    rw [hP',hN']
    ring
  have hB : (∫ t in Ioi 0, ratioWeight d b t*Q t) = 0 := by
    have h := he b hb
    have hz' : z*N b = P b := div_mul_cancel₀ _ (hN b hb).ne'
    rw [hz',sub_self,mul_eq_zero] at h
    exact h.resolve_left hb.ne'
  have H' := weighted_endpoint_bound_of_connected_negative d ha.le hab hbc Q hconnected
    (hIQ a ha) (hIQ b hb) (hIQ c hc) hB
  have hconcl {v : ℝ} (hv : 0 < v) (h : 0 ≤ ∫ t in Ioi 0, ratioWeight d v t*Q t) :
      z ≤ P v/N v := by
    apply (le_div_iff₀ (hN v hv)).mpr
    have H := mul_nonneg hv.le h
    rw [he v hv] at H
    exact sub_nonneg.mp H
  rcases H' with h | h
  · exact (hconcl ha h).trans (le_max_left _ _)
  · exact (hconcl hc h).trans (le_max_right _ _)

end Chord
