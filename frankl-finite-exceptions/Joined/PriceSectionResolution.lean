module

public import Joined.PriceCenteredSection
public import Joined.PriceSphereSlab

@[expose] public section

/-! A section dimension depending only on the cap and score parameters. -/

open Filter
open scoped Topology
noncomputable section

namespace Diffuse

theorem price_section_resolution_choice (H A η : ℝ) (q : ℕ)
    (hH : 2 ≤ H) (hA : 1 ≤ A) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ (n : ℕ) (a R c : ℝ), 4 ≤ n ∧ 0 < a ∧ 0 < R ∧ 0 < c ∧
      H*(2*(a*R)+1/R^2) ≤ 1/4 ∧
      c < (η/(8*A))*(a/Real.sqrt (n:ℝ))/8 ∧
      c ≤ (a/Real.sqrt (n:ℝ))/4 ∧
      let U := H^2*Real.sqrt (1/(n:ℝ))
      let V := (H+1)^2*Real.sqrt ((1/(n:ℝ))*(3/(n*(n+2))))
      U/(η/(8*A))^2+(q:ℝ)*(A^2*U/(η/8)^2)+V/c^2 < 1 := by
  let κ := η/(8*A)
  let R := Real.sqrt (8*H)
  let a := 1/(16*H*R)
  let K := κ*a/16
  have hH₀ : 0 < H := by linarith
  have hA₀ : 0 < A := by linarith
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ₁ : κ ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity : 0 < 8*A)).mpr
    linarith only [hη₁,hA]
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have ha : 0 < a := by unfold a; positivity
  have hK : 0 < K := by unfold K; positivity
  have hR₂ : R^2 = 8*H := Real.sq_sqrt (by positivity)
  have hSlab : H*(2*(a*R)+1/R^2) ≤ 1/4 := by
    rw [hR₂]
    unfold a
    field_simp [hH₀.ne',hR.ne']
    <;> linarith
  let U (n : ℕ) := H^2*Real.sqrt (1/(n:ℝ))
  let V' (n : ℕ) := ((H+1)^2*Real.sqrt 3/K^2)*Real.sqrt (1/((n:ℝ)+2))
  have hi : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hj : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+2)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by positivity)) tendsto_natCast_atTop_atTop
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp h
  have hU : Tendsto U atTop (𝓝 0) := by
    simpa only [U,Real.sqrt_zero,mul_zero] using hi.sqrt.const_mul (H^2)
  have hV : Tendsto V' atTop (𝓝 0) := by
    simpa only [V',Real.sqrt_zero,mul_zero] using hj.sqrt.const_mul ((H+1)^2*Real.sqrt 3/K^2)
  have htot : Tendsto (fun n => U n/κ^2+(q:ℝ)*(A^2*U n/(η/8)^2)+V' n) atTop (𝓝 0) := by
    have hu := ((hU.const_mul (A^2)).div_const ((η/8)^2)).const_mul (q:ℝ)
    simpa only [zero_div,mul_zero,add_zero] using ((hU.div_const (κ^2)).add hu).add hV
  obtain ⟨n,hn,hsmall⟩ := (eventually_ge_atTop 4 |>.and (htot.eventually (gt_mem_nhds zero_lt_one))).exists
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn₀
  let c := K/Real.sqrt (n:ℝ)
  have hc : 0 < c := div_pos hK hs
  refine ⟨n,a,R,c,hn,ha,hR,hc,hSlab,?_,?_,?_⟩
  · change K/Real.sqrt (n:ℝ) < κ*(a/Real.sqrt (n:ℝ))/8
    have he : K/Real.sqrt (n:ℝ) = κ*(a/Real.sqrt (n:ℝ))/16 := by unfold K; ring
    rw [he]
    have h := mul_pos hκ (div_pos ha hs)
    linarith only [h]
  · change (κ*a/16)/Real.sqrt (n:ℝ) ≤ (a/Real.sqrt (n:ℝ))/4
    have h := mul_le_mul_of_nonneg_right hκ₁ (div_nonneg ha.le hs.le)
    calc
      _ = κ*(a/Real.sqrt (n:ℝ))/16 := by ring
      _ ≤ (a/Real.sqrt (n:ℝ))/4 := by nlinarith only [h,div_nonneg ha.le hs.le]
  · have hCalc : ((H+1)^2*Real.sqrt ((1/(n:ℝ))*(3/(n*(n+2)))))/c^2 = V' n := by
      unfold c V'
      rw [div_pow,Real.sq_sqrt hn₀.le]
      have ht : ((1/(n:ℝ))*(3/(n*(n+2)))) = (1/(n:ℝ))^2*(3/((n:ℝ)+2)) := by
        field_simp
      rw [ht,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),Real.sqrt_div (by norm_num : 0 ≤ (3:ℝ))]
      rw [Real.sqrt_div (by norm_num : 0 ≤ (1:ℝ)),Real.sqrt_one]
      simp only [one_div]
      field_simp
    change U n/κ^2+(q:ℝ)*(A^2*U n/(η/8)^2)+_ < 1
    rwa [hCalc]

end Diffuse
