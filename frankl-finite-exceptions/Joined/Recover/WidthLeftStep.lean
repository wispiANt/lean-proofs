module

public import Joined.Recover.WidthStepBounds
public import Joined.Recover.WidthStepCommon

@[expose] public section

namespace Window.Recover

set_option maxHeartbeats 1200000 in
/-- A uniform left-tail contraction, including the endpoint where the
left hit mean is too small for a useful relative log approximation. -/
theorem width_left_step :
    ∃ C > 0, ∀ (a : Parameters) (j : ℕ) (ρ : ℝ),
      a.Valid → 0 ≤ a.u → 0 < a.d → j < a.d → width a (j+1) ≤ a.n →
      0 < pureAtom a j → 0 < pureAtom a (j+1) →
      8 ≤ a.r → 0 < ρ → ρ ≤ 1/8 → 32/(a.r : ℝ)^2 ≤ ρ →
      40 ≤ a.lam → 0 < a.ϑ → a.ϑ ≤ 1/4 → 18*C ≤ a.lam →
      8*C*(4*Real.exp 3+9) ≤ ρ*a.lam*a.ϑ →
      (width a (j+1) : ℝ) ≤ (1-ρ)*a.w →
      pureAtom a j ≤ Real.exp (-(ρ/8*a.ϑ^2))*pureAtom a (j+1) := by
  obtain ⟨C,hC,hlog⟩ := avoidance_log
  refine ⟨C,hC,?_⟩
  intro a j ρ ha hu hd hj hw hAtom₁ hAtom₂ hr hρ hρ1 hrρ hL hv hv1 hCLam hbudget hLeft
  let v := a.ϑ
  let p₁ := oneHit (width a (j+1)) (j+1) a.r
  let p₂ := oneHit (a.n-width a j) (a.d-j) a.r
  let α := leftDisp a j
  let β := rightDisp a j
  let N₁ := width a (j+1)
  let N₂ := a.n-width a j
  let L₁ := j+1
  let L₂ := a.d-j
  let lam := a.lam
  have hLam : 0 < lam := by linarith only [hL]
  obtain ⟨hp₁,hp₂,hRatio⟩ := width_positive_hits a (by omega) hj hw hAtom₁ hAtom₂
  obtain ⟨hα,hα₁,hβ,hL₁,hL₂,hLamβ⟩ := width_sample_sizes a ha hu hj hw
  obtain ⟨hαv,hβv⟩ := width_sample_left a ha hu hd hw hρ (by linarith) hLeft
  have ⟨hμ₁,hμ₂⟩ := width_adjacent_means a ha hj hw
  change 0 < p₁ at hp₁
  change 0 < p₂ at hp₂
  change pureAtom a (j+1)/pureAtom a j=p₂/p₁ at hRatio
  change 0 < α at hα
  change α < 1 at hα₁
  change 0 < β at hβ
  change (L₁ : ℝ) = lam*(1-α)/α at hL₁
  change lam/β ≤ L₂ at hLamβ
  change v ≤ (1-ρ)*α at hαv
  change β ≤ v at hβv
  change hitMean N₁ L₁ a.r = 1-α at hμ₁
  change hitMean N₂ L₂ a.r = 1+β at hμ₂
  have hrp : (0 : ℝ) < a.r := by exact_mod_cast (by omega : 0 < a.r)
  have hrR : (8 : ℝ) ≤ a.r := by exact_mod_cast hr
  have ht : 40*(a.r : ℝ) ≤ a.t := (le_div_iff₀ hrp).mp hL
  have htN : 40*a.r ≤ a.t := by exact_mod_cast ht
  have hN₁ : 4*a.r ≤ N₁ := by
    have h : a.t ≤ N₁ := Nat.le_add_right _ _
    omega
  have hB : β ≤ 1/4 := hβv.trans hv1
  have hN₂ : 4*a.r ≤ N₂ := by
    have hS : width a (j+1) = width a j+a.r := by simp [width,Nat.mul_succ,Nat.add_assoc]
    have hNp : (0 : ℝ) < N₂ := by
      dsimp [N₂]
      exact_mod_cast (by omega : 0 < a.n-width a j)
    have hEq : β*N₂ = (a.t : ℝ)+a.u := div_mul_cancel₀ _ hNp.ne'
    have hu' : (0 : ℝ) ≤ a.u := by exact_mod_cast hu
    have hh := mul_le_mul_of_nonneg_right hB hNp.le
    exact_mod_cast (show (4 : ℝ)*a.r ≤ N₂ by linarith only [ht,hEq,hu',hh,hNp,hrp])
  have hL₁p : 0 < L₁ := by dsimp [L₁]; omega
  have hL₂p : 0 < L₂ := by dsimp [L₂]; omega
  have hL₁R : (0 : ℝ) < L₁ := by exact_mod_cast hL₁p
  have hL₂R : (0 : ℝ) < L₂ := by exact_mod_cast hL₂p
  have hInv₂ : 1/(L₂ : ℝ) ≤ v/lam := by
    have hh := (div_le_iff₀ hβ).mp hLamβ
    rw [div_le_div_iff₀ hL₂R hLam,one_mul]
    exact hh.trans (by simpa only [mul_comm β] using mul_le_mul_of_nonneg_right hβv hL₂R.le)
  have hμ₁u : 1-α ≤ (a.r : ℝ)/((4 : ℕ) : ℝ) := by norm_num; linarith only [hrR,hα]
  have hμ₂u : 1+β ≤ (a.r : ℝ)/((4 : ℕ) : ℝ) := by norm_num; linarith only [hrR,hB]
  have he₁ := hlog N₁ L₁ a.r (by omega) hN₁ hL₁p (hμ₁.symm ▸ hμ₁u)
  have he₂ := hlog N₂ L₂ a.r (by omega) hN₂ hL₂p (hμ₂.symm ▸ hμ₂u)
  rw [hμ₁] at he₁
  rw [hμ₂] at he₂
  change |Real.log p₁-hitLogProfile a.r (1-α)| ≤ C*(1+(1-α))^2/L₁ at he₁
  change |Real.log p₂-hitLogProfile a.r (1+β)| ≤ C*(1+(1+β))^2/L₂ at he₂
  have hE₂ : C*(1+(1+β))^2/L₂ ≤ 9*C*v/lam := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 1+(1+β) by linarith) (show 1+(1+β) ≤ 3 by linarith only [hB]) 2
    norm_num at hh
    have hh' := mul_le_mul_of_nonneg_left hh hC.le
    have hp := mul_le_mul_of_nonneg_right hh' (show 0 ≤ 1/(L₂ : ℝ) by positivity)
    have hq := mul_le_mul_of_nonneg_left hInv₂ (show 0 ≤ 9*C by positivity)
    nlinarith only [hp,hq,show C*(1+(1+β))^2/L₂ = C*(1+(1+β))^2*(1/L₂) by ring,
      show 9*C*v/lam = (C*9)*(v/lam) by ring]
  have hcentral : Real.exp (-2 : ℝ) ≤ p₂ := by
    refine hit_near_center_lower (show 3 ≤ a.r by omega) (by rw [abs_of_pos hβ]; exact hB) hp₂
      (he₂.trans (hE₂.trans ?_))
    rw [div_le_iff₀ hLam]
    have hh := mul_le_mul_of_nonneg_left (show v ≤ 1 by linarith only [hv1]) (show 0 ≤ 9*C by positivity)
    linarith only [hh,hCLam]
  apply width_from_left_hits hAtom₁ hp₁ hp₂ hRatio
  by_cases hEnd : 1-α ≤ Real.exp (-3 : ℝ)
  · have hL : L₁ ≤ N₁ := by dsimp [L₁,N₁,width]; exact
      (Nat.le_mul_of_pos_left _ (by omega : 0 < a.r)).trans (Nat.le_add_left _ _)
    have hh : p₁ ≤ Real.exp (-1 : ℝ)*p₂ :=
      hit_small_mean_reverse (by omega : a.r ≤ N₁) hL (hμ₁.symm ▸ hEnd) hcentral
    have hExp : Real.exp (-1 : ℝ) ≤ Real.exp (-(ρ/8*v^2)) := by
      apply Real.exp_le_exp.mpr
      have hh := pow_le_pow_left₀ hv.le hv1 2
      norm_num at hh
      have hk := mul_le_mul_of_nonneg_left hh (show 0 ≤ ρ/8 by positivity)
      linarith only [hk,hρ1]
    exact hh.trans (mul_le_mul_of_nonneg_right hExp hp₂.le)
  · have hαv' : v ≤ α := by nlinarith only [hαv,mul_nonneg hρ.le hα.le]
    have hβα : β ≤ (1-ρ)*α := hβv.trans hαv
    have hInv₁ : 1/(L₁ : ℝ) ≤ Real.exp 3*α/lam := by
      rw [div_le_div_iff₀ hL₁R hLam,one_mul]
      have hh := (div_eq_iff hα.ne').mp hL₁.symm
      have hEnd' := mul_le_mul_of_nonneg_left (not_le.mp hEnd).le (Real.exp_pos 3).le
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hEnd'
      have h := mul_le_mul_of_nonneg_right hEnd' hLam.le
      nlinarith only [h,hh,congrArg (fun z : ℝ => z*Real.exp 3) hh]
    have hE₁ : C*(1+(1-α))^2/L₁ ≤ 4*C*Real.exp 3*α/lam := by
      have hh := pow_le_pow_left₀ (show 0 ≤ 1+(1-α) by linarith) (show 1+(1-α) ≤ 2 by linarith) 2
      norm_num at hh
      have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le)
        (show 0 ≤ 1/(L₁ : ℝ) by positivity)
      have hq := mul_le_mul_of_nonneg_left hInv₁ (show 0 ≤ 4*C by positivity)
      nlinarith only [hp,hq,show C*(1+(1-α))^2/L₁ = C*(1+(1-α))^2*(1/L₁) by ring,
        show 4*C*Real.exp 3*α/lam = (C*4)*(Real.exp 3*α/lam) by ring]
    have heSum : C*(1+(1-α))^2/L₁+C*(1+(1+β))^2/L₂ ≤ ρ/8*α^2 := by
      have hh := mul_le_mul_of_nonneg_right hαv' (show 0 ≤ 9*C/lam by positivity)
      have hBudget := mul_le_mul_of_nonneg_right hbudget (show 0 ≤ α/lam by positivity)
      change 8*C*(4*Real.exp 3+9)*(α/lam) ≤ ρ*lam*v*(α/lam) at hBudget
      rw [show ρ*lam*v*(α/lam)=ρ*v*α by field_simp [hLam.ne']] at hBudget
      have hLast := mul_le_mul_of_nonneg_right hαv' (show 0 ≤ ρ*α by positivity)
      nlinarith only [hE₁,hE₂,hh,hBudget,hLast,
        show 9*C*v/lam=v*(9*C/lam) by ring,show 9*C*α/lam=α*(9*C/lam) by ring,
        show 8*C*(4*Real.exp 3+9)*(α/lam) = 8*(4*C*Real.exp 3*α/lam+9*C*α/lam) by ring]
    have hh := width_ratio_error hp₁ hp₂ he₁ he₂
    have hS : hitLogProfile a.r (1+β)-hitLogProfile a.r (1-α) =
        (hitLogProfile a.r 1-hitLogProfile a.r (1-α)) -
        (hitLogProfile a.r 1-hitLogProfile a.r (1+β)) := by ring
    rw [hS] at hh
    exact width_left_log_step (by omega) hρ (by linarith) hrρ hα.le hα₁ hβ.le hv.le hαv' hβα
      hp₁ hp₂ hh heSum

end Window.Recover
