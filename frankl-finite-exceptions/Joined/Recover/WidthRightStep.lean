module

public import Joined.Recover.WidthStepBounds
public import Joined.Recover.WidthStepCommon

@[expose] public section

namespace Window.Recover

/-- A contraction that works in all three right-tail ranges. -/
noncomputable def widthContraction (ρ : ℝ) : ℝ :=
  min (ρ/32) (((ρ/64)-Real.log (1+ρ/64))/4)

theorem width_contraction_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < widthContraction ρ := by
  have hu : 0 < ρ/64 := by positivity
  have h := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1+ρ/64)
    (by linarith : 1+ρ/64 ≠ 1)
  exact lt_min (by positivity) (by linarith)

set_option maxHeartbeats 1500000 in
/-- A uniform right-tail contraction. Near the center it uses quadratic
separation, at bounded positive displacement it uses the fixed profile
gap, and at large displacement it uses the one-hit tail. -/
theorem width_right_step :
    ∃ C > 0, ∀ (a : Parameters) (j : ℕ) (ρ : ℝ),
      a.Valid → 0 ≤ a.u → 0 < a.d → j < a.d → width a (j+1) ≤ a.n →
      0 < pureAtom a j → 0 < pureAtom a (j+1) →
      44 ≤ a.r → 0 < ρ → ρ ≤ 1/8 → 1/((a.r : ℝ)-1) ≤ ρ/8 →
      40 ≤ a.lam → 0 < a.ϑ → a.ϑ ≤ 1/4 → 18*C ≤ a.lam →
      152*C ≤ (ρ/32)*a.lam*a.ϑ →
      1520*C ≤ (((ρ/64)-Real.log (1+ρ/64))/4)*a.lam →
      2*a.ϑ^2 ≤ ((ρ/64)-Real.log (1+ρ/64))/2 →
      (1+ρ)*a.w ≤ (width a j : ℝ) →
      pureAtom a (j+1) ≤ Real.exp (-(widthContraction ρ*a.ϑ^2))*pureAtom a j := by
  obtain ⟨C,hC,hlog⟩ := avoidance_log
  refine ⟨C,hC,?_⟩
  intro a j ρ ha hu hd hj hw hAtom₁ hAtom₂ hr hρ hρ1 hrρ hL hv hv1 hCLam hbudget hmedium htiny hRight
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
  let u := ρ/64
  let gap := u-Real.log (1+u)
  let c := widthContraction ρ
  have hLam : 0 < lam := by linarith only [hL]
  have hc : 0 < c := width_contraction_pos hρ
  have hcu : c ≤ ρ/32 := min_le_left _ _
  have hcGap : c ≤ gap/4 := min_le_right _ _
  have hvsq : v^2 ≤ 1 := by nlinarith only [pow_le_pow_left₀ hv.le hv1 2]
  obtain ⟨hp₁,hp₂,hRatio⟩ := width_positive_hits a (by omega) hj hw hAtom₁ hAtom₂
  obtain ⟨hα,hα₁,hβ,hL₁,hL₂,hLamβ⟩ := width_sample_sizes a ha hu hj hw
  obtain ⟨hαv,hβv,hαβ⟩ := width_sample_right a ha hu hd hw hρ (by linarith) hRight
  have ⟨hμ₁,hμ₂⟩ := width_adjacent_means a ha hj hw
  change 0 < p₁ at hp₁
  change 0 < p₂ at hp₂
  change pureAtom a (j+1)/pureAtom a j=p₂/p₁ at hRatio
  change 0 < α at hα
  change α < 1 at hα₁
  change 0 < β at hβ
  change (L₁ : ℝ) = lam*(1-α)/α at hL₁
  change ((L₂ : ℕ) : ℝ) = _ at hL₂
  change lam/β ≤ L₂ at hLamβ
  change α ≤ v/(1+ρ) at hαv
  change v ≤ β at hβv
  change α ≤ (1-ρ/2)*β at hαβ
  change hitMean N₁ L₁ a.r = 1-α at hμ₁
  change hitMean N₂ L₂ a.r = 1+β at hμ₂
  have hrp : (0 : ℝ) < a.r := by exact_mod_cast (by omega : 0 < a.r)
  have hrR : (44 : ℝ) ≤ a.r := by exact_mod_cast hr
  have ht : 40*(a.r : ℝ) ≤ a.t := (le_div_iff₀ hrp).mp hL
  have htN : 40*a.r ≤ a.t := by exact_mod_cast ht
  have hN₁ : 4*a.r ≤ N₁ := by
    have h : a.t ≤ N₁ := Nat.le_add_right _ _
    omega
  have hNs : N₁ = width a j+a.r := by simp [N₁,width,Nat.mul_succ,Nat.add_assoc]
  have hL₁p : 0 < L₁ := by dsimp [L₁]; omega
  have hL₂p : 0 < L₂ := by dsimp [L₂]; omega
  have hL₁R : (0 : ℝ) < L₁ := by exact_mod_cast hL₁p
  have hL₂R : (0 : ℝ) < L₂ := by exact_mod_cast hL₂p
  have hαle : α ≤ v := hαv.trans (div_le_self hv.le (by linarith))
  have hαS : α ≤ 1/4 := hαle.trans hv1
  have hInv₁ : 1/(L₁ : ℝ) ≤ 2*v/lam := by
    have hh := (div_eq_iff hα.ne').mp hL₁.symm
    rw [div_le_div_iff₀ hL₁R hLam,one_mul]
    have h := mul_le_mul_of_nonneg_right hαle hL₁R.le
    have h' := mul_nonneg hLam.le (show 0 ≤ 1/2-α by linarith only [hαS])
    nlinarith only [hh,h,h']
  have hInv₂ : 1/(L₂ : ℝ) ≤ β/lam := by
    have hh := (div_le_iff₀ hβ).mp hLamβ
    rw [div_le_div_iff₀ hL₂R hLam,one_mul]
    simpa only [mul_comm β] using hh
  have hμ₁u : 1-α ≤ (a.r : ℝ)/((4 : ℕ) : ℝ) := by norm_num; linarith only [hrR,hα]
  have he₁ := hlog N₁ L₁ a.r (by omega) hN₁ hL₁p (hμ₁.symm ▸ hμ₁u)
  rw [hμ₁] at he₁
  change |Real.log p₁-hitLogProfile a.r (1-α)| ≤ C*(1+(1-α))^2/L₁ at he₁
  have hE₁ : C*(1+(1-α))^2/L₁ ≤ 8*C*v/lam := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 1+(1-α) by linarith) (show 1+(1-α) ≤ 2 by linarith) 2
    norm_num at hh
    have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le)
      (show 0 ≤ 1/(L₁ : ℝ) by positivity)
    have hq := mul_le_mul_of_nonneg_left hInv₁ (show 0 ≤ 4*C by positivity)
    nlinarith only [hp,hq,show C*(1+(1-α))^2/L₁ = C*(1+(1-α))^2*(1/L₁) by ring,
      show 8*C*v/lam = (C*4)*(2*v/lam) by ring]
  have hcentral : Real.exp (-2 : ℝ) ≤ p₁ := by
    have ha' : |-α| ≤ 1/4 := by rw [abs_neg,abs_of_pos hα]; exact hαS
    refine hit_near_center_lower (show 3 ≤ a.r by omega) ha' hp₁ ?_
    rw [← sub_eq_add_neg]
    refine he₁.trans (hE₁.trans ?_)
    rw [div_le_iff₀ hLam]
    have hh := mul_le_mul_of_nonneg_left (show v ≤ 1 by linarith only [hv1]) (show 0 ≤ 8*C by positivity)
    linarith only [hh,hCLam,hC]
  apply width_from_right_hits hAtom₁ hp₁ hRatio
  by_cases hFar : 10 < β
  · have hNr : a.r ≤ N₂ := by dsimp [N₂]; omega
    have hLn : L₂ ≤ N₂ := by
      have hh := (pure_atom_pos_iff a (show 1 ≤ a.r by omega) hj.le (by omega : width a j ≤ a.n)).mp hAtom₁
      have hwidth : width a j+(a.d-j)=a.t+a.d+(a.r-1)*j := by
        have hh : (a.r-1)*j+j=a.r*j := by
          rw [← Nat.succ_mul, show (a.r-1).succ=a.r by omega]
        unfold width
        omega
      dsimp [L₂,N₂]
      omega
    have hh := hit_large_mean_forward hNr hLn (show 11 ≤ hitMean N₂ L₂ a.r by rw [hμ₂]; linarith) hcentral
    have he : Real.exp (-2 : ℝ) ≤ Real.exp (-(c*v^2)) := by
      apply Real.exp_le_exp.mpr
      have hk := mul_le_mul_of_nonneg_left hvsq hc.le
      linarith only [hk,hcu,hρ1]
    exact hh.trans (mul_le_mul_of_nonneg_right he hp₁.le)
  · have hB : β ≤ 10 := not_lt.mp hFar
    have hN₂ : 4*a.r ≤ N₂ := by
      have hNp : (0 : ℝ) < N₂ := by
        dsimp [N₂]
        exact_mod_cast (by omega : 0 < a.n-width a j)
      have hEq : β*N₂ = (a.t : ℝ)+a.u := div_mul_cancel₀ _ hNp.ne'
      have hu' : (0 : ℝ) ≤ a.u := by exact_mod_cast hu
      have hh := mul_le_mul_of_nonneg_right hB hNp.le
      exact_mod_cast (show (4 : ℝ)*a.r ≤ N₂ by linarith only [ht,hEq,hu',hh])
    have hμ₂u : 1+β ≤ (a.r : ℝ)/((4 : ℕ) : ℝ) := by norm_num; linarith only [hrR,hB]
    have he₂ := hlog N₂ L₂ a.r (by omega) hN₂ hL₂p (hμ₂.symm ▸ hμ₂u)
    rw [hμ₂] at he₂
    change |Real.log p₂-hitLogProfile a.r (1+β)| ≤ C*(1+(1+β))^2/L₂ at he₂
    have hE₂ : C*(1+(1+β))^2/L₂ ≤ 144*C*β/lam := by
      have hh := pow_le_pow_left₀ (show 0 ≤ 1+(1+β) by linarith) (show 1+(1+β) ≤ 12 by linarith only [hB]) 2
      norm_num at hh
      have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le)
        (show 0 ≤ 1/(L₂ : ℝ) by positivity)
      have hq := mul_le_mul_of_nonneg_left hInv₂ (show 0 ≤ 144*C by positivity)
      nlinarith only [hp,hq,show C*(1+(1+β))^2/L₂ = C*(1+(1+β))^2*(1/L₂) by ring,
        show 144*C*β/lam = (C*144)*(β/lam) by ring]
    have heSum : C*(1+(1-α))^2/L₁+C*(1+(1+β))^2/L₂ ≤ 152*C*β/lam := by
      have hh := mul_le_mul_of_nonneg_right hβv (show 0 ≤ 8*C/lam by positivity)
      calc
        _ ≤ 8*C*v/lam+144*C*β/lam := add_le_add hE₁ hE₂
        _ = v*(8*C/lam)+144*C*β/lam := by ring
        _ ≤ β*(8*C/lam)+144*C*β/lam := add_le_add_left hh _
        _ = _ := by ring
    have hh := (width_ratio_error hp₁ hp₂ he₁ he₂).trans heSum
    rw [show hitLogProfile a.r (1+β)-hitLogProfile a.r (1-α) =
        (hitLogProfile a.r 1-hitLogProfile a.r (1-α)) -
        (hitLogProfile a.r 1-hitLogProfile a.r (1+β)) by ring] at hh
    by_cases hTiny : β ≤ u
    · have hE : 152*C*β/lam ≤ (ρ/2)/16*β^2 := by
        rw [div_le_iff₀ hLam]
        have h₁ := mul_le_mul_of_nonneg_right hbudget hβ.le
        have h₂ := mul_le_mul_of_nonneg_left hβv (show 0 ≤ (ρ/32)*lam*β by positivity)
        nlinarith only [h₁,h₂]
      have h' := width_right_log_step_small (show 2 ≤ a.r by omega)
        (show 0 < ρ/2 by positivity) (by linarith only [hρ1])
        (by linarith only [hrρ]) hα.le hv.le hβv (by dsimp [u] at hTiny; linarith only [hTiny])
        hαβ hp₁ hp₂ hh hE
      refine h'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hp₁.le)
      have h := mul_le_mul_of_nonneg_right hcu (sq_nonneg v)
      linarith only [h]
    · have hE : 152*C*β/lam ≤ gap/4 := by
        rw [div_le_iff₀ hLam]
        have hh' := mul_le_mul_of_nonneg_left hB (show 0 ≤ 152*C by positivity)
        change 1520*C ≤ gap/4*lam at hmedium
        linarith only [hh',hmedium]
      have hαC : ((a.r : ℝ)/((a.r : ℝ)-1))/2*α^2+4*α^3 ≤ gap/2 := by
        have hC' : (a.r : ℝ)/((a.r : ℝ)-1) ≤ 2 := by
          rw [div_le_iff₀ (by linarith only [hrR])]
          linarith only [hrR]
        have h₁ := mul_le_mul_of_nonneg_right hC' (sq_nonneg α)
        have h₂ := pow_le_pow_left₀ hα.le hαle 2
        have h₃ := mul_le_mul_of_nonneg_right hαS (sq_nonneg α)
        change 2*v^2 ≤ gap/2 at htiny
        nlinarith only [h₁,h₂,h₃,htiny]
      have h' := width_right_log_step_medium (show 2 ≤ a.r by omega)
        (show 0 < u by dsimp [u]; positivity) (not_le.mp hTiny).le (by linarith only [hrR,hB])
        hα.le (by linarith only [hαS]) hαC hp₁ hp₂ hh hE
      refine h'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hp₁.le)
      have h := mul_le_mul_of_nonneg_left hvsq hc.le
      linarith only [h,hcGap]

end Window.Recover
