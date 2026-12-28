module

public import Joined.Location.EndCentralSlope
public import Joined.Location.LocationEndChoice

@[expose] public section

namespace Window.Location

open Filter

noncomputable def locationExtremeSteps (a : Parameters) (ε : ℝ) : ℕ :=
  ⌊ε*(a.r:ℝ)/16⌋₊

/-- The fixed-fraction end spend is available and yields a
dimension-independent likelihood jump on either extreme cell. -/
theorem location_extreme_step_properties {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) :
    ∀ᶠ i in atTop, let a := s.params i
      let L := a.r*a.d
      let k := locationExtremeSteps a ε
      0 < k ∧ k ≤ locationEndSteps a ε ∧ a.d ≤ L-k ∧
      ∀ B : ℕ, ε*(a.r:ℝ)/4 ≤ B → (B:ℝ) ≤ ε*(a.r:ℝ) → B ≤ L →
        0 < B ∧ 2*k ≤ B ∧ (1/64:ℝ) ≤ (k:ℝ)/(2*B) ∧
        ((0:ℝ) ≤ (a.d:ℝ)/L*B) ∧
        (1:ℝ)/2 ≤ _root_.Location.rightEndLikelihood L B a.d k 0 := by
  let r i := (s.params i).r
  have hR : Tendsto (fun i => (r i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.2.1
  filter_upwards [hR.eventually_ge_atTop (32/ε),hs.2.1.eventually_ge_atTop 4,
    (parameter_growth hs).2.eventually_ge_atTop 2,
    location_lam_eventually_above_two_thirds hCase] with i h32 hFour hd hLam
  let a := s.params i
  let L := a.r*a.d
  let k := locationExtremeSteps a ε
  have hr : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 4).trans_le hFour)
  have h32' : 32 ≤ ε*(a.r:ℝ) := by
    have h0 : (32:ℝ)/ε ≤ a.r := h32
    have hh := (div_le_iff₀ hε).1 h0
    simpa only [mul_comm] using hh
  have hf : (k:ℝ) ≤ ε*(a.r:ℝ)/16 := Nat.floor_le (by positivity)
  have hf' : ε*(a.r:ℝ)/16 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : ε*(a.r:ℝ)/32 ≤ k := by linarith only [h32',hf']
  have hk₀ : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by linarith only [hk,h32'])
  have hh : k ≤ locationEndSteps a ε := by
    have hL : (67/100:ℝ) ≤ a.lam := hLam
    have h₁ : ε/16 ≤ a.lam-3*ε := by linarith only [hL,hε₁]
    have h₂ : a.lam*(a.r:ℝ) = a.t := by rw [Parameters.lam,div_mul_cancel₀ _ hr.ne']
    unfold k locationExtremeSteps locationEndSteps
    apply Nat.floor_mono
    nlinarith only [h₂,mul_le_mul_of_nonneg_right h₁ hr.le]
  have hL : 4*a.d ≤ L := Nat.mul_le_mul_right _ hFour
  have hkR : k ≤ a.r := by
    have hkB : (k:ℝ) ≤ a.r := hf.trans (by nlinarith only [mul_le_mul_of_nonneg_right hε₁ hr.le])
    exact_mod_cast hkB
  have hkd : a.d ≤ L-k := by
    have h₂ : 2*a.r ≤ L := by simpa only [L,Nat.mul_comm 2] using Nat.mul_le_mul_left a.r hd
    have h₃ : 2*a.d ≤ L := by omega
    omega
  refine ⟨hk₀,hh,hkd,?_⟩
  intro B hB₀ hB₁ hBL
  have hB : 0 < B := by exact_mod_cast (show 0 < (B:ℝ) by linarith only [hB₀,h32'])
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have hkB : 2*k ≤ B := by exact_mod_cast (show (2:ℝ)*k ≤ B by linarith only [hf,hB₀,h32'])
  have hRatio : (1/64:ℝ) ≤ (k:ℝ)/(2*B) :=
    (le_div_iff₀ (by positivity)).2 (by nlinarith only [hk,hB₁])
  refine ⟨hB,hkB,hRatio,by positivity,?_⟩
  have he := (_root_.Location.end_likelihood_lower L B a.d k 0 hB hBL hkB (by omega) hL).2
  have hRate : (a.d:ℝ)/L = 1/(a.r:ℝ) := by
    have hd' : (0:ℝ) < a.d := by exact_mod_cast (show 0 < a.d from (by decide : 0 < 2).trans_le hd)
    unfold L
    push_cast
    field_simp
  rw [hRate, Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity)] at he
  have hkS : (k:ℝ)/a.r ≤ ε/16 := (div_le_iff₀ hr).2 (by linarith only [hf])
  have hQ : (k:ℝ)/B ≤ 1/4 := (div_le_iff₀ hBr).2 (by nlinarith only [hf,hB₀])
  have hA : 4*(k:ℝ)*((1/(a.r:ℝ))*B)/B = 4*((k:ℝ)/a.r) := by field_simp
  have hE : 8*(1/(a.r:ℝ))*(k:ℝ)^2/B = 8*((k:ℝ)/a.r)*((k:ℝ)/B) := by ring
  rw [hA,hE] at he
  have hProd := mul_le_mul hkS hQ (by positivity : 0 ≤ (k:ℝ)/B) (by positivity : 0 ≤ ε/16)
  nlinarith only [he,hkS,hProd,hε₁]

end Window.Location
