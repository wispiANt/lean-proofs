module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Joined.BoundaryPoolNumbers

@[expose] public section

open Filter
open scoped Topology

namespace WindowRanks

/-- The pool ratio is proportional to r divided by the number of
shifted labels, so its logarithm pays for the scarce accepted sources. -/
theorem boundary_pool_log (r b : ℕ) (hR : 200 ≤ boundaryPoolRatio r b) :
    Real.log ((r : ℝ)/(b+1)) ≤ 2*Real.log (boundaryPoolRatio r b) := by
  let R := boundaryPoolRatio r b
  have hr := Nat.mod_add_div r (100*(b+1))
  have hlt := Nat.mod_lt r (show 0 < 100*(b+1) by positivity)
  change r%(100*(b+1)) + 100*(b+1)*R = r at hr
  have h₁ : r ≤ 200*(b+1)*R := by
    have h₂ : 100*(b+1) ≤ (100*(b+1))*R :=
      Nat.le_mul_of_pos_right _ (show 0 < R by omega)
    nlinarith only [hr,hlt,h₂]
  have hr' : 0 < r := by
    have H : 0 < 100*(b+1)*R := Nat.mul_pos (by positivity) (show 0 < R by omega)
    omega
  have hD : (0 : ℝ) < (b : ℝ)+1 := by positivity
  have hR' : (200 : ℝ) ≤ R := by exact_mod_cast hR
  have hR₀ : (0 : ℝ) < R := by linarith only [hR']
  have hD₁ : (r : ℝ)/((b : ℝ)+1) ≤ (R : ℝ)^2 := by
    have H : (r : ℝ) ≤ 200*((b : ℝ)+1)*R := by exact_mod_cast h₁
    apply (div_le_iff₀ hD).mpr
    exact H.trans (by
      have H' := mul_le_mul_of_nonneg_right hR' (show 0 ≤ ((b : ℝ)+1)*R by positivity)
      nlinarith only [H'])
  calc
    _ ≤ Real.log ((R : ℝ)^2) := Real.log_le_log (by positivity) hD₁
    _ = _ := by simp [Real.log_pow,R]

/-- The acceptance lower bound at the chosen rank gives an explicit
upper source-cost bound, including the floor in the number of pools. -/
theorem boundary_source_cost (r b j : ℕ) (hr : 0 < r) (hb : 0 < b) (hj : 0 < j)
    (ell p : ℝ)
    (hp : (b : ℝ)*Real.exp (-(ell*j))/(4*Real.exp 1*r*(j : ℝ)^2) ≤ p) :
    -Real.log p ≤ Real.log ((r : ℝ)/((b : ℝ)+1)) + 2*Real.log j + ell*j + Real.log (8*Real.exp 1) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h₂ : (b : ℝ)+1 ≤ 2*b := by
    have H : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith only [H]
  let L := ((b : ℝ)+1)*Real.exp (-(ell*j))/(8*Real.exp 1*r*(j : ℝ)^2)
  have hL : 0 < L := by dsimp [L]; positivity
  have hLp : L ≤ p := by
    apply le_trans _ hp
    dsimp [L]
    have H : 8*Real.exp 1*(r : ℝ)*(j : ℝ)^2 = 2*(4*Real.exp 1*r*(j : ℝ)^2) := by ring
    rw [H, ← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (-(ell*j))).le]
  refine (neg_le_neg (Real.log_le_log hL hLp)).trans_eq ?_
  dsimp [L]
  rw [Real.log_div (by positivity : ((b : ℝ)+1)*Real.exp (-(ell*j)) ≠ 0)
    (by positivity : 8*Real.exp 1*(r : ℝ)*(j : ℝ)^2 ≠ 0),
    Real.log_mul (by positivity : (b : ℝ)+1 ≠ 0) (Real.exp_pos _).ne',Real.log_exp,
    Real.log_mul (by positivity : 8*Real.exp 1*(r : ℝ) ≠ 0) (by positivity : (j : ℝ)^2 ≠ 0),
    Real.log_mul (by positivity : 8*Real.exp 1 ≠ 0) hr'.ne',Real.log_pow,
    Real.log_div hr'.ne' (by positivity : (b : ℝ)+1 ≠ 0)]
  ring

theorem boundary_pool_loss_cutoff (C A : ℝ) (hC : 0 < C) (hA : 0 ≤ A) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ (r b j : ℕ) (ell z : ℝ),
      J ≤ j → 200 ≤ boundaryPoolRatio r b → 1 ≤ Real.log (boundaryPoolRatio r b) →
      0 ≤ ell → ell ≤ 1/(64*C) →
      z ≤ Real.log ((r : ℝ)/((b : ℝ)+1)) + 2*Real.log j + ell*j + A →
      C*(1+z/Real.log (boundaryPoolRatio r b)) ≤ (j : ℝ)/16 := by
  have H : Tendsto (fun x : ℝ => (C*(3+A)+2*C*Real.log x)/x) atTop (𝓝 0) := by
    have hk : Tendsto (fun x : ℝ => (C*(3+A))/x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (2*C)
    have he := hk.add hl
    simpa only [id_eq,mul_zero,zero_add,← mul_div_assoc,← add_div] using he
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((tendsto_order.mp H).2 (1/32) (by norm_num))
  obtain ⟨J,hJ⟩ := exists_nat_gt (max X 1)
  refine ⟨J,by exact_mod_cast ((le_max_right X 1).trans hJ.le),?_⟩
  intro r b j ell z hj hR hRlog hell hell' hz
  let L := Real.log (boundaryPoolRatio r b)
  have hL : 1 ≤ L := hRlog
  have hLp : 0 < L := by linarith
  have hJ₁ : (1 : ℝ) ≤ j := by
    exact ((le_max_right X 1).trans hJ.le).trans (by exact_mod_cast hj)
  have hj' : (0 : ℝ) < j := by linarith
  have hP : C*(3+A)+2*C*Real.log j ≤ (j : ℝ)/32 := by
    have hx : X ≤ (j : ℝ) := (le_max_left _ _).trans (hJ.le.trans (by exact_mod_cast hj))
    have ht := (div_lt_iff₀ hj').mp (hX _ hx)
    linarith only [ht]
  have hLog := boundary_pool_log r b hR
  have hNum : 0 ≤ 2*Real.log j+ell*(j : ℝ)+A :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hJ₁))
      (mul_nonneg hell hj'.le)) hA
  have hZ :
      z/L ≤ 2 + (2*Real.log j+ell*(j : ℝ)+A) := by
    apply (div_le_iff₀ hLp).mpr
    have H' := mul_le_mul_of_nonneg_left hL hNum
    linarith only [H',hLog,hz]
  have hEll : C*ell ≤ 1/64 := by
    have H' := (le_div_iff₀ (show 0 < 64*C by positivity)).mp hell'
    linarith only [H']
  have H' := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hZ) hC.le
  have H'' := mul_le_mul_of_nonneg_right hEll hj'.le
  change C*(1+z/L) ≤ _
  linarith only [H',H'',hP,Nat.cast_nonneg (α := ℝ) j]

end WindowRanks
