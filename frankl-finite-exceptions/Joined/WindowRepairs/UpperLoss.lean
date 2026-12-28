module

public import Joined.WindowRepairs.FirstLoss
public import Joined.WindowRepairs.PointLoss

@[expose] public section

/-! (18.1): the loss of case (i) of 18.3 at all sizes from `q` to `.6r`. -/

namespace WindowRepairs

universe u₁ u₂

open Finset Filter Window WindowHomogeneous WindowMerge MeasureTheory Window.Location
open scoped BigOperators Topology

/-- The constant of the exponential factor in `m`. -/
noncomputable def growth (C₀ : ℝ) (h : ℕ) : ℝ :=
  4*((1+h.factorial)*(4608*Real.pi*Real.exp 1))*Real.exp (C₀^2/144+4609)

theorem one_le_growth (C₀ : ℝ) (h : ℕ) :
    1 ≤ 4*((1+h.factorial:ℝ)*(4608*Real.pi*Real.exp 1)) ∧ 1 ≤ Real.exp (C₀^2/144+4609) := by
  have h₁ := Real.pi_gt_three
  have h₂ : (1:ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h₃ : (0:ℝ) ≤ h.factorial := by positivity
  refine ⟨?_,Real.one_le_exp (by positivity)⟩
  have h₄ : (1:ℝ) ≤ 4608*Real.pi*Real.exp 1 := by nlinarith
  nlinarith

/-- The integral over the displacement at a node of size `m`, from the uniform probability. -/
theorem upper_node {N K : ℕ} {I : Type u₁} {O : Type u₂} [Fintype I] [Fintype O] [DecidableEq I]
    [DecidableEq O] {v : Fin N → ℝ} {l d τ γ γ₀ S C₀ : ℝ} {m : ℕ} (h : ℕ)
    (hP : PoolData K I O v l d m τ) (hm : 1 ≤ m) (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ) (hγ₁ : γ ≤ 1/5)
    (hl : l = γ*m*d) (hN : 12 ≤ N) (hC₀ : 0 < C₀) (hSτ : S*τ ≤ γ₀/64)
    (hSd : 16*S^2 ≤ γ₀*d) {E : Row N → Prop} (hE : ∀ U, E U → |score v U| ≤ C₀*m) :
    nodeLoss K I O v l d (m*S) h E ≤
      (rowAvg (K+Fintype.card I) univ (fun U => ind (E U)))^(γ₀/36864)*growth C₀ h^m := by
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0:ℝ) < m := by linarith
  have hd := hP.d_pos
  have hγ' : 0 < γ := hγ₀.trans_le hγ
  have hl₀ : 0 < l := by rw [hl]; positivity
  have hτ : 0 ≤ τ := by
    have : 0 < N := by omega
    exact (abs_nonneg _).trans (hP.bound ⟨0,this⟩)
  set ω := rowAvg (K+Fintype.card I) univ (fun U : Row N => ind (E U))
  have hω : 0 ≤ ω := rowAvg_nonneg fun _ _ _ => ind_nonneg _
  let A := 4*Real.exp (C₀^2*m/144)
  have hA : 1 ≤ A := by
    have : 1 ≤ Real.exp (C₀^2*m/144) := Real.one_le_exp (by positivity)
    simp only [A]; linarith
  have hsτ (s : ℝ) (hs : |s| ≤ m*S) : |s| * τ ≤ γ*m/64 := by
    calc
      _ ≤ m*S*τ := mul_le_mul_of_nonneg_right hs hτ
      _ = m*(S*τ) := by ring
      _ ≤ m*(γ/64) := mul_le_mul_of_nonneg_left (by linarith) hm₀.le
      _ = _ := by ring
  have hpos (s : ℝ) (hs : |s| ≤ m*S) :
      0 ≤ tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d) (fun U => ind (E U)) := by
    refine tilt_nonneg hl₀ (fun i j => ?_) fun U => ind_nonneg _
    have h₁ : |v i-v j| ≤ 2*τ := by linarith [abs_sub (v i) (v j),hP.bound i,hP.bound j]
    have h₂ : |-s*d/l| = |s|/(γ*m) := by
      rw [hl,abs_div,abs_mul,abs_neg,abs_of_pos hd,abs_of_pos (by positivity : 0 < γ*m*d)]
      field_simp
    rw [abs_mul,h₂,div_mul_eq_mul_div,div_le_one (by positivity)]
    have := mul_le_mul_of_nonneg_left h₁ (abs_nonneg s)
    have := hsτ s hs
    have : 0 < γ*m := by positivity
    linarith
  have hpt (s : ℝ) (hs : |s| ≤ m*S) :
      tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d) (fun U => ind (E U)) ≤
        ω^(γ₀/36864)*A*Real.exp (-(s^2/(2304*m))) := by
    refine interpolate (hpos s hs) hω hA hm₀ hγ₀ (by linarith) ?_ ?_
    · refine (tilt_square hP hm₀ hγ' hl ?_ E).trans ?_
      · have := hsτ s hs
        have : 0 < γ*m := by positivity
        linarith
      · gcongr
    · exact tilt_tail hP hm₀ hγ' hγ₁ hl hN hs hC₀ (by linarith)
        (hSd.trans (mul_le_mul_of_nonneg_right hγ hd.le)) hE
  let g (s : ℝ) := ω^(γ₀/36864)*A*((1+|s|^h)*(1+|s|)^0*Real.exp (-(s^2/(4*(576*m)))))
  have hgi : Integrable g := (gauss_integrable (by positivity) h 0).const_mul _
  have hg₀ : ∀ s, 0 ≤ g s := fun s => by positivity
  have h₁ : nodeLoss K I O v l d (m*S) h E ≤ ∫ s in Set.Icc (-(m*S)) (m*S), g s := by
    refine integral_mono_of_nonneg ?_ hgi.integrableOn ?_
    · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs => ?_)
      exact mul_nonneg (by positivity) (hpos s (abs_le.mpr hs))
    · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs => ?_)
      refine (mul_le_mul_of_nonneg_left (hpt s (abs_le.mpr hs)) (by positivity)).trans
        (le_of_eq ?_)
      simp only [g]; rw [show 4*(576*(m:ℝ)) = 2304*m by ring]; ring
  have h₂ : ∫ s in Set.Icc (-(m*S)) (m*S), g s ≤ ∫ s, g s :=
    setIntegral_le_integral hgi (Eventually.of_forall hg₀)
  have h₃ : ∫ s, g s = ω^(γ₀/36864)*A*gauss (576*m) h 0 := by
    simp only [g]; rw [integral_const_mul]; rfl
  refine h₁.trans (h₂.trans ?_)
  rw [h₃,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₄ := gauss_le (a := 576*m) (by linarith) h
  have h₅ : (m:ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp (m:ℝ)]
  obtain ⟨h₆,_⟩ := one_le_growth C₀ h
  calc
    A*gauss (576*m) h 0 ≤ A*((1+h.factorial)*(Real.exp (1+8*(576*m))*(8*(576*m)*Real.pi))) := by
      gcongr
    _ ≤ A*((1+h.factorial)*(Real.exp (1+8*(576*m))*(8*(576*Real.exp m)*Real.pi))) := by gcongr
    _ = 4*((1+h.factorial)*(4608*Real.pi*Real.exp 1))*Real.exp ((C₀^2/144+4609)*m) := by
      have h₇ : Real.exp ((C₀^2/144+4609)*m) =
          Real.exp (C₀^2*m/144)*Real.exp (8*(576*m))*Real.exp m := by
        rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
      rw [h₇,Real.exp_add 1]; simp only [A]; ring
    _ ≤ (4*((1+h.factorial)*(4608*Real.pi*Real.exp 1)))^m*Real.exp ((C₀^2/144+4609)*m) := by
      gcongr; exact le_self_pow₀ h₆ (by omega)
    _ = _ := by
      rw [growth,mul_comm (C₀^2/144+4609) (m:ℝ),Real.exp_nat_mul,← mul_pow]

end WindowRepairs
