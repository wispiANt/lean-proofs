module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Joined.CorrectionEnergy
public import Joined.G4Coupling
public import Joined.G4Geometry

@[expose] public section

/-! The parameters and Gaussian carrier used for the diverging diffuse window. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

noncomputable section

namespace Diffuse

def g4Resolution (a : Window.Parameters) : ℕ := ⌊a.lam⌋₊

def g4Sigma (a : Window.Parameters) : ℝ := Real.sqrt (a.p*(1-a.p))

def g4Error (C : ℝ) (a : Window.Parameters) (y : ℕ) : ℝ :=
  C*(Real.log (2+(g4Resolution a:ℝ))+1+bridgeEdgeLog a.n a.r y)

def g4Shift (C : ℝ) (a : Window.Parameters) : Vec a.n :=
  correctionVec a.n (g4Sigma a) (fun y =>
    C*Real.log (1+(min y (a.n-y):ℕ)/((a.r*g4Resolution a:ℕ):ℝ)))

def g4Ball (a : Window.Parameters) : Set (Vec a.n) :=
  {w | w ∈ endPrefixSpan a.n (a.r*g4Resolution a) ∧ ‖w‖ ≤ 1}

def g4Section (C : ℝ) (a : Window.Parameters) (D : Window.Family a.n) : Set (Vec a.n) :=
  gaussianSection D a.p (g4Sigma a) (g4Error C a)

def g4Carrier (C : ℝ) (a : Window.Parameters) (D : Window.Family a.n) : Set (Vec a.n) :=
  enlargedSection (g4Section C a D) (g4Shift C a) (g4Ball a)

theorem G4_sigma_bounds (s : Window.Sequence) (hs : s.Base) :
    ∀ᶠ i in atTop, let a := s.params i
      0 < g4Sigma a ∧ 1/(2*(a.r:ℝ)) ≤ (g4Sigma a)^2 ∧ (g4Sigma a)^2 ≤ 2/(a.r:ℝ) := by
  filter_upwards [G4_sampling_rates s hs] with i hi
  let a := s.params i
  obtain ⟨hr,_,_,hlo,hhi⟩ := hi
  change 8 ≤ a.r at hr
  have hr' : (8:ℝ) ≤ a.r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < a.r := by linarith
  have h₀ : 0 < a.p := (one_div_pos.mpr hr₀).trans_le hlo
  have h₁ : a.p ≤ 1/2 := hhi.trans ((div_le_iff₀ hr₀).mpr (by linarith only [hr']))
  have hs : 0 < a.p*(1-a.p) := mul_pos h₀ (by linarith only [h₁])
  refine ⟨Real.sqrt_pos.mpr hs,?_⟩
  unfold g4Sigma
  rw [Real.sq_sqrt hs.le]
  constructor
  · have h := mul_le_mul hlo (show (1:ℝ)/2 ≤ 1-a.p by linarith only [h₁])
      (by norm_num) h₀.le
    exact (by convert h using 1; ring)
  · exact (mul_le_of_le_one_right h₀.le (by linarith only [h₀])).trans hhi

theorem G4_resolution_tendsto (s : Window.Sequence)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop) :
    Tendsto (fun i => g4Resolution (s.params i)) atTop atTop :=
  tendsto_nat_floor_atTop.comp hLam

theorem G4_relative_ends_tendsto (s : Window.Sequence) (hs : s.Base) :
    Tendsto (fun i => ((s.params i).r*g4Resolution (s.params i):ℕ)/(s.params i).n : ℕ → ℝ)
      atTop (𝓝 0) := by
  have hrp := (Window.parameter_growth hs).1
  have hu := hs.2.2.mul hrp
  rw [zero_mul] at hu
  refine tendsto_const_nhds.squeeze hu (fun i => by positivity) (fun i => ?_)
  let a := s.params i
  have htN : 1 ≤ a.t ∧ a.t+a.d ≤ a.n := ((hs.1 i).1).2
  have hn : 0 < (a.n:ℝ) := by exact_mod_cast (show 0 < a.n by have := htN.1; have := htN.2; omega)
  have hrNat : 0 < a.r := lt_of_lt_of_le (by norm_num) ((hs.1 i).1).1
  have hr : 0 < (a.r:ℝ) := by exact_mod_cast hrNat
  have hLam : 0 ≤ a.lam := by unfold Window.Parameters.lam; positivity
  have hS : ((g4Resolution a):ℝ) ≤ a.lam := Nat.floor_le hLam
  have hrate := (Window.rate_bound (hs.1 i).1 (hs.1 i).2.2.1).2.2.1
  change ((a.r*g4Resolution a:ℕ):ℝ)/a.n ≤ a.θ*((a.r:ℝ)*a.p)
  rw [Nat.cast_mul,Window.Parameters.p,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left (hS.trans hrate) hr.le]) hn.le

theorem G4_shift_tendsto (s : Window.Sequence) (hs : s.Base) (C : ℝ)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop) :
    Tendsto (fun i => ‖g4Shift C (s.params i)‖) atTop (𝓝 0) := by
  let S (i : ℕ) := g4Resolution (s.params i)
  have hS := G4_resolution_tendsto s hLam
  have hS' : Tendsto (fun i => ((S i:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hS
  have hlim := ((tendsto_const_div_atTop_nhds_zero_nat (8*C^2 : ℝ)).comp hS).sqrt
  rw [Real.sqrt_zero] at hlim
  refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun i => norm_nonneg _) ?_
  filter_upwards [hS.eventually_ge_atTop 1,G4_sigma_bounds s hs] with i hi hσ
  let a := s.params i
  have hr : 0 < a.r := lt_of_lt_of_le (by norm_num) ((hs.1 i).1).1
  have hL : 1 ≤ ((a.r*S i:ℕ):ℝ) := by exact_mod_cast
    (Nat.mul_le_mul (show 1 ≤ a.r by omega) hi)
  obtain ⟨_,_,he⟩ := correction_logarithmic a.n a.r (g4Sigma a) C
    ((a.r*S i:ℕ):ℝ) hr hσ.2.1 hL
  change ‖g4Shift C a‖^2 ≤ _ at he
  have hr' : (a.r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Nat.cast_mul,div_mul_eq_div_div,div_self hr',mul_one_div] at he
  exact Real.le_sqrt_of_sq_le he

theorem G4_carrier_excludes_zero (s : Window.Sequence) (hs : s.Base) (C : ℝ) (hC : 0 ≤ C)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop) :
    ∀ᶠ i in atTop, let a := s.params i
      ∀ g : Fin a.r → Vec a.n, (∀ j, g j ∈ g4Carrier C a (s.family i)) → ∑ j, g j ≠ 0 := by
  let S (i : ℕ) := g4Resolution (s.params i)
  have hS := G4_resolution_tendsto s hLam
  have hSL (i : ℕ) : (S i:ℝ) ≤ (s.params i).lam := Nat.floor_le (by unfold Window.Parameters.lam; positivity)
  have hm := G4_eventually_margin_lt (fun i => (s.params i).lam) S C hC hLam (Eventually.of_forall hSL)
  filter_upwards [hm,hS.eventually_gt_atTop 0,G4_sigma_bounds s hs] with i hmi hSi hσ
  exact G4_log_section_obstruction s hs i (S i) (g4Sigma (s.params i)) C hσ.1 hσ.2.2 hC hSi hmi

end Diffuse
