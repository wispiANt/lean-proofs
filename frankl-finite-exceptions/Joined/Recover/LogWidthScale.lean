module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.Recover.NearestBridgeWidth
public import Joined.Recover.WidthDeviationScale

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

/-- The comparison underlying §9(i)–(ii), with absolute constants. -/
theorem bridge_scale_bounds (a : Parameters) (ha : a.Valid) (hu : 0 ≤ a.u)
    (hp : 0 < a.p) (hp₁ : a.p ≤ 1/2)
    (hRp : 1 ≤ (a.r : ℝ)*a.p) (hRp₂ : (a.r : ℝ)*a.p ≤ 2) :
    a.lam^2 ≤ a.W*a.Zsq ∧ a.W*a.Zsq ≤ 8*a.lam^2 := by
  have hN : (0 : ℝ) < a.n := by
    exact_mod_cast (show 0 < a.n by have := ha.2.1; have := ha.2.2; omega)
  have hr : (0 : ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le ha.1)
  have ht : (0 : ℝ) < a.t := by exact_mod_cast ha.2.1
  have hu' : (0 : ℝ) ≤ (a.u : ℝ) := by exact_mod_cast hu
  let T := (2*(a.t : ℝ)+(a.u : ℝ))
  let P := (a.r : ℝ)*a.p*(1-a.p)
  have hT : 0 < T := by dsimp [T]; positivity
  have hq : (0 : ℝ) < 1-a.p := by linarith only [hp₁]
  have hP : 0 < P := by dsimp [P]; positivity
  have hP₁ : 1/2 ≤ P := by
    have h := mul_le_mul_of_nonneg_right hRp hq.le
    dsimp [P]
    linarith only [h,hp₁]
  have hP₂ : P ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hRp₂ hq.le
    dsimp [P]
    linarith only [h,hp]
  have hE : a.W*a.Zsq = a.lam^2*(4*((a.t : ℝ)+(a.u : ℝ))/(T*P)) := by
    unfold Parameters.W Parameters.Zsq Parameters.lam Parameters.ϑ
    have h : (a.t : ℝ)+a.t+a.u = T := by dsimp [T]; ring
    rw [h]
    dsimp [P]
    field_simp [hr.ne',hN.ne',hT.ne',hp.ne',hq.ne'] <;> ring
  have h₁ : 1 ≤ 4*((a.t : ℝ)+(a.u : ℝ))/(T*P) := by
    apply (le_div_iff₀ (mul_pos hT hP)).mpr
    have h := mul_le_mul_of_nonneg_left hP₂ hT.le
    dsimp [T] at h ⊢
    linarith only [h,hu']
  have h₂ : 4*((a.t : ℝ)+(a.u : ℝ))/(T*P) ≤ 8 := by
    apply (div_le_iff₀ (mul_pos hT hP)).mpr
    have h := mul_le_mul_of_nonneg_left hP₁ hT.le
    dsimp [T] at h ⊢
    nlinarith only [h,ht]
  rw [hE]
  exact ⟨by simpa using mul_le_mul_of_nonneg_left h₁ (sq_nonneg a.lam),
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg a.lam)).trans_eq (mul_comm _ _)⟩

theorem eventually_bridge_scale (s : Sequence) (hb : s.Base) :
    ∀ᶠ i in atTop, let a := s.params i
      0 < a.p ∧ a.p ≤ 1/2 ∧ 1 ≤ (a.r : ℝ)*a.p ∧ (a.r : ℝ)*a.p ≤ 2 ∧
      a.lam^2 ≤ a.W*a.Zsq ∧ a.W*a.Zsq ≤ 8*a.lam^2 := by
  filter_upwards [hb.2.1.eventually (eventually_ge_atTop 4),
    hb.2.2.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with i hR hθ
  let a := s.params i
  obtain ⟨ha,_,hu,hGeom,_,_,_⟩ := hb.1 i
  change 4 ≤ a.r at hR
  have hnd : a.n ≤ a.r*a.d := by
    unfold Parameters.u at hu
    exact_mod_cast sub_nonneg.mp hu
  have ht : 1 ≤ a.t := ha.2.1
  have htd : a.t+a.d ≤ a.n := ha.2.2
  have hn : (0 : ℝ) < a.n := by exact_mod_cast (show 0 < a.n by omega)
  have hd : (0 : ℝ) < a.d := by
    exact_mod_cast (show 0 < a.d by
      by_contra! hh
      simp [Nat.eq_zero_of_le_zero hh] at hnd
      omega)
  have hp : 0 < a.p := div_pos hd hn
  have hRp : 1 ≤ (a.r : ℝ)*a.p := by
    rw [Parameters.p,← mul_div_assoc,le_div_iff₀ hn,one_mul]
    exact_mod_cast hnd
  have htN : 0 < a.N₀ := by
    change 2*a.d+a.r-3 < a.N₀ at hGeom
    omega
  have htN' : (0 : ℝ) < a.N₀ := by exact_mod_cast htN
  have hRate : (a.r : ℝ)*a.d = (1+a.θ)*a.N₀ := by
    have hSum : (a.N₀ : ℝ)+a.t=a.n := by
      exact_mod_cast Nat.sub_add_cancel (Nat.le_add_right a.t a.d |>.trans htd)
    rw [add_mul,one_mul,Parameters.θ,div_mul_cancel₀ _ htN'.ne',Parameters.u]
    push_cast
    linarith only [hSum]
  have hRp₂ : (a.r : ℝ)*a.p ≤ 2 := by
    rw [Parameters.p,← mul_div_assoc,div_le_iff₀ hn,hRate]
    have h := mul_le_mul_of_nonneg_right (show 1+a.θ ≤ 2 by linarith only [hθ]) htN'.le
    have hN₀ : (a.N₀ : ℝ) ≤ a.n := by exact_mod_cast Nat.sub_le a.n a.t
    linarith only [h,hN₀]
  have hp₁ : a.p ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ a.r by exact_mod_cast hR) hp.le
    linarith only [h,hRp₂]
  exact ⟨hp,hp₁,hRp,hRp₂,bridge_scale_bounds a ha hu hp hp₁ hRp hRp₂⟩

end Window.Recover
