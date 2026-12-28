module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Joined.G4WindowSetup
public import Joined.SectionGaussianFamily

@[expose] public section

/-! Consequences of the paper's slow-growth requirements for the
end count, the clipping length, and the correction scale. -/

open Filter Set MeasureTheory ProbabilityTheory Finset Window
open scoped Topology
noncomputable section

namespace Diffuse

theorem section_eventual_geometry (s : Sequence) (hs : s.Base)
    (B S : ℕ → ℕ) (L₀ : ℕ → ℝ) (hS : Tendsto S atTop atTop)
    (hL₀ : ∀ᶠ i in atTop, ((s.params i).r:ℝ) ≤ L₀ i)
    (hGrowth : Tendsto (fun i => (B i:ℝ)^2/(s.params i).d) atTop (𝓝 0))
    (hMiddle : Tendsto (fun i => ((s.params i).r*S i:ℕ)/(((s.params i).n-2*B i*(s.params i).r:ℕ):ℝ))
      atTop (𝓝 0)) :
    ∀ᶠ i in atTop, let a := s.params i
      let M := a.n-2*B i*a.r
      8 ≤ a.r ∧ 0 < a.n ∧ 0 < a.d ∧ a.d ≤ a.n ∧ 32*B i ≤ a.d ∧ 4*B i*a.r ≤ a.n ∧
      1/(a.r:ℝ) ≤ a.p ∧ a.p ≤ (3/2)/(a.r:ℝ) ∧
      0 < a.r*S i ∧ 2*(a.r*S i) ≤ M ∧ 1 ≤ L₀ i ∧ 1 ≤ Real.log (2+(S i:ℝ)) := by
  filter_upwards [G4_sampling_rates s hs,hs.2.2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hGrowth.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32)),
    hMiddle.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hS.eventually_ge_atTop 2,hL₀] with i ha hθ hB hM hSi hLi
  let a := s.params i
  obtain ⟨hr,hd,hdn,hp₀,hp₁⟩ := ha
  change 8 ≤ a.r at hr
  change 1 ≤ a.d at hd
  change a.d ≤ a.n at hdn
  have hn : 0 < a.n := by omega
  have hrR : 0 < (a.r:ℝ) := by exact_mod_cast (show 0 < a.r by omega)
  have hdR : 0 < (a.d:ℝ) := by exact_mod_cast (show 0 < a.d by omega)
  have hnR : 0 < (a.n:ℝ) := by exact_mod_cast hn
  have hS₀ : 0 < a.r*S i := Nat.mul_pos (by omega) (by omega)
  have hp : a.p ≤ (3/2)/(a.r:ℝ) := by
    have h := rate_bound (hs.1 i).1 (hs.1 i).2.2.1
    rw [le_div_iff₀ hrR,mul_comm,h.2.2.2]
    linarith only [h.2.1,hθ]
  have hBd : 32*B i ≤ a.d := by
    change (B i:ℝ)^2/(a.d:ℝ) < 1/32 at hB
    have hc := (div_lt_iff₀ hdR).mp hB
    have hNat : B i ≤ B i*B i := by
      by_cases h : B i = 0
      · simp [h]
      · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
    have hReal : (B i:ℝ) ≤ (B i:ℝ)^2 := by exact_mod_cast (by simpa [pow_two] using hNat)
    exact_mod_cast (show (32:ℝ)*B i ≤ a.d by linarith only [hc,hReal])
  have hEnd : 4*B i*a.r ≤ a.n := by
    have hdB : (32:ℝ)*B i ≤ a.d := by exact_mod_cast hBd
    have hpr : (a.d:ℝ)*(a.r:ℝ) ≤ (3/2)*(a.n:ℝ) := by
      have h := (le_div_iff₀ hrR).mp hp
      have h := mul_le_mul_of_nonneg_right h hnR.le
      calc
        _ = a.p*(a.r:ℝ)*(a.n:ℝ) := by unfold Parameters.p; field_simp
        _ ≤ _ := h
    have h := mul_le_mul_of_nonneg_right hdB hrR.le
    exact_mod_cast (show (4:ℝ)*B i*a.r ≤ a.n by nlinarith only [h,hpr,show 0 ≤ (B i:ℝ)*a.r by positivity])
  have hEnd' := (Nat.mul_le_mul_right a.r (Nat.mul_le_mul_right (B i) (by decide : 2 ≤ 4))).trans hEnd
  have hMid : 0 < a.n-2*B i*a.r := by
    have hA : 4*B i*a.r = 2*(2*B i*a.r) := by ring
    omega
  have hL : 2*(a.r*S i) ≤ a.n-2*B i*a.r := by
    have h := (div_lt_iff₀ (by exact_mod_cast hMid : 0 < ((a.n-2*B i*a.r:ℕ):ℝ))).mp hM
    exact_mod_cast (show (2:ℝ)*(a.r*S i:ℕ) ≤ (a.n-2*B i*a.r:ℕ) by linarith only [h])
  refine ⟨hr,hn,hd,hdn,hBd,hEnd,hp₀,hp,hS₀,hL,?_,?_⟩
  · exact (by exact_mod_cast (show 1 ≤ a.r by omega) : (1:ℝ) ≤ a.r).trans hLi
  · have h₁ : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h₂ : (2:ℝ) ≤ S i := by exact_mod_cast hSi
    have h : Real.exp 1 ≤ 2+(S i:ℝ) := by linarith only [h₁,h₂]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h

theorem section_discard_limit (B : ℕ → ℕ) (hB : B = 0 ∨ Tendsto B atTop atTop) :
    Tendsto (fun i => if B i = 0 then 0 else Real.exp (-(B i:ℝ)/7)) atTop (𝓝 0) := by
  rcases hB with h | h
  · simp [h]
  have hEventually : ∀ᶠ i in atTop, B i ≠ 0 :=
    (h.eventually_gt_atTop 0).mono fun _ h => h.ne'
  have hReal := (tendsto_natCast_atTop_atTop (R := ℝ)).comp h
  have hDiv : Tendsto (fun i => (B i:ℝ)/7) atTop atTop :=
    hReal.atTop_div_const (by norm_num)
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hDiv).congr' ?_
  filter_upwards [hEventually] with i hi
  simp only [Function.comp_apply,neg_div,ite_eq_right hi]

end Diffuse
