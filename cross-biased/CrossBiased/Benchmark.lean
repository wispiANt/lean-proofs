module

public import CrossBiased.Near

@[expose] public section
open Filter Topology Real Finset
namespace CrossBiased
noncomputable section

def edge (t m : ℕ) := (m+(t-1))/2
def leftBias (t m : ℕ) := bias t m 1
def rightBias (t m : ℕ) := bias t m (-1)
def boundary (t : ℕ) (x : ℕ → ℝ) (m : ℕ) := bin m (x m) (edge t m)
def benchmark (t m : ℕ) :=
  tail m (leftBias t m) (edge t m)*tail m (rightBias t m) (edge t m+1)

variable {t : ℕ} (ht : 2 ≤ t)
include ht

theorem bias_order {m : ℕ} (hm : t ≤ m) :
    0 < leftBias t m ∧ leftBias t m < rightBias t m ∧ rightBias t m < 1/2 := by
  obtain ⟨_,_,a,_,_,b⟩ := bias_domain ht hm
  refine ⟨a,?_,b⟩
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  unfold leftBias rightBias bias
  field_simp
  linarith

theorem benchmark_mem {m : ℕ} (hm : t+1 ≤ m) (he : m%2 = (t-1)%2) :
    benchmark t m ∈ unrestricted t (leftBias t m) (rightBias t m) := by
  refine ⟨m-edge t m,m-(edge t m+1),?_⟩
  unfold benchmark bp edge
  rw [show t+(m-(m+(t-1))/2)+(m-((m+(t-1))/2+1)) = m by omega,
    tail_H _ _ _ (by omega),tail_H _ _ _ (by omega)]

def between (t : ℕ) (x : ℕ → ℝ) :=
  ∀ᶠ m in atTop, leftBias t m ≤ x m ∧ x m ≤ rightBias t m

theorem edge_error {x : ℕ → ℝ} (hx : between t x) :
    Tendsto (fun m : ℕ => (m:ℝ)*(bin m (1/2) (m/2)-boundary t x m)) atTop (𝓝 0) := by
  have h : ∀ᶠ m : ℕ in atTop, 0 ≤ (m:ℝ)*(bin m (1/2) (m/2)-boundary t x m) ∧
      (m:ℝ)*(bin m (1/2) (m/2)-boundary t x m) ≤ 3*(t:ℝ)^2*bin m (1/2) (m/2) := by
    filter_upwards [eventually_ge_atTop t,hx] with m hm hm'
    obtain ⟨a,_,b⟩ := bias_order ht hm
    apply near_bound (by unfold edge; omega) (by unfold edge; omega)
      (a.le.trans hm'.1) (hm'.2.trans b.le)
    · have hp : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have e := hm'.1
      unfold leftBias bias at e
      field_simp at e
      linarith
    · rw [sub_le_iff_le_add]
      exact_mod_cast (show 2*edge t m ≤ t+m by unfold edge; omega)
  exact squeeze_zero' (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)
    (by simpa using central_vanish.const_mul (3*(t:ℝ)^2))

theorem edge_limit {x : ℕ → ℝ} (hx : between t x) :
    Tendsto (fun m : ℕ => √(m:ℝ)*boundary t x m) atTop (𝓝 (√(2/π))) := by
  have e := (edge_error ht hx).div_atTop
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine (show Tendsto _ _ (𝓝 (√(2/π))) from by simpa only [sub_zero] using central_limit.sub e).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [Function.comp_apply]
  rw [sub_eq_iff_eq_add,← sub_eq_iff_eq_add',←mul_sub,eq_div_iff (by positivity)]
  nlinarith only [congrArg (fun y : ℝ => y*(bin m (1/2) (m/2)-boundary t x m))
    (Real.sq_sqrt (Nat.cast_nonneg m))]

omit ht in
theorem bias_tendsto (a : ℝ) : Tendsto (fun m => bias t m a) atTop (𝓝 (1/2)) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop ((2*((t:ℝ)-1)+a)/4)
  simpa only [bias,sub_zero,div_div] using
    (tendsto_const_nhds (x := (1:ℝ)/2)).sub h

theorem edge_ratio : Tendsto (fun m : ℕ => (edge t m : ℝ)/m) atTop (𝓝 (1/2)) := by
  have h := (tendsto_const_nhds (x := (1:ℝ)/2)).add
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop t)
  refine tendsto_const_nhds.squeeze' (by simpa using h) ?_ ?_
  · filter_upwards [eventually_ge_atTop t] with m hm
    have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    have e : (m:ℝ) ≤ 2*edge t m := by exact_mod_cast (show m ≤ 2*edge t m by unfold edge; omega)
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop t] with m hm
    have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    have e : 2*(edge t m:ℝ) ≤ m+t := by exact_mod_cast (show 2*edge t m ≤ m+t by unfold edge; omega)
    field_simp
    linarith

theorem tail_difference :
    Tendsto (fun m : ℕ => √(m:ℝ)*(tail m (rightBias t m) (edge t m) -
      tail m (leftBias t m) (edge t m))) atTop (𝓝 (√(2/π)/2)) := by
  have h (m : ℕ) : ∃ x : ℝ, t ≤ m →
      x ∈ Set.Ioo (leftBias t m) (rightBias t m) ∧
      tail m (rightBias t m) (edge t m) - tail m (leftBias t m) (edge t m) =
      (rightBias t m-leftBias t m)*(edge t m*bin m x (edge t m)/x) := by
    by_cases hm : t ≤ m
    · obtain ⟨a,b,c⟩ := bias_order ht hm
      obtain ⟨x,hx⟩ := tail_slope (show edge t m ≤ m by unfold edge; omega) a
        (show rightBias t m < 1 by linarith) b
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun he => (hm he).elim⟩
  choose x hx using h
  have e : between t x := (eventually_ge_atTop t).mono fun m hm =>
    ⟨(hx m hm).1.1.le,(hx m hm).1.2.le⟩
  have lim : Tendsto x atTop (𝓝 (1/2)) :=
    (bias_tendsto (t := t) 1).squeeze' (bias_tendsto (-1))
      (e.mono fun _ a => a.1) (e.mono fun _ a => a.2)
  have d := (((edge_limit ht e).mul (edge_ratio ht)).div lim (by norm_num)).div_const 2
  rw [show √(2/π)*(1/2)/(1/2)/2 = √(2/π)/2 by ring] at d
  refine d.congr' ?_
  filter_upwards [eventually_ge_atTop t] with m hm
  rw [(hx m hm).2,show rightBias t m-leftBias t m = 1/2/m by
    unfold leftBias rightBias bias
    rw [← div_div,← div_div]
    ring]
  simp only [Pi.div_apply,boundary]
  ring
end
end CrossBiased
