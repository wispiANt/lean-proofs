module
public import Critical.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology
namespace Critical.TwoRow
variable {P C ε δ α x η : ℝ}

def charge (ε δ x : ℝ) := β ε*H (scale ε) x+δ

theorem beta_log : Tendsto (fun ε => β ε*scale ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun ε => ε*scale ε^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp scale_top).congr'
    filter_upwards [self_mem_nhdsWithin] with ε e
    simp only [Function.comp_apply,scale,neg_neg,exp_log (show 0 < ε from e),mul_comm]
  have y := h.sqrt
  rw [sqrt_zero] at y
  apply y.congr'
  filter_upwards [self_mem_nhdsWithin,scale_top.eventually (eventually_ge_atTop 0)] with ε e l
  rw [show ε*scale ε^3=ε*scale ε*scale ε^2 by ring,sqrt_mul (mul_nonneg
    (show 0 < ε from e).le l),sqrt_sq l,β]

theorem clip_spread (s : Small α ε) (a : x ∈ Set.Icc (0:ℝ) 1) (c : 0 < C) :
    spread (C*ε) x ^ 2 ≤ 12*C*ε*H (scale ε) x ^ 2+
      (24*C+128*C^2)*ε^2*scale ε*x := by
  have e := s.pos
  have v := a.1
  unfold spread
  have h := sq_nonneg (√(6*(C*ε))*J x-8*(C*ε)*√x)
  rw [sub_sq,mul_pow,mul_pow (8*(C*ε)),sq_sqrt (by positivity),sq_sqrt v] at h
  rw [add_sq,mul_pow,mul_pow (8*(C*ε)),sq_sqrt (by positivity),sq_sqrt v]
  have u := mul_nonneg (sub_nonneg.mpr (show 1 ≤ scale ε by linarith [s.low])) v
  linarith only [h,mul_le_mul_of_nonneg_left (clip_bound s a) (mul_pos c e).le,
    mul_nonneg (mul_nonneg c.le (sq_nonneg ε)) u,mul_nonneg (mul_nonneg (sq_nonneg C) (sq_nonneg ε)) u]

theorem absorb_square (s : Small α ε) (a : x ∈ Set.Icc (0:ℝ) 1) (c : 0 < C)
    (p : P ∈ Set.Icc (0:ℝ) 1) (z : 0 ≤ δ) (w : ε*(1-P) ≤ 2*δ)
    (h : β ε*scale ε ≤ 1) :
    scale ε*(1-P)*spread (C*ε) x ^ 2 ≤ (60*C+256*C^2)*charge ε δ x ^ 2 := by
  have e := s.pos
  have l : 0 ≤ scale ε := by linarith [s.low]
  have b := s.bp
  have g := H_ge a l
  let H' := H (scale ε) x
  have y : 0 ≤ H' := a.1.trans g
  have u : β ε^2 = ε*scale ε := sq_sqrt (mul_nonneg e.le l)
  have t : scale ε*(1-P)*(ε^2*scale ε*x) ≤ 2*δ*(β ε*H') := by
    calc
      _ = ε*(1-P)*(β ε*scale ε)*(β ε*x) := by
        linear_combination -(ε*(1-P)*scale ε*x)*u
      _ ≤ 2*δ*1*(β ε*H') := by
        exact mul_le_mul (mul_le_mul w h (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left g b.le) (mul_nonneg b.le a.1) (by positivity)
      _ = _ := by ring
  have f : scale ε*(1-P)*(ε*H'^2) ≤ (β ε*H')^2 := by
    rw [mul_pow,u]
    linarith only [mul_nonneg p.1 (show 0 ≤ ε*scale ε*H'^2 by positivity)]
  have m := mul_le_mul_of_nonneg_left (clip_spread s a c) (mul_nonneg l (sub_nonneg.mpr p.2))
  change _ ≤ _*(β ε*H'+δ)^2
  have j : 0 ≤ δ*(β ε*H') := by positivity
  unfold H' at *
  linarith only [m,mul_le_mul_of_nonneg_left t (show 0 ≤ 24*C+128*C^2 by positivity),
    mul_le_mul_of_nonneg_left f c.le,mul_nonneg c.le j,
    mul_nonneg c.le (sq_nonneg δ),mul_nonneg (sq_nonneg C) (sq_nonneg δ),
    mul_nonneg c.le (sq_nonneg (β ε*H (scale ε) x)),
    mul_nonneg (sq_nonneg C) (sq_nonneg (β ε*H (scale ε) x)),
    mul_nonneg (sq_nonneg C) j]

def threshold (ε : ℝ) := 1/√(scale ε)

theorem threshold_lim : Tendsto threshold (𝓝[>] (0:ℝ)) (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp scale_top)

theorem root_threshold : ∀ᶠ ε in 𝓝[>] (0:ℝ), √ε ≤ threshold ε := by
  filter_upwards [self_mem_nhdsWithin,scale_top.eventually (eventually_gt_atTop 0),
    small_scale.eventually (gt_mem_nhds zero_lt_one)] with ε e l h
  rw [threshold,le_div_iff₀ (by positivity),← sqrt_mul (show 0 < ε from e).le]
  exact sqrt_le_one.mpr h.le

theorem absorb (ha : 0 < α) (c : 0 < C) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ P ∈ Set.Icc (0:ℝ) 1, threshold ε ≤ P →
      ∀ δ : ℝ, 0 ≤ δ → ε*(1-P) ≤ 2*δ → ∀ x ∈ Set.Icc (0:ℝ) 1,
      √(P*(1-P))*spread (C*ε) x ≤ η*P*charge ε δ x := by
  let K := 60*C+256*C^2
  filter_upwards [small_eventually ha,beta_log.eventually (gt_mem_nhds zero_lt_one),
    (tendsto_sqrt_atTop.comp scale_top).eventually (eventually_ge_atTop (K/η^2))] with ε s h l
  intro P p y δ z w x a
  have e : 0 < scale ε := by linarith [s.low]
  have g : 0 < √(scale ε) := sqrt_pos.mpr e
  have k : K ≤ η^2*scale ε*P := by
    have r := (div_le_iff₀ g).mp y
    have j : √(scale ε) ≤ scale ε*P := by
      have b := mul_le_mul_of_nonneg_right r g.le
      rw [mul_assoc,← sq,sq_sqrt e.le] at b
      linarith only [b]
    exact (div_le_iff₀ (sq_pos_of_pos v)).mp (l.trans j) |>.trans_eq (mul_comm _ _ |>.trans (mul_assoc _ _ _).symm)
  have y' := p.1
  have u : 0 ≤ charge ε δ x := add_nonneg (mul_nonneg s.bp.le (H_nonneg a.1)) z
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (mul_nonneg p.1 (sub_nonneg.mpr p.2)),mul_pow,mul_pow]
  apply le_of_mul_le_mul_left _ e
  have m := (absorb_square s a c p z w h.le).trans
    (mul_le_mul_of_nonneg_right k (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left m y']
end Critical.TwoRow
