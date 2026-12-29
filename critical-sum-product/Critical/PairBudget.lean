module
public import Critical.BiasCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real CrossMany Filter Topology
namespace Critical.TwoRow
variable {k b r : ℕ} {α ε η : ℝ} {p : Fin r → ℝ} {i j : Fin r}

theorem extra_factor (hp : Parameters p) (ne : i ≠ j) (e : p j = 1-p i+ε) :
    (∏ a ∈ One.rest i j, p a)^k * (1+k*ε) ≤ 1 := by
  let z := ∏ a ∈ One.rest i j, p a
  have y : 0 < z := prod_pos fun a _ => (hp.valid a).1
  have f : z^k ≤ exp (-(k:ℝ)*ε) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_exp,neg_mul,← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold z
    rw [log_prod (fun a _ => (hp.valid a).1.ne')]
    have w := sum_le_sum (s := One.rest i j) (fun a _ => log_le_sub_one_of_pos (hp.valid a).1)
    have m := (One.rest_sum ne (fun a => 1-p a)).trans hp.critical
    rw [sum_sub_distrib] at w m
    linarith
  rw [neg_mul,exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at f
  exact (mul_le_mul_of_nonneg_left (by rw [add_comm]; exact add_one_le_exp _)
    (pow_nonneg y.le _)).trans f

theorem winner_cost (hp : Parameters p) (ne : i ≠ j) (e : p j = 1-p i+ε)
    (ha : 0 < α) (hx : 1-p i ∈ Set.Icc α (1/2:ℝ)) (he : 0 < ε) (u : ε ≤ 1/4)
    {D : Family k} (h : Winner p i j D) :
    4*M p 1*(1+k*ε)+4*(μ (1-p i) D-1/2)^2 ≤ 1+8*ε*√k/α := by
  have g := bias_cost ha hx.1 (show 1-p i < p j by linarith)
    (by linarith [hx.2]) D
  rw [show p j-(1-p i) = ε by linarith,abs_le] at g
  have v := mass_mem (hp.omit i) D
  have z := mass_mem (hp.valid j) D
  have a := mul_le_mul_of_nonneg_left (extra_factor (k := k) hp ne e)
    (mul_nonneg v.1 (sub_nonneg.mpr z.2))
  rw [← mul_assoc,← One.paired_value ne,h.2] at a
  have t := mul_le_mul_of_nonneg_left g.1 v.1
  have w := mul_le_of_le_one_left (by positivity : 0 ≤ ε*(2*√k/α)) v.2
  rw [show 8*ε*√k/α = 4*(ε*(2*√k/α)) by ring]
  linarith only [a,t,w]

theorem small_scale : Tendsto (fun ε => ε*scale ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp scale_top).congr'
  filter_upwards [self_mem_nhdsWithin] with ε h
  simp only [Function.comp_apply,pow_one,scale,neg_neg,exp_log (show 0 < ε from h),mul_comm]

theorem absorb_cost (ha : 0 < α) (v : 0 < η) (k : ℕ) :
    8*√k/α ≤ η*k+16/(η*α^2) := by
  field_simp
  linarith only [sq_nonneg (η*α*√k-4),congrArg (fun t => η^2*α^2*t)
    (sq_sqrt (Nat.cast_nonneg k))]

theorem winner_budget (ha : 0 < α) (u : α ≤ 1/2) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (r : ℕ) (p : Fin r → ℝ), Parameters p →
      ∀ i j : Fin r, i ≠ j → 1-p i ∈ Set.Icc α (1/2:ℝ) → p j = 1-p i+ε →
      ∀ k : ℕ, ∀ D : Family k, Winner p i j D →
      (1-η)*k*ε+4*(μ (1-p i) D-1/2)^2 ≤ 1-4*M p 1+η*ε*scale ε ∧
      1-4*M p 1 ≤ ε*length (1-p i) ε+η*ε*scale ε := by
  have z : 0 < η/2 := by positivity
  have a : ∀ᶠ ε in 𝓝[>] (0:ℝ), (1+η)*(ε*scale ε) < η/2 :=
    (small_scale.const_mul (1+η)).eventually (gt_mem_nhds (by simpa using z))
  filter_upwards [self_mem_nhdsWithin,baseline ha u (show 0 < η/4 by positivity),a,
    scale_top.eventually (eventually_ge_atTop 1),
    scale_top.eventually (eventually_ge_atTop ((16/(η/2*α^2))/η)),
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)).filter_mono nhdsWithin_le_nhds]
    with ε hε b m f g w
  intro r p hp i j ne hx e k D h
  have d : 0 < ε := hε
  have l : 1-4*M p 1 ≤ ε*length (1-p i) ε+η*ε*scale ε := by linarith [b r p hp i j ne hx e]
  refine ⟨?_,l⟩
  have y : 1-4*M p 1 ≤ η/2 := by
    linarith only [l,m,mul_le_mul_of_nonneg_left
      (length_bounds (hp.omit i) hx.2 d f).2.1 d.le]
  have c := winner_cost hp ne e ha hx d w.le h
  rw [show 8*ε*√k/α = ε*(8*√k/α) by ring] at c
  linarith only [c,mul_le_mul_of_nonneg_right y (by positivity : (0:ℝ) ≤ k*ε),
    mul_le_mul_of_nonneg_left (absorb_cost ha z k) d.le,
    mul_le_mul_of_nonneg_left ((div_le_iff₀ v).mp g) d.le]
end Critical.TwoRow
