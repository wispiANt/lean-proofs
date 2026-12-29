module
public import Critical.RoundedGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem depth_atom (hp : Parameters p) (ha : 0 < α) (s : Small α ε)
    (h : Estimates α ε η p i j P k) (hx : 1-p i ∈ Set.Icc α (1/2:ℝ))
    (v : 0 < η) (z : 8*η*(-log α) ≤ 1) :
    ε*exp (scale ε/4) ≤ (1-p i)^k := by
  have a := (hp.omit i).1
  have e := s.pos
  have L : 0 < scale ε := by linarith [s.low]
  have d : (k:ℝ) ≤ length (1-p i) ε+2*η*scale ε := by
    apply le_of_mul_le_mul_left _ e
    linarith only [h.lower,h.diff,sq_nonneg (P 0 i ∅-P 0 j ∅)]
  have g : 0 < -log (1-p i) := neg_pos.mpr (log_neg a (hp.omit i).2)
  have b := mul_le_mul_of_nonneg_right d g.le
  have c : length (1-p i) ε*(-log (1-p i)) = scale ε/2 := by
    unfold length
    field_simp [show log (1-p i) ≠ 0 by linarith]
  have q := mul_le_mul_of_nonneg_left (log_le_log ha hx.1) (mul_pos v L).le
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul e.ne' (exp_pos _).ne',log_exp,log_pow]
  linarith only [b,c,q,mul_le_mul_of_nonneg_right z L.le,show scale ε = -log ε from rfl]

theorem atom_absorb {C : ℝ} (ha : 0 < α) (v : 0 < η) (z : 8*η*(-log α) ≤ 1)
    (w : 0 < t) (a : 0 < C) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {r k : ℕ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r},
      Parameters p → 1-p i ∈ Set.Icc α (1/2:ℝ) → Estimates α ε η p i j P k →
      ε*k*(C*k^2) ≤ t*(1-p i)^k := by
  have y : Tendsto (fun ε => scale ε/4) (𝓝[>] (0:ℝ)) atTop :=
    scale_top.atTop_div_const (by norm_num)
  filter_upwards [small_eventually ha,((tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp y).eventually
    (gt_mem_nhds (show 0 < t/(64000*C) by positivity))] with ε s g
  intro r k p i j P hp hx h
  change (scale ε/4)^3*exp (-(scale ε/4)) < _ at g
  rw [exp_neg,← div_eq_mul_inv,div_lt_div_iff₀ (exp_pos _) (by positivity)] at g
  have e := s.pos
  have q := pow_le_pow_left₀ (Nat.cast_nonneg k) h.size 3
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (depth_atom hp ha s h hx v z) w.le)
  linarith only [mul_le_mul_of_nonneg_right q (mul_pos e a).le,mul_le_mul_of_nonneg_left g.le e.le]

theorem deficit_atom (hp : Parameters p) (l : 1-p i ≤ 1/2) (X : Cells r k) (j : Fin r)
    (A : PointSet k) :
    (1-p i)^k*max (deficit X i j A) 0 ≤ lossF (1-p i) X i j := by
  have e := (hp.omit i).1
  have a (B : PointSet k) := atom_min e le_rfl (show 1-p i ≤ 1-(1-p i) by linarith) B
  exact (mul_le_mul_of_nonneg_right (a A) (le_max_right _ _)).trans
    (single_le_sum (f := fun B => atomMass (1-p i) B*max (deficit X i j B) 0)
      (fun B _ => mul_nonneg ((pow_pos e _).le.trans (a B)) (le_max_right _ _)) (mem_univ A))
end Critical.TwoRow
