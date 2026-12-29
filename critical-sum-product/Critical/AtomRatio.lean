module
public import Critical.StrictSaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem beta_zero : Tendsto β (𝓝[>] (0:ℝ)) (𝓝 0) := by
  unfold β; simpa using small_scale.sqrt

theorem atom_lower (A : PointSet k) (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (_h : 0 ≤ t) (l : (1-t)*x ≤ y) (u : (1-t)*(1-x) ≤ 1-y) (v : t ≤ 1) :
    (1-k*t)*atomMass x A ≤ atomMass y A := by
  have a := hx.1
  have b := sub_pos.mpr hx.2
  have c := sub_nonneg.mpr v
  have e : 1-k*t ≤ (1-t)^k := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : -2 ≤ -t) k
  unfold atomMass
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans ?_
  have d := mul_le_mul (pow_le_pow_left₀ (by positivity) l A.card)
    (pow_le_pow_left₀ (by positivity) u (k-A.card)) (by positivity)
    (pow_nonneg ((mul_nonneg c a.le).trans l) _)
  rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (card_finset_fin_le A)] at d
  exact d

theorem atom_ratio (ha : 0 < α) (v : 0 < t) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {x : ℝ} {k : ℕ}, x ∈ Set.Icc α (1/2:ℝ) →
      (k:ℝ) ≤ 10*scale ε → ∀ A : PointSet k,
      |atomMass (x+ε) A-atomMass x A| ≤ t*β ε*atomMass x A := by
  filter_upwards [small_eventually ha,beta_zero.eventually
    (gt_mem_nhds (show 0 < t*α/20 by positivity)),
    (beta_zero.const_mul t).eventually (gt_mem_nhds (by norm_num : t*0 < 1)),
    (show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).eventually
      (gt_mem_nhds ha)] with ε s w j h
  intro x k hx l A
  have a := ha.trans_le hx.1
  have b := hx.2
  have c : α ≤ 1-x := by linarith [hx.1]
  have e := s.pos
  have u := div_pos e ha
  have d := (div_le_one ha).mpr h.le
  have g : x+ε < 1 := by linarith [hx.1,show ε < α from h]
  have m := atom_lower A (show x ∈ Set.Ioo (0:ℝ) 1 from ⟨a,by linarith⟩) u.le
    (show (1-ε/α)*x ≤ x+ε by nlinarith)
    (by linarith [mul_le_mul_of_nonneg_left c u.le,div_mul_cancel₀ ε ha.ne']) d
  have n := atom_lower A (show x+ε ∈ Set.Ioo (0:ℝ) 1 from ⟨by positivity,g⟩) u.le
    (show (1-ε/α)*(x+ε) ≤ x by
      linarith [mul_le_mul_of_nonneg_left hx.1 u.le,div_mul_cancel₀ ε ha.ne',mul_pos u e])
    (by nlinarith) d
  have z : 2*(k:ℝ)*(ε/α) ≤ t*β ε := by
    rw [← mul_div_assoc,div_le_iff₀ ha]
    have q : (β ε)^2 = ε*scale ε := sq_sqrt (mul_nonneg e.le (by linarith [s.low]))
    linarith only [q,mul_le_mul_of_nonneg_right l e.le,mul_le_mul_of_nonneg_right w.le s.bp.le]
  have B : 0 ≤ atomMass x A := by unfold atomMass; have : 0 < 1-x := (by linarith); positivity
  have D : 0 ≤ atomMass (x+ε) A := by unfold atomMass; have := sub_pos.mpr g; positivity
  have R : atomMass (x+ε) A ≤ 2*atomMass x A := by
    linarith only [n,mul_le_mul_of_nonneg_right (z.trans j.le) D]
  rw [abs_le]
  constructor
  · linarith only [m,mul_le_mul_of_nonneg_right z B,mul_nonneg (mul_pos v s.bp).le B]
  linarith only [n,mul_le_mul_of_nonneg_right z B,
    mul_le_mul_of_nonneg_left R (mul_nonneg (Nat.cast_nonneg k) u.le)]
end Critical.TwoRow
