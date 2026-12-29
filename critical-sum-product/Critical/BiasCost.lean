module
public import Critical.OddBias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real CrossMany Filter Topology
namespace Critical.TwoRow
variable {k : ℕ} {x y α : ℝ}

private theorem combine {a b u v n : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hn : 0 ≤ n)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (l : x*(1-x)*u^2 ≤ n*(a-a^2)) (r : x*(1-x)*v^2 ≤ n*(b-b^2)) :
    x*(1-x)*((1-x)*u+x*v+(b-a))^2 ≤
      (n+1)*(((1-x)*a+x*b)-((1-x)*a+x*b)^2) := by
  let w := x*(1-x)
  let s := (1-x)*u+x*v
  have p := hx.1
  have q := sub_pos.mpr hx.2
  have z := mul_pos p q
  have t : w*s^2 ≤ n*((1-x)*(a-a^2)+x*(b-b^2)) := by
    unfold s w
    linarith only [mul_le_mul_of_nonneg_left l q.le,mul_le_mul_of_nonneg_left r p.le,
      mul_nonneg (sq_nonneg (x*(1-x))) (sq_nonneg (u-v))]
  rcases hn.eq_or_lt with e|g
  · rw [← e,zero_mul] at l r
    have f : u = 0 := by nlinarith [nonpos_of_mul_nonpos_right l z]
    have h : v = 0 := by nlinarith [nonpos_of_mul_nonpos_right r z]
    rw [f,h,← e]
    linarith only [mul_nonneg q.le (mul_nonneg ha.1 (sub_nonneg.mpr ha.2)),
      mul_nonneg p.le (mul_nonneg hb.1 (sub_nonneg.mpr hb.2))]
  change w*(s+(b-a))^2 ≤ _
  apply le_of_mul_le_mul_left _ g
  have h := mul_nonneg z.le (sq_nonneg (s-n*(b-a)))
  have b' := mul_le_mul_of_nonneg_left t (show 0 ≤ n+1 by positivity)
  unfold w at *
  linarith only [h,b']

theorem mass_derivative (hx : x ∈ Set.Ioo (0:ℝ) 1) (D : Family k) :
    ∃ u : ℝ, HasDerivAt (fun t => μ t D) u x ∧
      x*(1-x)*u^2 ≤ k*(μ x D-(μ x D)^2) := by
  induction k with
  | zero =>
    have h (t : ℝ) : μ t D = D.card := by
      simp [μ,show ∀ A : PointSet 0, A = ∅ from fun _ => Subsingleton.elim _ _]
    simp only [h]
    exact ⟨0,hasDerivAt_const _ _,by simp⟩
  | succ k ih =>
    obtain ⟨u,du,hu⟩ := ih (absent D)
    obtain ⟨v,dv,hv⟩ := ih (present D)
    refine ⟨(1-x)*u+x*v+(μ x (present D)-μ x (absent D)),?_,?_⟩
    case refine_2 =>
      rw [mass_sections,Nat.cast_succ]
      exact combine hx (Nat.cast_nonneg k) (mass_mem hx _) (mass_mem hx _) hu hv
    simp_rw [mass_sections]
    convert (((hasDerivAt_id' x).const_sub 1).mul du).add ((hasDerivAt_id' x).mul dv) using 1
    ring

theorem bias_cost (ha : 0 < α) (h : α ≤ x) (l : x < y) (u : y ≤ 3/4) (D : Family k) :
    |μ y D-μ x D| ≤ (y-x)*(2*√k/α) := by
  have mem (z) (hz : z ∈ Set.Icc x y) : z ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨ha.trans_le (h.trans hz.1),by linarith [hz.2]⟩
  have d (z) (hz : z ∈ Set.Icc x y) := mass_derivative (mem z hz) D
  let f := fun z => μ z D
  have e (z) (hz : z ∈ Set.Icc x y) : HasDerivAt f (deriv f z) z :=
    (d z hz).choose_spec.1.differentiableAt.hasDerivAt
  obtain ⟨z,hz,w⟩ := exists_hasDerivAt_eq_slope f (deriv f) l
    (fun z hz => (e z hz).continuousAt.continuousWithinAt) (fun z hz => e z (Set.Ioo_subset_Icc_self hz))
  obtain ⟨v,j,b⟩ := d z (Set.Ioo_subset_Icc_self hz)
  rw [show deriv f z = v from j.deriv] at w
  have a : α^2 ≤ 4*(z*(1-z)) := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (h.trans hz.1.le)),mul_nonneg (mem z
      (Set.Ioo_subset_Icc_self hz)).1.le (sub_nonneg.mpr (hz.2.le.trans u))]
  have g : |v| ≤ 2*√k/α := by
    rw [le_div_iff₀ ha]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg v),b,
      mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) (sq_nonneg (μ z D-1/2))]
  rw [w,abs_div,abs_of_pos (sub_pos.mpr l),div_le_iff₀ (sub_pos.mpr l),mul_comm] at g
  exact g
end Critical.TwoRow
