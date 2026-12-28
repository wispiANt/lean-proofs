module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.OneSidedStartLaw

@[expose] public section

open scoped BigOperators Interval

namespace WindowMerge

noncomputable section

/-- Norm for tests against a nonnegative finite marginal law. -/
def finiteMarginalL2 {A : Type*} [Fintype A] (μ f : A → ℝ) :=
  Real.sqrt (∑ a, μ a*(f a)^2)

theorem finite_marginal_atom_bound {A : Type*} [Fintype A]
    (μ f : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (a : A) (hmass : 1/4 ≤ μ a) :
    |f a| ≤ 2*finiteMarginalL2 μ f := by
  classical
  let W := ∑ b, μ b*(f b)^2
  have hW : 0 ≤ W := Finset.sum_nonneg fun b _ => mul_nonneg (hμ b) (sq_nonneg _)
  have hsingle : μ a*(f a)^2 ≤ W :=
    Finset.single_le_sum (fun b _ => mul_nonneg (hμ b) (sq_nonneg _)) (Finset.mem_univ a)
  have hsq : (|f a|)^2 ≤ (2*Real.sqrt W)^2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hW]
    nlinarith only [hsingle,mul_le_mul_of_nonneg_right hmass (sq_nonneg (f a))]
  exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- Coefficient of the change of start for one ordered triple at unit
mark rate and unit start increment. -/
def oneSidedMarkCoefficient {ι β : Type*}
    (v : Fin 3 → ℝ) (f : (ι → Fin 3) → ℝ) (g : (β → Fin 3) → ℝ)
    (side : Bool) (a b o : Fin 3) : ℝ :=
  max (v a-v b) 0 * f (fun _ => if side then a else b) *
    (g (fun _ => a)-g (fun _ => b)) +
    max (v b-v o) 0 * f (fun _ => a) * (g (fun _ => o)-g (fun _ => b))

/-- The exact support on constant path states gives an L²-bilinear
bound for one ordered triple, and hence also for its uniform average. -/
theorem one_sided_mark_coefficient_L2 {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (v : Fin 3 → ℝ) (f : (ι → Fin 3) → ℝ) (g : (β → Fin 3) → ℝ)
    (μ : (ι → Fin 3) → ℝ) (ν : (β → Fin 3) → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hv : ∀ x, |v x| ≤ τ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hμatom : ∀ a : Fin 3, 1/4 ≤ μ (fun _ => a))
    (hνatom : ∀ a : Fin 3, 1/4 ≤ ν (fun _ => a))
    (side : Bool) (a b o : Fin 3) :
    |oneSidedMarkCoefficient v f g side a b o| ≤
      32*τ*finiteMarginalL2 μ f*finiteMarginalL2 ν g := by
  let F := finiteMarginalL2 μ f
  let G := finiteMarginalL2 ν g
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hf (x : Fin 3) : |f (fun _ => x)| ≤ 2*F :=
    finite_marginal_atom_bound μ f hμ _ (hμatom x)
  have hg (x : Fin 3) : |g (fun _ => x)| ≤ 2*G :=
    finite_marginal_atom_bound ν g hν _ (hνatom x)
  have hx (a b : Fin 3) : max (v a-v b) 0 ≤ 2*τ :=
    max_le (by linarith only [le_abs_self (v a),neg_le_abs (v b),hv a,hv b]) (by positivity)
  have hy (a b : Fin 3) : |g (fun _ => a)-g (fun _ => b)| ≤ 4*G := by
    have hh := abs_add_le (g (fun _ => a)) (-g (fun _ => b))
    rw [← sub_eq_add_neg,abs_neg] at hh
    linarith only [hh,hg a,hg b]
  have hterm (a b c u s : Fin 3) :
      |max (v a-v b) 0 * f (fun _ => c) * (g (fun _ => u)-g (fun _ => s))| ≤
        16*τ*F*G := by
    rw [abs_mul,abs_mul,abs_of_nonneg (le_max_right _ _)]
    have h1 := mul_le_mul (hx a b) (hf c) (abs_nonneg _) (by positivity : 0 ≤ 2*τ)
    have h2 := mul_le_mul h1 (hy u s) (abs_nonneg _) (by positivity : 0 ≤ 2*τ*(2*F))
    exact h2.trans_eq (by ring)
  unfold oneSidedMarkCoefficient
  refine (abs_add_le _ _).trans ?_
  have hfirst :
      |max (v a-v b) 0 * f (fun _ => if side then a else b) *
        (g (fun _ => a)-g (fun _ => b))| ≤ 16*τ*F*G := by
    cases side
    · simpa only [Bool.false_eq_true, ite_false] using hterm a b b a b
    · simpa only [ite_true] using hterm a b a a b
  exact (add_le_add hfirst (hterm b o a o b)).trans_eq (by
    dsimp only [F,G]
    ring)

theorem one_sided_uniform_triple_coefficient_L2 {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (v : Fin 3 → ℝ) (f : (ι → Fin 3) → ℝ) (g : (β → Fin 3) → ℝ)
    (μ : (ι → Fin 3) → ℝ) (ν : (β → Fin 3) → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hv : ∀ x, |v x| ≤ τ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hμatom : ∀ a : Fin 3, 1/4 ≤ μ (fun _ => a))
    (hνatom : ∀ a : Fin 3, 1/4 ≤ ν (fun _ => a)) (side : Bool) :
    |(∑ e : Equiv.Perm (Fin 3), oneSidedMarkCoefficient v f g side (e 0) (e 1) (e 2)) /
      (Fintype.card (Equiv.Perm (Fin 3)) : ℝ)| ≤
        32*τ*finiteMarginalL2 μ f*finiteMarginalL2 ν g := by
  classical
  let n : ℝ := Fintype.card (Equiv.Perm (Fin 3))
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  rw [abs_div,abs_of_pos hn]
  apply (div_le_iff₀ hn).2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin 3), 32*τ*finiteMarginalL2 μ f*finiteMarginalL2 ν g :=
      Finset.sum_le_sum fun e _ => one_sided_mark_coefficient_L2 v f g μ ν τ hτ hv hμ hν
        hμatom hνatom side (e 0) (e 1) (e 2)
    _ = _ := by simp [n,nsmul_eq_mul,mul_comm]

/-- Expected change of the mixed test for a uniform ordering of one
triple, with constant mark densities on the interval of observation. -/
def oneSidedStartDifference {ι β : Type*}
    (v : Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ)
    (f : (ι → Fin 3) → ℝ) (g : (β → Fin 3) → ℝ) (κ L R lo hi : ℝ) : ℝ :=
  (∑ e : Equiv.Perm (Fin 3),
    (κ*max (v (e 0)-v (e 1)) 0 *
      (∫ u in L..R, f (observeMark t (e 0) (e 1) u) *
        (g (fun _ => if u ≤ hi then e 0 else e 1)-g (fun _ => if u ≤ lo then e 0 else e 1))) +
    κ*max (v (e 1)-v (e 2)) 0 * f (fun _ => e 0) *
      ((∫ u in L..R, g (observeMark r (e 1) (e 2) (u-hi))) -
        (∫ u in L..R, g (observeMark r (e 1) (e 2) (u-lo)))))) /
    (Fintype.card (Equiv.Perm (Fin 3)) : ℝ)

theorem one_sided_start_difference_L2 {ι β : Type*}
    [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (v : Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ)
    (f : (ι → Fin 3) → ℝ) (g : (β → Fin 3) → ℝ)
    (μ : (ι → Fin 3) → ℝ) (ν : (β → Fin 3) → ℝ)
    (τ κ L R lo hi : ℝ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hv : ∀ x, |v x| ≤ τ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hμatom : ∀ a : Fin 3, 1/4 ≤ μ (fun _ => a))
    (hνatom : ∀ a : Fin 3, 1/4 ≤ ν (fun _ => a))
    (hL : L ≤ lo) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (hLBO : ∀ i, L-lo ≤ r i) (hRBO : ∀ i, r i ≤ R-hi)
    (side : Bool) (hside : (if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i)) :
    |oneSidedStartDifference v t r f g κ L R lo hi| ≤
      κ*(hi-lo)*(32*τ*finiteMarginalL2 μ f*finiteMarginalL2 ν g) := by
  unfold oneSidedStartDifference
  have he (e : Equiv.Perm (Fin 3)) := one_sided_triple_start_difference
    t r f g (e 0) (e 1) (e 2) v κ L R lo hi hL hlohi hR hLBO hRBO side hside
  simp_rw [he]
  change |(∑ e : Equiv.Perm (Fin 3), κ*(hi-lo) *
    oneSidedMarkCoefficient v f g side (e 0) (e 1) (e 2)) /
    (Fintype.card (Equiv.Perm (Fin 3)) : ℝ)| ≤ _
  rw [← Finset.mul_sum, mul_div_assoc, abs_mul, abs_of_nonneg (mul_nonneg hκ (sub_nonneg.mpr hlohi))]
  exact mul_le_mul_of_nonneg_left (one_sided_uniform_triple_coefficient_L2 v f g μ ν τ hτ
    hv hμ hν hμatom hνatom side) (mul_nonneg hκ (sub_nonneg.mpr hlohi))

end
end WindowMerge
