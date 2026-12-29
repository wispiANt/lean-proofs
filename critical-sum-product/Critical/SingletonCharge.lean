module
public import Critical.LeastAtom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

def hitFactor (r : ℕ) (α : ℝ) := 10+64*(120*(2/α^2)*(4*gapFactor r α+1))

theorem hitFactor_pos (r : ℕ) (ha : 0 < α) : 0 < hitFactor r α := by
  have := gapFactor_pos r ha
  unfold hitFactor; positivity

private theorem charge_scalar {K d u M E D Z C : ℝ} (k : 1 ≤ K) (m : 0 ≤ M) (e : E ≤ 1)
    (z : 0 ≤ Z) (c : 0 ≤ C) (f : M*max d 0 ≤ Z) (b : M*D ≤ Z)
    (w : 1 ≤ 4*K*(u+d)) (q : M*(max u 0)^2*(E-D) ≤ C*Z) :
    M*E ≤ (10+64*C)*K^2*Z := by
  have l : K ≤ K^2 := by nlinarith
  have a := mul_le_mul_of_nonneg_right l z
  have j := mul_le_mul_of_nonneg_right k z
  have r : 0 ≤ C*K^2*Z := by positivity
  by_cases h : 1 ≤ 8*K*d
  · have p := mul_le_mul_of_nonneg_left (le_max_left d 0) m
    linarith only [mul_le_of_le_one_right m e,mul_le_mul_of_nonneg_right h m,
      mul_le_mul_of_nonneg_left (p.trans f) (show 0 ≤ K by linarith),a,j,z,r]
  by_cases i : E ≤ D
  · linarith only [mul_le_mul_of_nonneg_left i m,b,a,j,z,r]
  have p : 1 ≤ 8*K*max u 0 := by
    linarith only [w,h,mul_le_mul_of_nonneg_left (le_max_left u 0) (show 0 ≤ K by linarith)]
  have y := pow_le_pow_left₀ zero_le_one p 2
  linarith only [mul_le_mul_of_nonneg_right y (mul_nonneg m (sub_nonneg.mpr (le_of_not_ge i))),
    mul_le_mul_of_nonneg_left q (sq_nonneg K),b,a,j,z]

theorem cell_charge (hp : Parameters p) (b : Admissible p 1 P) (s : Small α ε)
    (h : Estimates α ε η p i j P k) (l : 1-p i ≤ 1/2) (_v : 0 ≤ η) (u : η ≤ 1)
    (a : Fin k) (ha : a ∈ strong (P k i)) (m : Fin r) (hm : m ∈ One.rest i j) :
    (1-p i)^k*P k m {a} ≤ hitFactor r α*k^2*
      (lossF (1-p i) (P k) i j+emptyLoss (One.rest i j) (P k)) := by
  let M := (1-p i)^k
  let D := emptyLoss (One.rest i j) (P k)
  let F := lossF (1-p i) (P k) i j
  let Z := F+D
  let G := gapFactor r α
  have e := s.pos
  have L : 1 ≤ scale ε := by linarith [s.low]
  have g : 0 < G := gapFactor_pos r s.ha
  have y : 0 ≤ M := (pow_pos (hp.omit i).1 k).le
  have w : M ≤ 1 := pow_le_one₀ (hp.omit i).1.le (hp.omit i).2.le
  have d : 0 ≤ D := sum_nonneg fun m _ => sub_nonneg.mpr (b.cube.2 k m ∅)
  have f : 0 ≤ F := lossF_nonneg hp _ _ _
  have z : 0 ≤ Z := add_nonneg f d
  have o : M*D ≤ D := mul_le_of_le_one_left d w
  obtain ⟨A,_,pA⟩ := (mem_strong a).mp ha
  let B := insert a A
  let U := P k i A+P k j Bᶜ-1
  have c : M*max (deficit (P k) i j B) 0 ≤ F := deficit_atom hp l _ _ _
  have V (X) : P k i X ∈ Set.Icc (0:ℝ) 1 := ⟨b.cube.1 k i X,b.cube.2 k i X⟩
  have r₁ : ε ≤ β ε := by
    apply le_sqrt_of_sq_le
    nlinarith [s.half]
  have T (X) : ε*(M*minor (P k i X)) ≤ 2*G*Z := by
    have q := (minority_atom (hp.omit i).1 l V X).trans (lossV_le (hp.omit i) s V)
    exact (mul_le_mul r₁ q (mul_nonneg y (minor_mem (V X)).1) s.bp.le).trans
      ((h.cost_bound s hp).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_of_le_one_left d u)) (by change 0 ≤ 2*G; positivity)))
  have Y : M*|deficit (P k) i j B| ≤ Z := by
    rcases le_total 0 (deficit (P k) i j B) with i'|i'
    · rw [abs_of_nonneg i']; rw [max_eq_left i'] at c; exact c.trans (le_add_of_nonneg_right d)
    rw [abs_of_nonpos i']
    have q : -deficit (P k) i j B ≤ D := by
      have j' := h.deficit_floor s b B
      change 0 ≤ _+η*D at j'
      linarith [mul_le_of_le_one_left d u]
    exact (mul_le_mul_of_nonneg_left q y).trans (o.trans (le_add_of_nonneg_left f))
  have J : minor (P k j Bᶜ) ≤ minor (P k i B)+|deficit (P k) i j B| := by
    have t := minor_shift (P k j Bᶜ) (1-P k i B)
    rw [show P k j Bᶜ-(1-P k i B) = -deficit (P k) i j B by unfold deficit; ring,
      abs_neg,minor,minor,sub_sub_cancel,min_comm (1-P k i B)] at t
    exact t
  have K : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from Nat.succ_le_of_lt (Fin.pos a))
  have aa := s.ha
  refine charge_scalar (u := U) K y (b.cube.2 k m {a}) z
    (by have := gapFactor_pos r aa; positivity) (c.trans (le_add_of_nonneg_right d))
    (o.trans (le_add_of_nonneg_left f)) ?_ ?_
  · unfold U deficit B; linarith only [pA]
  have R : ε*M*(minor (P k i A)+minor (P k j Bᶜ)) ≤ (4*G+1)*Z := by
    linarith only [T A,T B,mul_le_mul_of_nonneg_left J (mul_nonneg e.le y),
      mul_le_mul_of_nonneg_left Y e.le,mul_le_of_le_one_left z (show ε ≤ 1 by linarith [s.half])]
  have H := h.tests A a m hm
  unfold testCost at H
  change max U 0 ^ 2*(P k m {a}-D) ≤ 120*(2/α^2*ε)*(minor (P k i A)+minor (P k j Bᶜ)) at H
  change M*max U 0 ^ 2*(P k m {a}-D) ≤ 120*(2/α^2)*(4*G+1)*Z
  linarith only [mul_le_mul_of_nonneg_left H y,
    mul_le_mul_of_nonneg_left R (by positivity : 0 ≤ 120*(2/α^2))]
end Critical.TwoRow
