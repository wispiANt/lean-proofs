module
public import Critical.HeadDeficit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem profile_empty (hp : Parameters p) (b : Admissible p 1 P) (S : Finset (Fin r)) (k : ℕ) :
    emptyLoss S (P k) ≤ emptyLoss S (P 0) := by
  apply sum_le_sum
  intro m _
  rw [b.law.base k m]
  apply sub_le_sub_left
  exact (mean_mono (hp.omit m) (fun A => (b.order k).1 m (empty_subset A))).trans_eq
    (mean_const _ _)

theorem head_saving (ha : 0 < α) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {r k : ℕ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r},
      Parameters p → p j = 1-p i+ε → 1-p i ∈ Set.Icc α (1/2:ℝ) →
      Admissible p 1 P → Estimates α ε η p i j P k →
      k*ε+(P 0 i ∅-P 0 j ∅)^2+lossF (1-p i) (P k) i j ≤
        ε*length (1-p i) ε+7*η*(β ε)^2 := by
  filter_upwards [small_eventually ha,mean_bias_small ha v] with ε s g
  intro r k p i j P hp e x b h
  have w := g (f := fun A : PointSet k => P k j Aᶜ) x h.size
    (fun A => ⟨b.cube.1 k j Aᶜ,b.cube.2 k j Aᶜ⟩)
  rw [← e] at w
  have y := h.loss_bound s hp b v.le w
  have L : 0 ≤ scale ε := by linarith [s.low]
  rw [β,sq_sqrt (mul_nonneg s.pos.le L)]
  linarith only [h.lower,h.gap,y,mul_le_mul_of_nonneg_left
    ((profile_empty hp b _ k).trans h.failure) v.le]

theorem lossF_nonneg (hp : Parameters p) (X : Cells r k) (i j : Fin r) :
    0 ≤ lossF (1-p i) X i j :=
  (mean_const (k := k) (1-p i) 0).symm.le.trans
    (mean_mono (hp.omit i) fun _ => le_max_right _ _)

theorem lossV_nonneg (hp : Parameters p) (b : Admissible p 1 P) (k : ℕ) (i : Fin r) :
    0 ≤ lossV (1-p i) (P k i) :=
  (mean_const (k := k) (1-p i) 0).symm.le.trans
    (mean_mono (hp.omit i) fun A => (minor_mem (show P k i A ∈ Set.Icc (0:ℝ) 1 from
      ⟨b.cube.1 k i A,b.cube.2 k i A⟩)).1)

theorem Estimates.minority (h : Estimates α ε η p i j P k) (s : Small α ε)
    (hp : Parameters p) (b : Admissible p 1 P) (v : 0 ≤ η)
    {B : ℝ} (g : lossF (1-p i) (P k) i j ≤ B*(β ε)^2) :
    lossV (1-p i) (P k i) ≤ 2*gapFactor r α*(B+4*η)*β ε := by
  have y := lossV_le (hp.omit i) s (f := P k i)
    (fun A => ⟨b.cube.1 k i A,b.cube.2 k i A⟩)
  have w := (mul_le_mul_of_nonneg_left y s.bp.le).trans (h.cost_bound s hp)
  have l := (profile_empty hp b _ k).trans h.failure
  rw [show ε*scale ε = (β ε)^2 from (sq_sqrt
    (mul_nonneg s.pos.le (show 0 ≤ scale ε by linarith [s.low]))).symm] at l
  apply le_of_mul_le_mul_left _ s.bp
  refine w.trans ?_
  have z := mul_le_mul_of_nonneg_left (add_le_add g (mul_le_mul_of_nonneg_left l v))
    (mul_pos (show (0:ℝ)<2 by norm_num) (gapFactor_pos r s.ha)).le
  linarith only [z]
end Critical.TwoRow
