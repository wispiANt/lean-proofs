module
public import Critical.RoundSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

private theorem pair_scalar {a b A B F V D w : ℝ}
    (h : 1/8 ≤ a) (u : A ≤ 1) (e : 0 ≤ D) (d : D ≤ 1)
    (f : 0 ≤ F) (g : F ≤ 1) (v : 0 ≤ V)
    (c : |A-a| ≤ 3*V) (m : F/2-D-3*w*V ≤ A+B-(a+b))
    (s : (|a-b|+V)*V ≤ (F+D)/16384) (z : w*V ≤ (F+D)/16384) :
    F/64-2*D ≤ A*B-a*b := by
  have q : V ≤ 1/48 := by nlinarith [mul_nonneg (abs_nonneg (a-b)) v]
  have l : 1/16 ≤ A := by linarith [(abs_le.mp c).1]
  have R := mul_le_mul_of_nonneg_left
    (show F/2-D-3*((F+D)/16384) ≤ A+B-(a+b) by linarith) (show 0 ≤ A by linarith)
  have J := mul_le_mul_of_nonneg_right u (show 0 ≤ D+3*((F+D)/16384) by positivity)
  have T := mul_le_mul_of_nonneg_right l f
  have L := (le_abs_self ((a-b)*(A-a))).trans_eq (abs_mul _ _)
  have H := mul_le_mul_of_nonneg_left c (abs_nonneg (a-b))
  have W := pow_le_pow_left₀ (abs_nonneg _) c 2
  rw [sq_abs] at W
  linarith only [e,f,R,J,T,L,H,W,s,mul_nonneg (abs_nonneg (a-b)) v]

theorem rounded_gain (r : ℕ) (ha : 0 < α) (v : 0 < η) (w : 0 < t) (a : t ≤ 1)
    (y : η ≤ t^2/8) (small : savingFactor r α*t*(2*gapFactor r α) ≤ 1/16384) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {k : ℕ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r},
      Parameters p → p j = 1-p i+ε → 1-p i ∈ Set.Icc α (1/2:ℝ) →
      Admissible p 1 P → Estimates α ε η p i j P k →
      lossF (1-p i) (P k) i j/64-2*(η*emptyLoss (One.rest i j) (P k)) ≤
        μ (1-p i) (rounded (P k i))*(1-μ (p j) (rounded (P k i)))-P 0 i ∅*P 0 j ∅ := by
  filter_upwards [small_eventually ha,strict_saving r ha v w a y,atom_ratio ha w,
    (beta_zero.const_mul t).eventually (gt_mem_nhds (by norm_num : t*0 < 1/2)),
    small_scale.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with ε s g q z l
  intro k p i j P hp e hx b h
  have R := q hx h.size
  rw [← e] at R
  have F := lossF_nonneg hp (P k) i j
  have U : lossF (1-p i) (P k) i j ≤ 1 := by
    conv_rhs => rw [← mean_const (k := k) (1-p i) 1]
    apply mean_mono (hp.omit i)
    intro A
    apply max_le _ zero_le_one
    unfold deficit
    linarith [show 0 ≤ P k i A from b.cube.1 k i A,show 0 ≤ P k j Aᶜ from b.cube.1 k j Aᶜ]
  have L : 0 ≤ emptyLoss (One.rest i j) (P k) :=
    sum_nonneg fun m _ => sub_nonneg.mpr (b.cube.2 k m ∅)
  have D := mul_nonneg v.le L
  have d : η*emptyLoss (One.rest i j) (P k) ≤ 1 :=
    (mul_le_of_le_one_left L (by nlinarith : η ≤ 1)).trans
      (((profile_empty hp b _ k).trans h.failure).trans (by linarith))
  have u := h.pos.trans (Cert.prod_coord (x := fun m => P 0 m ∅)
    (fun m => b.cube.1 0 m ∅) (fun m => b.cube.2 0 m ∅) i)
  refine pair_scalar u (mass_mem (hp.omit i) _).2 D d F U (lossV_nonneg hp b k i)
    (round_change hp b i k) (round_sum hp b s h R z.le v.le) ?_ ?_
  · linarith only [g hp e hx b h,mul_le_mul_of_nonneg_right small (add_nonneg F D)]
  have H := (mul_le_mul_of_nonneg_left (lossV_le (hp.omit i) s (f := P k i)
    (fun A => ⟨b.cube.1 k i A,b.cube.2 k i A⟩)) s.bp.le).trans (h.cost_bound s hp)
  have G := gapFactor_pos r ha
  have C : 1 ≤ savingFactor r α := by unfold savingFactor; linarith
  have T : t*(2*gapFactor r α) ≤ 1/16384 :=
    (show t*(2*gapFactor r α) ≤ savingFactor r α*t*(2*gapFactor r α) from
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left w.le C) (by positivity)).trans small
  linarith only [mul_le_mul_of_nonneg_left H w.le,
    mul_le_mul_of_nonneg_right T (add_nonneg F D)]
end Critical.TwoRow
