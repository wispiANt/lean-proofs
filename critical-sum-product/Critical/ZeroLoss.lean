module
public import Critical.ExtraGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

private theorem zero_scalar {a b X Y F D H : ℝ} (f : 0 ≤ F) (d : 0 ≤ D) (u : D ≤ 1)
    (m : 1/8 ≤ b) (l : 1/8 ≤ X) (x : X ≤ 1) (j : a ≤ 1)
    (g : F/64-2*(η*D) ≤ a-b) (e : η ≤ 1/4096)
    (h : H ≤ 1/4096*(F+D)) (s : D/8-2*H ≤ Y-X) (q : a*Y ≤ b*X) :
    F = 0 ∧ D = 0 := by
  have z := mul_le_mul_of_nonneg_right e d
  have p : 1/16 ≤ a := by linarith
  have w := mul_le_mul_of_nonneg_left (show F/64-D/2048 ≤ a-b by linarith) (by linarith : 0 ≤ X)
  have t := mul_le_mul_of_nonneg_left (show D/8-(F+D)/2048 ≤ Y-X by linarith) (by linarith : 0 ≤ a)
  have R : F+D ≤ 0 := by
    linarith only [f,d,w,t,q,mul_le_mul_of_nonneg_right x d,mul_le_mul_of_nonneg_right l f,
      mul_le_mul_of_nonneg_right p d,mul_le_mul_of_nonneg_right j (add_nonneg f d)]
  constructor <;> linarith

theorem zero_loss (r : ℕ) (ha : 0 < α) (v : 0 < η) (w : 0 < t) (a : t ≤ 1)
    (y : η ≤ t^2/8) (small : savingFactor r α*t*(2*gapFactor r α) ≤ 1/16384)
    (z : 8*η*(-log α) ≤ 1) (u : η ≤ 1/4096) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {k : ℕ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r},
      Parameters p → i ≠ j → p j = 1-p i+ε → 1-p i ∈ Set.Icc α (1/2:ℝ) →
      Admissible p 1 P → root P = M p 1 → Estimates α ε η p i j P k →
      lossF (1-p i) (P k) i j = 0 ∧ emptyLoss (One.rest i j) (P k) = 0 := by
  filter_upwards [small_eventually ha,rounded_gain r ha v w a y small,
    atom_absorb ha v z (by norm_num : (0:ℝ)<1/4096) (hitFactor_pos r ha),
    small_scale.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with ε s g o l
  intro k p i j P hp ne e hx b m h
  let S := One.rest i j
  let B := P 0 i ∅*P 0 j ∅
  let X := ∏ m ∈ S, P 0 m ∅
  have R : root P = B*X := by rw [root,← One.rest_prod ne,← mul_assoc]
  have U : X ≤ 1 := prod_le_one₀ (fun m _ => b.cube.1 0 m ∅) (fun m _ => b.cube.2 0 m ∅)
  have J : 1/8 ≤ X := by
    refine (h.pos.trans R.le).trans (mul_le_of_le_one_left
      (prod_nonneg fun m _ => b.cube.1 0 m ∅) ?_)
    exact (mul_le_of_le_one_right (show 0 ≤ P 0 i ∅ from b.cube.1 _ _ _)
      (b.cube.2 0 j ∅)).trans (b.cube.2 0 i ∅)
  have W : 1/8 ≤ B := (h.pos.trans R.le).trans (mul_le_of_le_one_right
    (mul_nonneg (b.cube.1 0 i ∅) (b.cube.1 0 j ∅)) U)
  have D : emptyLoss S (P k) ≤ 1 := ((profile_empty hp b _ k).trans h.failure).trans (by linarith)
  have A := mass_mem (hp.omit i) (rounded (P k i))
  have H := mass_mem (hp.valid j) (rounded (P k i))
  exact zero_scalar (lossF_nonneg hp _ _ _)
    (sum_nonneg fun m _ => sub_nonneg.mpr (b.cube.2 k m ∅)) D W J U
    ((mul_le_of_le_one_right A.1 (sub_le_self _ H.1)).trans A.2)
    (g hp e hx b h) u (hit_total hp ne e b s h hx.2 v.le (by linarith) (o hp hx h))
    (extra_gain hp b i j k J D) ((roundedTuple_bound hp ne ((b.order k).1 i)).trans
      (m.ge.trans R.le))
end Critical.TwoRow
