module

public import Badea.Tower
public import Badea.Monomials
public import Badea.Witness

@[expose] public section
open Polynomial IspMinimal Filter Topology
noncomputable section
namespace Badea

variable (h : canStep)

abbrev EAt (n : ℕ) := space (stage h n)
def inc (n : ℕ) : EAt h n →ₗᵢ[ℝ] EAt h (n+1) := (edge h n).s.incl
def U (n : ℕ) := gen (stage h n)
def D (n : ℕ) := imag (stage h n)

theorem stage_dim (m : ℕ) : m < Module.finrank ℝ (EAt h m) := by
  apply lt_of_lt_of_le _ (rank_lower (stage h m))
  induction m with
  | zero => exact (stage h 0).pos
  | succ n ih => exact lt_of_le_of_lt ih (edge h n).grows

theorem U_norm (n : ℕ) : ‖U h n‖ ≤ 1 := (stage h n).small.le

theorem U_step (n : ℕ) :
    ‖U h (n+1)‖ ≤ ‖U h n‖ + loss h n ∧
    ∀ x, ‖U h (n+1) (inc h n x) - inc h n (U h n x)‖ ≤ loss h n * ‖x‖ := by
  have e := (edge h n).step _ (tracks_const h n).1
  rw [op_one,op_one] at e
  exact e

theorem D_step (n : ℕ) :
    ‖D h (n+1)‖ ≤ ‖D h n‖ + loss h n ∧
    ∀ x, ‖D h (n+1) (inc h n x) - inc h n (D h n x)‖ ≤ loss h n * ‖x‖ := by
  have e := (edge h n).step _ (tracks_const h n).2
  rw [op_i,op_i] at e
  exact e

private theorem first_bound (b : Block) (hq : b.q = 1) : ‖imag b‖ ≤ 1 := by
  have ht := b.cyclic.pow_eq_zero
  rw [hq,pow_one] at ht
  unfold imag
  rw [ht, smul_zero, map_zero]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [zero_apply,one_mul]
  exact (norm_zero.trans_le (norm_nonneg _))

theorem D_norm (n : ℕ) : ‖D h n‖ ≤ 2 := by
  have h0 : ‖D h 0‖ ≤ 1 := first_bound _ initial.choose_spec
  have a := stage_tail_bound (D h) 0 (loss h) (loss_sum h) (fun n => (loss_pos h n).le)
    (fun j _ => (D_step h j).1) n
  exact a.trans ((add_le_add h0 ((loss_tail h 0).trans (half_small 0))).trans (by norm_num))

theorem rot_gen (b : Block) : gen b * rotation b = imag b := by
  unfold gen rotation imag
  rw [← map_mul, mul_smul_comm, mul_one]

theorem power_step (k n : ℕ) (hk : k ≤ n) :
    ‖U h (n+1) ^ (stage h k).q‖ ≤ ‖U h n ^ (stage h k).q‖ +
      half (n+1) * half k ^ (stage h k).q := by
  have e := ((edge h n).step _ (tracks_power h k n hk)).1
  rw [op_mono _ _ _ (stage h k).pos, op_mono _ _ _ (stage h k).pos, one_smul, one_smul] at e
  exact e.trans (add_le_add le_rfl (loss_fast h k n hk))

theorem real_step (k n : ℕ) (hk : k+1 ≤ n) :
    let a := (edge h k).a
    let d := 2*(stage h k).q
    ‖a • U h (n+1) ^ d‖ ≤ ‖a • U h n ^ d‖ + loss h n ∧
      ∀ x, ‖(a • U h (n+1) ^ d) (inc h n x) - inc h n ((a • U h n ^ d) x)‖ ≤
        loss h n * ‖x‖ := by
  have e := (edge h n).step _ (tracks_real h k n hk)
  have hd : 0 < 2*(stage h k).q := Nat.mul_pos (by decide) (stage h k).pos
  rw [op_mono _ _ _ hd, op_mono _ _ _ hd] at e
  exact e

end Badea
