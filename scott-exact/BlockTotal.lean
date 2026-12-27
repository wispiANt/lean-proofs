module

public import BlockPositive

@[expose] public section

/-! Total for all single-intersection indices over a rank interval. -/
open Set
namespace TwoColours.Cells
open Reduced

structure Budget where
  J : ℕ
  Y : Fr
  M : Fr
  P : Fr
  F : Fr
  B : Fr
  A : ℕ → Fr
  D : ℕ → Fr

namespace Budget

def sum (a : Budget) : ℕ → Fr
  | 0 => a.B
  | i+1 => (a.sum i).add ((a.A (i+1)).add (a.D (i+1)))

def tail (a : Budget) (H : ℕ) :=
  if a.J < H then
    let c := (((Fr.nat 2).add a.P).mul a.M).add a.F
    c.mul ((Fr.nat 2).mul ((a.Y.pow a.J).div (Fr.nat a.J.factorial)))
  else Fr.nat 0

def check (a : Budget) (H : ℕ) :=
  decide (3 ≤ a.J) &&
    (decide (H ≤ a.J) || ((Fr.nat 2).mul a.Y).le (Fr.nat (a.J+1))) &&
    ((a.sum (min a.J H-1)).add (a.tail H)).le (Fr.frac 127 128)

variable {a : Budget} {r H : ℕ}

lemma sum_val (a : Budget) (n : ℕ) :
    (a.sum n).val = a.B.val + ∑ j ∈ Finset.Ico 1 (n+1), ((a.A j).val + (a.D j).val) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum,Fr.vadd,Fr.vadd,ih,Finset.sum_Ico_succ_top (show 1 ≤ n+1 by omega),add_assoc]

lemma sum_inc (a : Budget) : Monotone (fun n => (a.sum n).val) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [sum,Fr.vadd]
  exact le_add_of_nonneg_right (Fr.nn _)

lemma tail_val (hu : r-1 ≤ H) :
    remainder r a.J a.Y.val a.M.val a.P.val a.F.val ≤ (a.tail H).val := by
  unfold remainder tail
  split
  next h =>
    rw [ite_eq_left (h.trans_le hu)]
    simp [poisson]
  exact Fr.nn _

theorem sound (hr : 2 ≤ r) (hu : r-1 ≤ H) (ok : a.check H = true) :
    3 ≤ a.J ∧ (a.J < r-1 → 2*a.Y.val ≤ (a.J:ℝ)+1) ∧
    a.B.val + (∑ j ∈ Finset.Ico 1 (min a.J (r-1)), ((a.A j).val + (a.D j).val)) +
      remainder r a.J a.Y.val a.M.val a.P.val a.F.val ≤ 127/128 := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Fr.vle,
    Fr.vmul,Fr.vnat,Fr.vadd,Fr.frac,Fr.vdiv,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at ok
  obtain ⟨⟨hj,hy⟩,hs⟩ := ok
  refine ⟨hj,fun h => hy.resolve_left (by omega),?_⟩
  have h := a.sum_inc (show min a.J (r-1)-1 ≤ min a.J H-1 by omega)
  dsimp only at h
  rw [sum_val,Nat.sub_add_cancel (by omega)] at h
  exact (add_le_add h (tail_val hu)).trans hs

end Budget
end TwoColours.Cells
