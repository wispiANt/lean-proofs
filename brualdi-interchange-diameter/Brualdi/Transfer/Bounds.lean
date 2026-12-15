module

public import Brualdi.Packing

@[expose] public section

namespace BipartiteFeedback
open Finset

variable {r c : ℕ}

theorem cycle_weight_le_one (P N : Fin c → Finset (Fin r))
    (w : ↥(cycleFamily P N) → ℝ) (hw : ∀ Z, 0 ≤ w Z)
    (hcap : ∀ e, (∑ Z, if e ∈ Z.val then w Z else 0) ≤ 1)
    (Z : ↥(cycleFamily P N)) : w Z ≤ 1 := by
  classical
  have hz := Z.property
  unfold cycleFamily at hz
  obtain ⟨n, v, hn, _, _, _, he⟩ := (mem_filter.mp hz).2
  let e := (v 0, v 1)
  have hm : e ∈ Z.val := by
    rw [he]
    exact mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
  have h := single_le_sum (s := univ)
    (f := fun U : ↥(cycleFamily P N) => if e ∈ U.val then w U else 0)
    (fun U _ => ite_nonneg (hw U) le_rfl) (mem_univ Z)
  simpa only [ite_eq_left hm] using h.trans (hcap e)

private theorem lines (M : Matrix (Fin r) (Fin r) ℝ) (P : Finset (Fin r))
    (hr : ∀ i, (∑ j, M i j) ≤ 1)
    (hs : ∀ i j, 0 < M i j → i ∈ P) :
    (∑ i, ∑ j, M i j) ≤ (P.card : ℝ) := by
  calc
    _ ≤ ∑ i, if i ∈ P then (1 : ℝ) else 0 := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact hr i
      · rename_i hi
        exact sum_nonpos fun j _ => le_of_not_gt (fun h => hi (hs i j h))
    _ = _ := by simp

theorem passage_mass_le (P N : Fin c → Finset (Fin r))
    (M : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (hr : ∀ x i, (∑ j, M x i j) ≤ 1) (hc : ∀ x j, (∑ i, M x i j) ≤ 1)
    (hs : ∀ x i j, 0 < M x i j → i ∈ P x ∧ j ∈ N x) :
    2 * (∑ a : Fin r × Fin r, ∑ x, M x a.1 a.2) ≤
      ((∑ x, ((P x).card + (N x).card) : ℕ) : ℝ) := by
  rw [sum_comm, mul_sum, Nat.cast_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Fintype.sum_prod_type, two_mul, Nat.cast_add]
  refine add_le_add (lines (M x) (P x) (hr x) (fun i j h => (hs x i j h).1)) ?_
  rw [sum_comm]
  exact lines (M x).transpose (N x) (hc x) (fun i j h => (hs x j i h).2)

end BipartiteFeedback
