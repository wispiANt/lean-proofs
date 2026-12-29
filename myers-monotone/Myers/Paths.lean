module

public import Myers.Nested
public import Myers.Diagonal

@[expose] public section

namespace Myers.Three
open Finset
variable {n : ℕ} (π : Equiv.Perm (Fin n))

def score (c : ℕ) (W : Finset (Fin n)) : ℤ :=
  (c:ℤ)*#W - ∑ v ∈ W, (deg (Blue π) W v : ℤ)

theorem path_bound (q : ℕ) (Y : Finset (Fin n)) (U : ℕ → Finset (Fin n))
    (hu : Antitone U) (hy : ∀ i, U i ⊆ Y) :
    ∑ m ∈ range q, (m+1:ℤ)*score π (q-2-m) (U m) ≤
    3*((q+1).choose 4:ℤ) + #(free (Blue π) 4 Y) := by
  let r := prior π U q
  have hrow (m : ℕ) (hm : m ∈ range q) : (m+1:ℤ)*score π (q-2-m) (U m) ≤
      ∑ v ∈ Y, (((m+1)*(q-2-m-deg r Y v):ℕ):ℤ) := by
    have he := prefix_deg π U q Y hu hy (mem_range.mp hm)
    have he' : ∑ v ∈ U m, (deg r Y v : ℤ) =
        ∑ v ∈ U m, (deg (Blue π) (U m) v : ℤ) := by exact_mod_cast he
    have hc : ((q-2-m:ℕ):ℤ)*#(U m) = ∑ _v ∈ U m, ((q-2-m:ℕ):ℤ) := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [score, ← he', hc, ← sum_sub_distrib, mul_sum]
    refine le_trans (sum_le_sum (s := U m) (g := fun v =>
      (((m+1)*(q-2-m-deg r Y v):ℕ):ℤ)) (fun v _ => ?_))
        (sum_le_sum_of_subset_of_nonneg (hy m) (by intros; positivity))
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h := sum_le_sum hrow
  rw [sum_comm (s := range q) (t := Y)] at h
  have hi := initial (prior π U q) (prior_acyclic π U q) q 3 Y Y (Or.inl rfl)
  rw [prior_free π U q Y] at hi
  have hs : ∑ v ∈ Y, (q-deg r Y v).choose 3 ≤
      3*(q+1).choose 4 + #(free (Blue π) 4 Y) := (Nat.le_add_right _ _).trans hi
  apply h.trans
  simp only [← Nat.cast_sum, tent]
  exact_mod_cast hs
end Myers.Three
