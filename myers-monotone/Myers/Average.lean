module

public import Myers.Paths
public import Myers.Grid

@[expose] public section

namespace Myers.Three
open Finset
variable {n : ℕ} (π : Equiv.Perm (Fin n)) (q : ℕ) (Y : Finset (Fin n)) (x y : Fin n → ℕ)

def region (i j : ℕ) := {v ∈ Y | i < x v ∧ j < y v}

theorem averaged :
    ∑ i ∈ range q, ∑ j ∈ range (q-i), score π (q-2-i-j) (region Y x y i j) ≤
    3*((q+1).choose 4:ℤ) + #(free (Blue π) 4 Y) := by
  let N := q.factorial
  have hn : 0 < N := Nat.factorial_pos q
  let F := fun i j => score π (q-2-i-j) (region Y x y i j)
  let U := fun k m => region Y x y (cut N k m) (m-cut N k m)
  have ha (k) (hk : k ∈ range N) : Antitone (U k) := by
    intro m l h v hv
    obtain ⟨h1,h2⟩ := cut_mono (mem_range.mp hk) h
    obtain ⟨h3,h4,h5⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨h3,h1.trans_lt h4,h2.trans_lt h5⟩
  have h := sum_le_sum (s := range N) fun k hk =>
    path_bound π q Y (U k) (ha k hk) (fun _ => filter_subset _ _)
  rw [sum_comm, sum_const, card_range, nsmul_eq_mul] at h
  change (∑ i ∈ range q, ∑ j ∈ range (q-i), F i j) ≤ _
  rw [← diagonal]
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℤ) by positivity)
  refine le_trans (le_of_eq ?_) h
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [← mul_sum, ← cut_sum hn (Nat.dvd_factorial (Nat.succ_pos m) (mem_range.mp hm))]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have := (cuts (mem_range.mp hk) m).1
  simp only [F, U, show q-2-cut N k m-(m-cut N k m)=q-2-m by omega]
end Myers.Three
