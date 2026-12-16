module

public import FK.Bound

@[expose] public section

namespace FK

variable {m k : ℕ}

def increment (m k : ℕ) :=
  m.choose (k-1) - (m-2).choose (k-1) - (m-2-k).choose (k-2)

theorem hmSize_step (hk : 3 ≤ k) (hm : 3*k ≤ m) :
    hmSize (m+1) k = hmSize m k + increment m k := by
  have a := Nat.choose_succ_succ' m (k-1)
  have b := Nat.choose_succ_succ' (m-2) (k-1)
  have c := Nat.choose_succ_succ' (m-2-k) (k-2)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at a b
  rw [show k-2+1=k-1 by omega] at c
  have d := Nat.choose_succ_succ' (m-2) (k-2)
  rw [show k-2+1=k-1 by omega] at d
  have e := Nat.choose_le_choose (k-1) (show m-2-k ≤ m-2 by omega)
  have f := Nat.choose_le_choose (k-2) (show m-2-k ≤ m-2 by omega)
  have g := Nat.choose_le_choose k (show m-2+1 ≤ m by omega)
  have j := Nat.choose_le_choose (k-1) (show m-2+1 ≤ m by omega)
  unfold hmSize increment
  rw [show m+1-2=m-2+1 by omega,show m-2+1-k=m-2-k+1 by omega]
  omega

theorem hmSize_link_le (hk : 3 ≤ k) (hm : 3*k ≤ m) :
    hmSize m (k-1) ≤ increment m k := by
  have h := Nat.choose_succ_succ' (m-2-k) (k-3)
  rw [show k-3+1=k-2 by omega] at h
  have hp := Nat.choose_pos (show k-3 ≤ m-2-k by omega)
  unfold hmSize increment
  rw [show m-2-(k-1)=m-2-k+1 by omega,show k-1-1=k-2 by omega]
  omega

end FK
