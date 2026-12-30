module

public import Spanning.EulerBase

@[expose] public section
namespace Spanning.Euler.Short

def N (k : Nat) := (5*k-1)/2
def H (k : Nat) := (N k+1)/2
def M (k : Nat) := (N k-k+1)/2
def D (k : Nat) := 2*M k+3

def Good (k a : Nat) : Prop :=
  D k * (binom (N k) a * (2^loss k a * (4^(H k))^(a-1))) ≤
    2^saving k a * central (H k)^(a-1)

private def checkAt (k a : Nat) : Bool :=
  decide (3 ≤ a → D k * (chooseFast (N k) a * (2^loss k a * (4^(H k))^(a-1))) ≤
    2^saving k a * middleFast (H k)^(a-1))

set_option maxHeartbeats 1000000 in
theorem base {k a : Nat} (hk : 26 ≤ k) (hi : k ≤ 29) (lo : 3 ≤ a) (ha : a ≤ M k) :
    Good k a := by
  have all : (List.range (M k + 1)).all (checkAt k) = true := by
    have h : k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
  have hit := List.all_eq_true.mp all a (List.mem_range.mpr (by omega))
  unfold Good
  rw [chooseFast_eq,middleFast_eq]
  unfold checkAt at hit
  exact of_decide_eq_true hit lo

end Spanning.Euler.Short
