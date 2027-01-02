module

public import Green24.UnitTest

@[expose] public section

namespace Green24.Unit

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000

def batch (p : Bool) (base n : Nat) := every n fun i => grid p (base+i)

theorem gfalse14 : batch false 14 9 = true := by decide +kernel
theorem gfalse24 : batch false 24 6 = true := by decide +kernel
theorem gtrue14 : batch true 14 9 = true := by decide +kernel
theorem gtrue24 : batch true 24 9 = true := by decide +kernel
theorem gtrue34 : batch true 34 9 = true := by decide +kernel
theorem gtrue44 : batch true 44 9 = true := by decide +kernel
theorem gtrue54 : batch true 54 9 = true := by decide +kernel
theorem gtrue64 : batch true 64 9 = true := by decide +kernel
theorem gtrue74 : batch true 74 9 = true := by decide +kernel
theorem gtrue84 : batch true 84 9 = true := by decide +kernel
theorem gtrue94 : batch true 94 9 = true := by decide +kernel
theorem gtrue104 : batch true 104 9 = true := by decide +kernel
theorem gtrue114 : batch true 114 9 = true := by decide +kernel
theorem gtrue124 : batch true 124 9 = true := by decide +kernel
theorem gtrue134 : batch true 134 9 = true := by decide +kernel
theorem gtrue144 : batch true 144 9 = true := by decide +kernel
theorem gtrue154 : batch true 154 9 = true := by decide +kernel
theorem gtrue164 : batch true 164 0 = true := by decide +kernel


theorem batch_ok {p : Bool} {base n c : Nat} (ok : batch p base n = true)
    (lo : base ≤ c) (hi : c ≤ base+n) : grid p c = true := by
  have h := every_ok ok (show c-base ≤ n by omega)
  rw [Nat.add_sub_of_le lo] at h
  exact h

theorem grids (p : Bool) (c : Nat) (lo : 14 ≤ c) (hi : c ≤ (if p then 164 else 30)) :
    grid p c = true := by
  cases p <;> simp only [if_true,Bool.false_eq_true,if_false] at hi
  · by_cases h14 : c ≤ 23
    · exact batch_ok gfalse14 (by omega) (by omega)
    exact batch_ok gfalse24 (by omega) (by omega)
  · by_cases h14 : c ≤ 23
    · exact batch_ok gtrue14 (by omega) (by omega)
    by_cases h24 : c ≤ 33
    · exact batch_ok gtrue24 (by omega) (by omega)
    by_cases h34 : c ≤ 43
    · exact batch_ok gtrue34 (by omega) (by omega)
    by_cases h44 : c ≤ 53
    · exact batch_ok gtrue44 (by omega) (by omega)
    by_cases h54 : c ≤ 63
    · exact batch_ok gtrue54 (by omega) (by omega)
    by_cases h64 : c ≤ 73
    · exact batch_ok gtrue64 (by omega) (by omega)
    by_cases h74 : c ≤ 83
    · exact batch_ok gtrue74 (by omega) (by omega)
    by_cases h84 : c ≤ 93
    · exact batch_ok gtrue84 (by omega) (by omega)
    by_cases h94 : c ≤ 103
    · exact batch_ok gtrue94 (by omega) (by omega)
    by_cases h104 : c ≤ 113
    · exact batch_ok gtrue104 (by omega) (by omega)
    by_cases h114 : c ≤ 123
    · exact batch_ok gtrue114 (by omega) (by omega)
    by_cases h124 : c ≤ 133
    · exact batch_ok gtrue124 (by omega) (by omega)
    by_cases h134 : c ≤ 143
    · exact batch_ok gtrue134 (by omega) (by omega)
    by_cases h144 : c ≤ 153
    · exact batch_ok gtrue144 (by omega) (by omega)
    by_cases h154 : c ≤ 163
    · exact batch_ok gtrue154 (by omega) (by omega)
    exact batch_ok gtrue164 (by omega) (by omega)

end Green24.Unit
