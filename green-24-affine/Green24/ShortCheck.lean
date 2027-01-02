module

public import Green24.Short

@[expose] public section

namespace Green24.Short

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 10000

def table (k i : Nat) := every 5 (check k i)

theorem verify20 : table 2 0 = true := by decide +kernel
theorem verify21 : table 2 1 = true := by decide +kernel
theorem verify22 : table 2 2 = true := by decide +kernel
theorem verify23 : table 2 3 = true := by decide +kernel
theorem verify24 : table 2 4 = true := by decide +kernel
theorem verify25 : table 2 5 = true := by decide +kernel

theorem verify30 : table 3 0 = true := by decide +kernel
theorem verify31 : table 3 1 = true := by decide +kernel
theorem verify32 : table 3 2 = true := by decide +kernel
theorem verify33 : table 3 3 = true := by decide +kernel
theorem verify34 : table 3 4 = true := by decide +kernel
theorem verify35 : table 3 5 = true := by decide +kernel

theorem verify40 : table 4 0 = true := by decide +kernel
theorem verify41 : table 4 1 = true := by decide +kernel
theorem verify42 : table 4 2 = true := by decide +kernel
theorem verify43 : table 4 3 = true := by decide +kernel
theorem verify44 : table 4 4 = true := by decide +kernel
theorem verify45 : table 4 5 = true := by decide +kernel

theorem verify50 : table 5 0 = true := by decide +kernel
theorem verify51 : table 5 1 = true := by decide +kernel
theorem verify52 : table 5 2 = true := by decide +kernel
theorem verify53 : table 5 3 = true := by decide +kernel
theorem verify54 : table 5 4 = true := by decide +kernel
theorem verify55 : table 5 5 = true := by decide +kernel

theorem allChecks : Checks := by
  intro k i j lo hi a b
  apply every_ok (f:=check k i) _ b
  change table k i = true
  rcases (show k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl|rfl <;>
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact verify20
  · exact verify21
  · exact verify22
  · exact verify23
  · exact verify24
  · exact verify25
  · exact verify30
  · exact verify31
  · exact verify32
  · exact verify33
  · exact verify34
  · exact verify35
  · exact verify40
  · exact verify41
  · exact verify42
  · exact verify43
  · exact verify44
  · exact verify45
  · exact verify50
  · exact verify51
  · exact verify52
  · exact verify53
  · exact verify54
  · exact verify55

end Green24.Short
