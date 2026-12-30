module

public import PerfectDivisibility

public section

namespace Hoang

/-- The obstruction holds already on the whole graph. -/
theorem strong : StrongTarget := by
  obtain ⟨D⟩ := exists_system
  have h : 0 < D.m := Nat.mul_pos D.hr D.hp
  apply strong_of_forces (D.m+1) (by omega) D.forces
  intro A _ G P hp
  exact perfect_admissible (fun G h => odd_cycle G h) G P hp

/-- Negative answer to Hoàng's Conjecture 4.1. -/
theorem counterexample : Target := target_of_strong strong

end Hoang
