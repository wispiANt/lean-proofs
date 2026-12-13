module

public import Alspach.BMThm
public import Alspach.TorusNC

@[expose] public section

/-!
# Bryant-Maenhaut 2004: `TorusHamNoncyclic` proved

`TorusNC.torusHam_three_dvd` proves `BMThm.TorusHamNoncyclic` (`C_s × C_3` into two Hamilton
cycles for odd `s`, `3 ∣ s`), so `BM42C.torusHam_coprime` and it cover every odd `s ≥ 3`. The
statement below is that hypothesis, proved.
-/

namespace Alspach
namespace BMThmT

open BM4 BMDT BMThm

theorem torusHamNoncyclic : TorusHamNoncyclic := by
  intro s _ h1 h2 h3
  exact TorusNC.torusHam_three_dvd h1 h2 h3

end BMThmT
end Alspach
