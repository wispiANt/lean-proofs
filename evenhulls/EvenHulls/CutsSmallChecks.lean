module
public import EvenHulls.CutsSmallTables
public import EvenHulls.CutsSmallPair
@[expose] public section
noncomputable section
namespace EvenHulls.Small
open Real
set_option maxHeartbeats 4000000 in
theorem b5_11 : Bound 5 1 1 47372 50462 :=
  pair_bound (by decide) valid5 (by unfold Check; decide +kernel)

set_option maxHeartbeats 4000000 in
theorem b5_12 : Bound 5 1 2 84740 84740 :=
  pair_bound (by decide) valid5 (by unfold Check; decide +kernel)

set_option maxHeartbeats 4000000 in
theorem b5_21 : Bound 5 2 1 84740 84740 :=
  pair_bound (by decide) valid5 (by unfold Check; decide +kernel)

set_option maxHeartbeats 4000000 in
theorem b6_11 : Bound 6 1 1 50202 50202 :=
  pair_bound (by decide) valid6 (by unfold Check; decide +kernel)

set_option maxHeartbeats 4000000 in
theorem b6_12 : Bound 6 1 2 86258 86258 :=
  pair_bound (by decide) valid6 (by unfold Check; decide +kernel)

set_option maxHeartbeats 4000000 in
theorem b6_21 : Bound 6 2 1 86258 86258 :=
  pair_bound (by decide) valid6 (by unfold Check; decide +kernel)

set_option maxHeartbeats 4000000 in
theorem b7_11 : Bound 7 1 1 49512 51297 :=
  pair_bound (by decide) valid7 (by unfold Check; decide +kernel)

set_option maxHeartbeats 4000000 in
theorem b8_11 : Bound 8 1 1 50129 51395 :=
  pair_bound (by decide) valid8 (by unfold Check; decide +kernel)

set_option maxHeartbeats 4000000 in
theorem b10_11 : Bound 10 1 1 50761 51633 :=
  pair_bound (by decide) valid10 (by unfold Check; decide +kernel)

set_option maxHeartbeats 4000000 in
theorem b12_11 : Bound 12 1 1 51531 51531 :=
  pair_bound (by decide) valid12 (by unfold Check; decide +kernel)

end EvenHulls.Small
